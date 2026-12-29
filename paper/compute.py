"""Hermetic computation, verification, and figure generator for this preprint.

Independently implements and verifies the coupled-cubic globally regularized
two-component martingale Gaussian mixture (M2GM-Reg), equal-weight SV+Shift
(M2GM-SVShift), and equal-variance jump-skew (M2GM-Jump / M2GM-Eq) operators
across edge cases of the Hamburger four-moment cone (matching Lean's exact
zero test ``m3 == 0`` with ``mpmath`` evaluation near ``m3 -> 0±`` at a working
precision that depends on the input),
executes the full 68-case 60-digit ``mpmath`` high-precision parity audit live
(separating exact binary64 boundary triples from near-boundary/projection
triples and reporting internal ``mpmath`` dispatches), checks SHA-256 integrity
and internal numerical consistency of the six deposited empirical and synthetic
benchmark artifacts under ``data/`` (including ``sabr_boundary_diagnostics.json``
and ``real_market_fallback_diagnostics.json``),
optionally verifies the upstream HistoricalData.net ZIP archive via
``-z/--zip-path``, emits deterministic manuscript macros through
``ouropen_emit.Emitter``, and generates four publication figures when
``-o/--outdir`` is provided.
"""

from __future__ import annotations

# Standard Library
import csv
from decimal import Decimal
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import sys
from types import MappingProxyType, SimpleNamespace

# Third Party
import mpmath as mp
from mpmath.libmp import from_rational

# First Party
from ouropen_emit import Emitter

EXPECTED_DATA_SHA256 = {
    'real_market_results.json': (
        '6aba09e1153fa0ca6e616589a16beabcb8e3177dca0df0462d3748e149d29d98'
    ),
    'synthetic_benchmark_results.json': (
        '5a097090e81fb1b28db93c298504fb3b2889df8c8564013c9e0eef26d58889ab'
    ),
    'real_market_cone_chains.csv': (
        'f516b8d70a411a98f521bbcacc2eb3ebc63bbf53674d19da206a36eb2a896108'
    ),
    'example_spx_smile.json': (
        '588c7a3d1e4d64034044991cafb26bf93d18a2bf2578b35aff41b81b99b76fe3'
    ),
    'sabr_boundary_diagnostics.json': (
        'b7c059e77caa284bcc1d4bb1b9581acbe57028cb3c1e3a06493b46eec5528f4e'
    ),
    'real_market_fallback_diagnostics.json': (
        '075d4b763a90817d8f6a35ef066603131687b037ad679df89ed80e8c959985de'
    ),
}

EXPECTED_RAW_ZIP_SHA256 = (
    '8517b069f4d41e44f950dc79a3cdab694359b0fae91664190011e39dd8e48b76'
)
EXPECTED_RAW_ZIP_CSV_COUNT = 127

# SHA-256 of the type-tagged canonical JSON (_typed_sha256: dict, list,
# tuple, str, int, float, bool and None tagged by exact type) of the objects
# loaded or derived from the deposited files; the data-path functions accept
# exactly these objects.
EXPECTED_TYPED_SHA256 = {
    'real_market_results.json': (
        '05842c9ac6855c3deea50a3e519639b6b6452a4c4b6d9f5f222e1084f49d43c2'
    ),
    'synthetic_benchmark_results.json': (
        '645410a3033cc93a28c06919e2866c22018005c9a9d64d69745d3f7248187c7e'
    ),
    'sabr_boundary_diagnostics.json': (
        'a06c3569c8982d7bf8635b173d9aab2e4dd6889c2ffa7a6bcb27e381aad3ec67'
    ),
    'real_market_fallback_diagnostics.json': (
        '21123d88d4d7dc142756f0687469b7984ad59cd16edfa2b3b09d1774d487c7ef'
    ),
    'cone_part': (
        'f9bbaeb690c6612e89880e5ed9b45e348ff8ce10d10b4d65d3ba02e673cf6cc0'
    ),
}

_INV_SQRT2 = 1.0 / math.sqrt(2.0)
_INV_SQRT2PI = 1.0 / math.sqrt(2.0 * math.pi)
_MP_DPS = 60

# ---------------------------------------------------------------------------
# DOMAIN: the single input-domain contract of every public function.
#
# Every public function validates its exact argument values (int, binary64
# float, Fraction, Decimal or mp.mpf; never bool, str or numpy scalars)
# against DOMAIN before any float() cast and raises DomainError (a ValueError)
# outside it: NaN/Inf, subnormal or overflowing magnitudes, out-of-range
# values and the ratio limits below.  Every bound is the exact rational in
# DOMAIN_Q (the decimal or dyadic value written here); DOMAIN lists the same
# bounds as their nearest binary64 values for display and iteration.  Ranges
# are closed; each is the hull of the inputs the paper's public calls use,
# widened to a round edge:
#   v       total log-variance [1e-9, 8]: the implied-variance bisection
#           bracket of _inv_bs_iv; the replay uses [0.044, 1.17], the parity
#           audit [1e-4, 1], the figures 0.009-0.04.
#   k       forward moneyness K/F [1/64, 64], so |ln k| <= ln 64 = 4.16:
#           replay strikes [0.0225, 25.8], IV strikes [0.725, 1.22], parity
#           strikes [0.5, 2].  (The edge-case suite's 81-strike arbitrage grid
#           spans [e^-2, e^2] and calls the internal kernels.)
#   skew    m3 / v^1.5 in [-28, 4]: the 958 synthetic cone points span
#           [-27.72, 3.895], the 11051 market chains [-3.56, 1.35], the
#           parity audit [-4, 3].
#   ekurt   k4 / v^2 in [-2.5, 3100]: synthetic [-0.275, 3026.6], market
#           [-2.37, 27.65], parity [-2, 50]; inputs outside the Hamburger
#           cone ekurt >= skew^2 - 2 are projected onto it.
#   shape_gap  nonzero |skew| and |ekurt| are >= 5e-9, half the smallest
#           nonzero value the paper's public calls use (1e-8); the edge-case
#           suite and kernel probes reach below it through the internal
#           kernels only.
#   jmn_w_min  the JMN normalization 1 + m3/6 + k4/24 is >= 1/64.
#   comp_*  mixture components (w, mu, vv): 1-3 of them, w in [0, 1],
#           |mu| <= 1e13, vv in [0, 1e13], |sum w - 1| <= 2^-50; operator
#           outputs on the moment DOMAIN reach |mu| 8.8e11, vv 5.9e11 and
#           positive w 3.4e-43, so the component DOMAIN is closed under them.
#   cdf_x, cubic_*, min_dps, k_list_n, arb_*: the remaining public helper
#           arguments (paper use: x in [-6, 3.4], a in {2, 6},
#           b in [-0.011, 192], rhs in [6.4e-17, 47.5], 5-strike grids).
#   mp_prec ambient mpmath precision in bits for every numeric function.
# Every nonzero binary64 float input and every nonzero non-comp_vv real input
# has magnitude >= 2^-1022 (no binary64 subnormals) and < 2^1024; exact/
# multiprecision comp_vv (non-float) accepts nonnegative values down to
# comp_vv_min = 2^-2400, below the cutoff 2^-2300 that the constructors apply
# to a computed one.  The exact rational value of every input has numerator and
# denominator of at most 65536 bits (a Decimal also at most 20000 digits and
# adjusted exponent within +-400, zero included) to bound validation work.
#
# Semantics.  Inside DOMAIN two numerical target contracts apply by role:
#   * Direct evaluators operate on their exact supplied inputs, never a
#     binary64 rounding of them: exact rational arithmetic for moments
#     (mixture_moments and mp_eval_mixture moments, rounded once to output
#     precision) and count_arb_violations; fixed 128-bit mpmath for
#     norm_cdf_scalar on [-37, 37]; and adaptive-precision mpmath for prices,
#     shifts, and MGF (bs_call_scalar, mix_call_scalar, corrado_su_jmn_scalar,
#     mix_martingale_shift, and mp_eval_mixture MGF/calls), raising working
#     precision against a heuristic condition-scaled stopping rule (section
#     "Adaptive-precision evaluation").  They target relative agreement
#     tol_price (10^-11, with absolute floor normal_min = 2^-1022; a value
#     below the normal range may be returned as 0 or subnormal) for prices/CDF
#     values and tol_moment relative to max(1, |value|) for drifts/log-forwards,
#     backed by the measured parity and boundary test suite (without claiming
#     a formal interval-arithmetic proof over mpmath's elementary-function
#     internals).
#   * Strike-oblivious operator constructors (m2gm_*, mp_m2gm_reg_components,
#     m2gm_reg_components_std) preserve their
#     exact validated inputs through exact rational branch selection (Hamburger
#     cone vs strict interior, symmetric/skewed SV+Shift vs Jump, sign of m3
#     and k4), promoting to dynamic-precision mpmath non-binary64 inputs and
#     inputs that rounded tests place near a boundary (relative margin < 2^-4,
#     or the computed component variance against the rounded product 0.05 * v).
#     A positive component variance whose computed value is below 2^-2300 is
#     set to exact 0 (that computed value has standard deviation < 2^-1150 and
#     moves any forward-normalized call price by < 0.4 * 2^-1150 < 2^-1151 =
#     2^-129 * normal_min), so outputs remain closed under the
#     component DOMAIN.  Their components reproduce the exact (v, m3, k4),
#     projected onto the Hamburger cone, to tol_moment relative to the larger
#     of each moment's magnitude and its natural scale.  Because constructors
#     output finite-precision component tuples without observing a downstream
#     strike K, their composed forward-normalized call price
#     mix_call_scalar(K, comps) targets an ABSOLUTE forward-normalized error of
#     tol_price (10^-11 in spot-1 call units) across DOMAIN (not a uniform
#     relative tolerance down to normal_min at arbitrary far-tail or sub-ULP
#     near-atom strikes).
#   * The standalone solve_depressed_cubic_pos keeps its exact validated inputs
#     too: inputs that are all binary64 take the binary64 route (80-digit
#     mpmath at extreme scales), and all others are solved at 120 decimal
#     digits.  solve_depressed_cubic_pos matches the exact positive
#     root within tol_moment relative error.
#   * count_arb_violations evaluates its tests in exact rational arithmetic.
# Components denote the probability law sum_i (w_i / sum w) N(mu_i, vv_i);
# weights are normalized exactly and zero-weight components dropped.
# Wrong argument counts or keywords stay Python TypeErrors (call syntax, not
# values).  sha256_file and verify_raw_zip are inspection utilities that
# accept any existing regular file; every other data-path function accepts
# exactly the SHA-256-pinned deposited files and the objects loaded from them
# (same JSON types and values; tuples, subclasses and non-str keys refused).
# ---------------------------------------------------------------------------
DOMAIN_Q = MappingProxyType({
    'v': (Fraction(1, 10 ** 9), Fraction(8)),
    'k': (Fraction(1, 64), Fraction(64)),
    'skew': (Fraction(-28), Fraction(4)),
    'ekurt': (Fraction(-5, 2), Fraction(3100)),
    'shape_gap': Fraction(5, 10 ** 9),
    'jmn_w_min': Fraction(1, 64),
    'comp_w': (Fraction(0), Fraction(1)),
    'comp_mu': (Fraction(-10 ** 13), Fraction(10 ** 13)),
    'comp_vv': (Fraction(0), Fraction(10 ** 13)),
    'comp_vv_min': Fraction(1, 2 ** 2400),
    'comp_wsum_tol': Fraction(1, 2 ** 50),
    'cdf_x': (Fraction(-37), Fraction(37)),
    'cubic_a': (Fraction(1, 100), Fraction(100)),
    'cubic_b': (Fraction(-10 ** 40), Fraction(10 ** 40)),
    'cubic_rhs': (Fraction(1, 10 ** 40), Fraction(10 ** 40)),
    'arb_p': (Fraction(-2), Fraction(2)),
    'arb_tol': (Fraction(1, 10 ** 9), Fraction(1, 10 ** 8),
                Fraction(1, 10 ** 7)),
    'normal_min': Fraction(1, 2 ** 1022),
    'tol_price': Fraction(1, 10 ** 11),
    'tol_moment': Fraction(1, 10 ** 11),
})


def _q_float(x: object) -> object:
    """Nearest binary64 view of a DOMAIN_Q entry (tuples elementwise)."""
    if type(x) is tuple:
        return tuple(float(e) for e in x)
    return float(x)


DOMAIN = MappingProxyType({
    **{key: _q_float(val) for key, val in DOMAIN_Q.items()},
    'comp_n': (1, 3),
    'min_dps': (0, 2000),
    'k_list_n': (0, 64),
    'arb_n': (2, 4096),
    'mp_prec': (53, 20000),
    'exact_bits': 65536,
})
_NORMAL_MIN_Q = DOMAIN_Q['normal_min']
_COMP_VV_MIN_Q = DOMAIN_Q['comp_vv_min']
_NORMAL_MIN_MP = mp.ldexp(mp.mpf(1), -1022)
_SNAP_VV_MP = mp.ldexp(mp.mpf(1), -2300)
_OVERFLOW_Q = Fraction(2) ** 1024
_BOUNDARY_SNAP_BITS = 2400


class DomainError(ValueError):
    """Input outside DOMAIN; ``tag`` names the validation site that refused.
    The CLI exits 2 on it."""

    what = 'outside DOMAIN'

    def __init__(self, tag: str, detail: str = '') -> None:
        if type(tag) is not str or type(detail) is not str:
            raise TypeError('DomainError tag and detail must be str')
        super().__init__(f'{self.what} [{tag}]: {detail}')
        self.tag = tag


class IntegrityError(DomainError):
    """A deposited data file fails its SHA-256 pin.  Still a DomainError (a
    ValueError) in process, but the CLI exits 1, as for any failed
    verification, rather than 2 for a refused input."""

    what = 'deposit SHA-256 pin failed'


_NO_VAL = object()


def _show(x: object) -> str:
    """Bounded, never-raising description of a refused value."""
    try:
        if type(x) is int and x.bit_length() > 256:
            return f'<int of {x.bit_length()} bits>'
        if type(x) is Fraction and max(x.numerator.bit_length(),
                                       x.denominator.bit_length()) > 256:
            return '<Fraction of {}/{} bits>'.format(
                x.numerator.bit_length(), x.denominator.bit_length())
        text = repr(x)
    except Exception:  # noqa: BLE001 any repr failure is described, not raised
        return f'<unprintable {type(x).__name__}>'
    return text if len(text) <= 200 else text[:200] + '...'


def _need(ok: bool, tag: str, detail: str = '', *,
          val: object = _NO_VAL, exc: type = DomainError) -> None:
    """Raise exc(tag) unless ok; every DOMAIN check is one call site.

    ``val`` is formatted (bounded, via _show) only on refusal, so a valid
    argument is never repr'd and an unprintable one still raises cleanly.
    ``exc`` is DomainError, or IntegrityError at the data-file pins.
    """
    if not ok:
        if val is not _NO_VAL:
            detail = f'{_show(val)} {detail}'.strip()
        raise exc(tag, detail)


def _ctx() -> None:
    """Require an ambient mpmath precision inside DOMAIN['mp_prec']."""
    lo, hi = DOMAIN['mp_prec']
    _need(lo <= mp.mp.prec, 'mp_prec_lo', f'mp.mp.prec={mp.mp.prec}')
    _need(mp.mp.prec <= hi, 'mp_prec_hi', f'mp.mp.prec={mp.mp.prec}')


def _exact(x: object, name: str) -> Fraction:
    """Exact rational value of a finite, bounded, non-subnormal real input."""
    t = type(x)
    _need(t in (int, float, Fraction, Decimal, mp.mpf), f'{name}_type',
          t.__name__, val=x)
    bits = DOMAIN['exact_bits']
    if t is float:
        _need(math.isfinite(x), f'{name}_finite', val=x)
        q = Fraction(x)
    elif t is Decimal:
        _need(x.is_finite(), f'{name}_finite', val=x)
        # Cheap size guards before the exact conversion; zero included.
        _need(len(x.as_tuple().digits) <= 20000
              and -400 <= x.adjusted() <= 400,
              f'{name}_size', 'Decimal digits/exponent')
        q = Fraction(x)
    elif t is mp.mpf:
        _need(bool(mp.isfinite(x)), f'{name}_finite', val=x)
        sign, man, ex, bc = x._mpf_
        _need(bc <= bits and abs(ex) <= bits, f'{name}_size', 'mpf bits')
        q = Fraction(int(man)) * (Fraction(2) ** ex)
        q = -q if sign else q
    elif t is Fraction:
        q = x
    else:
        q = Fraction(x)  # O(1); the bit check below bounds it
    _need(q.numerator.bit_length() <= bits
          and q.denominator.bit_length() <= bits,
          f'{name}_size', 'rational numerator/denominator bits')
    min_mag = _COMP_VV_MIN_Q if (name == 'comp_vv' and t is not float) else _NORMAL_MIN_Q
    _need(q == 0 or abs(q) >= min_mag, f'{name}_subnormal', val=x)
    _need(abs(q) < _OVERFLOW_Q, f'{name}_overflow', val=x)
    return q


def _ranged(x: object, name: str) -> Fraction:
    """Exact value of x, required to lie in the closed range DOMAIN_Q[name]."""
    q = _exact(x, name)
    lo, hi = DOMAIN_Q[name]
    _need(q >= lo, f'{name}_lo', f'< {lo}', val=x)
    _need(q <= hi, f'{name}_hi', f'> {hi}', val=x)
    return q


def _flt(x: object, q: Fraction) -> float:
    """Binary64 rounding of an exact input (identity for float inputs)."""
    return x if type(x) is float else float(q)


def _is_exact_bin64(q: Fraction) -> bool:
    """True iff exact rational q is representable without rounding in binary64."""
    try:
        return Fraction(float(q)) == q
    except OverflowError:
        return False


def _all_bin64(
    raw: tuple[object, ...], qs: tuple[Fraction, ...]
) -> bool:
    """True iff every validated input equals its binary64 float exactly."""
    return all(
        type(x) is float or _is_exact_bin64(q) for x, q in zip(raw, qs)
    )


def _snap_subnormal_mp(x: mp.mpf) -> mp.mpf:
    """Snap nonzero magnitudes below normal_min (2^-1022) to exact 0."""
    return mp.mpf(0) if (x != 0 and abs(x) < _NORMAL_MIN_MP) else x


def _snap_vv_mp(x: mp.mpf) -> mp.mpf:
    """Snap positive component variances below 2^-2300 (sigma < 2^-1150) to exact 0."""
    return mp.mpf(0) if (x != 0 and abs(x) < _SNAP_VV_MP) else x


def _int_arg(x: object, name: str) -> int:
    """Validate an integer option (never bool) against DOMAIN[name]."""
    _need(type(x) is int, f'{name}_type', type(x).__name__, val=x)
    lo, hi = DOMAIN[name]
    _need(lo <= x <= hi, f'{name}_range', val=x)
    return x


def _moment_q(v: object, m3: object, k4: object) -> tuple[Fraction, ...]:
    """Exact (v, m3, k4) after the v, skew, ekurt and shape_gap checks."""
    vq = _ranged(v, 'v')
    m3q = _exact(m3, 'm3')
    k4q = _exact(k4, 'k4')
    v2 = vq * vq
    v3 = v2 * vq
    s_lo, s_hi = DOMAIN_Q['skew']
    e_lo, e_hi = DOMAIN_Q['ekurt']
    gap = DOMAIN_Q['shape_gap']
    # skew = m3 / v^1.5 compared exactly through m3^2 versus skew^2 v^3.
    _need(m3q >= 0 or m3q * m3q <= s_lo * s_lo * v3, 'skew_lo', val=m3)
    _need(m3q <= 0 or m3q * m3q <= s_hi * s_hi * v3, 'skew_hi', val=m3)
    _need(m3q == 0 or m3q * m3q >= gap * gap * v3, 'skew_gap', val=m3)
    _need(k4q >= e_lo * v2, 'ekurt_lo', val=k4)
    _need(k4q <= e_hi * v2, 'ekurt_hi', val=k4)
    _need(k4q == 0 or abs(k4q) >= gap * v2, 'ekurt_gap', val=k4)
    return vq, m3q, k4q


def _comp_q(comps: object) -> list[tuple[Fraction, Fraction, Fraction]]:
    """Exact components (w / sum w, mu, vv) of every positive-weight input.

    Each value is validated exactly and never rounded; the weights are
    normalized in exact rational arithmetic, so the result is the probability
    law sum_i (w_i / sum w) N(mu_i, vv_i) of the inputs.
    """
    _need(type(comps) in (list, tuple), 'comps_type', type(comps).__name__)
    n_lo, n_hi = DOMAIN['comp_n']
    _need(n_lo <= len(comps) <= n_hi, 'comps_n', str(len(comps)))
    rows = []
    for comp in comps:
        _need(type(comp) in (list, tuple) and len(comp) == 3, 'comp_shape',
              val=comp)
        rows.append(tuple(_ranged(x, name) for x, name in zip(
            comp, ('comp_w', 'comp_mu', 'comp_vv'))))
    w_sum = sum(w for w, _, _ in rows)
    _need(abs(w_sum - 1) <= DOMAIN_Q['comp_wsum_tol'], 'comp_wsum',
          f'sum w - 1 = {float(w_sum - 1)!r}')
    return [(w / w_sum, mu, vv) for w, mu, vv in rows if w > 0]


def _k_list_arg(k_list: object) -> tuple[Fraction, ...]:
    """Exact strikes of a strike list for mp_eval_mixture."""
    _need(type(k_list) in (list, tuple), 'k_list_type', type(k_list).__name__)
    lo, hi = DOMAIN['k_list_n']
    _need(lo <= len(k_list) <= hi, 'k_list_n', str(len(k_list)))
    return tuple(_ranged(k, 'k') for k in k_list)


def _path_arg(path: object, name: str, *, is_dir: bool = False) -> Path:
    """Validate a str/Path argument naming an existing file (or directory).

    Any OS refusal (a name too long, a NUL byte, a permission error) is a
    DomainError like a missing path.
    """
    _need(type(path) is str or isinstance(path, Path), f'{name}_type',
          type(path).__name__)
    p = Path(path)
    try:
        ok = p.is_dir() if is_dir else p.is_file()
    except (OSError, ValueError) as exc:
        raise DomainError(f'{name}_exists',
                          f'{_show(str(p))}: {type(exc).__name__}') from None
    _need(ok, f'{name}_exists', val=str(p))
    return p


def _typed_tree(obj: object, tag: str) -> object:
    """Type-tagged JSON tree of obj: dict, list, tuple, str, int, float, bool
    and None by exact type (no subclasses), str keys only.  A cycle recurses
    until RecursionError, which _typed_sha256 refuses like deep nesting."""
    t = type(obj)
    if t is dict:
        _need(all(type(key) is str for key in obj), f'{tag}_json',
              'non-str dict key')
        return {'d': [[key, _typed_tree(obj[key], tag)]
                      for key in sorted(obj)]}
    if t is list or t is tuple:
        return {t.__name__[0]: [_typed_tree(e, tag) for e in obj]}
    leaf = {str: 's', int: 'i', float: 'f', bool: 'b', type(None): 'n'}
    _need(t in leaf, f'{tag}_json', t.__name__)
    _need(t is not float or math.isfinite(obj), f'{tag}_json', 'non-finite')
    return {leaf[t]: obj}


def _typed_sha256(obj: object, tag: str) -> str:
    """SHA-256 of obj's type-tagged canonical JSON (1, 1.0, True, list and
    tuple all differ)."""
    try:
        text = json.dumps(_typed_tree(obj, tag), allow_nan=False,
                          separators=(',', ':'))
    except RecursionError:
        raise DomainError(f'{tag}_json', 'cyclic or nested too deep') from None
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def _pinned_obj(obj: object, key: str, tag: str) -> None:
    """Require obj to be the deposited object pinned as EXPECTED_TYPED[key]."""
    _need(_typed_sha256(obj, tag) == EXPECTED_TYPED_SHA256[key], tag, key)


def _reject_json_constant(token: str) -> object:
    """Fail closed on non-standard JSON constants (NaN, Infinity, -Infinity)."""
    raise ValueError(f'non-standard JSON constant not allowed: {token!r}')


def _load_strict_json(path: Path) -> dict:
    """Parse a JSON file under strict RFC 8259 rules (no NaN/Infinity tokens)."""
    return json.loads(
        path.read_text(encoding='utf-8'),
        parse_constant=_reject_json_constant,
    )


def _is_finite_num(x: object) -> bool:
    """Return True iff x is a finite real scalar (float, int, or mp.mpf)."""
    if isinstance(x, mp.mpf):
        return bool(mp.isfinite(x))
    return math.isfinite(float(x))


def _validate_components(
    comps: list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
) -> None:
    """Fail closed if any mixture component has nonfinite or invalid parameters."""
    if not comps:
        raise ValueError('mixture components list must be non-empty')
    w_sum = mp.mpf(0)
    for idx, (w, mu, vv) in enumerate(comps):
        if not (_is_finite_num(w) and _is_finite_num(mu) and _is_finite_num(vv)):
            raise ValueError(
                f'nonfinite component parameter at index {idx}: {(w, mu, vv)!r}'
            )
        if w < 0 or vv < 0:
            raise ValueError(
                f'invalid negative weight or variance at index {idx}: {(w, mu, vv)!r}'
            )
        w_sum += mp.mpf(w)
    if not (w_sum > 0):
        raise ValueError('mixture total weight must be strictly positive')


def _float_moments_match(
    comps: list[tuple[float, float, float]],
    v: float,
    m3: float,
    k4_eff: float,
    tol: float = 1e-10,
) -> bool:
    """Return True iff float64 components are all finite, positive-weight, and match moments."""
    w_sum = 0.0
    m1 = 0.0
    for w, mu, vv in comps:
        if not (
            math.isfinite(w)
            and math.isfinite(mu)
            and math.isfinite(vv)
            and w > 0.0
            and vv >= 0.0
        ):
            return False
        w_sum += w
        m1 += w * mu
    if abs(w_sum - 1.0) > tol or not math.isfinite(m1):
        return False
    vr = 0.0
    v_bar = 0.0
    s_shift = 0.0
    m3r = 0.0
    d4_sum = 0.0
    for w, mu, vv in comps:
        d = mu - m1
        d2 = d * d
        v_bar += w * vv
        s_shift += w * d2
        m3r += w * (d2 * d + 3.0 * d * vv)
        d4_sum += w * d2 * d2
    vr = v_bar + s_shift
    k4r = (
        (d4_sum - 3.0 * s_shift * s_shift)
        + 6.0 * sum(w * ((mu - m1) ** 2) * (vv - v_bar) for w, mu, vv in comps)
        + 3.0 * sum(w * ((vv - v_bar) ** 2) for w, _, vv in comps)
    )
    if not (math.isfinite(vr) and math.isfinite(m3r) and math.isfinite(k4r)):
        return False
    if abs(vr - v) > tol * v:
        return False
    if abs(m3r - m3) > tol * max(v ** 1.5, abs(m3)):
        return False
    if abs(k4r - k4_eff) > tol * max(v * v, abs(k4_eff)):
        return False
    return True


def _exact_interior_rel_margin_bits_q(
    vq: Fraction, m3q: Fraction, k4q: Fraction
) -> int | None:
    """Return bit-loss count of exact-rational Hamburger margin if > 0, else None."""
    if vq <= 0:
        return None
    margin_q = k4q * vq + 2 * (vq ** 3) - m3q * m3q
    if margin_q <= 0:
        return None
    scale_q = (vq ** 3) + m3q * m3q
    scale_bits = scale_q.numerator.bit_length() - scale_q.denominator.bit_length()
    margin_bits = margin_q.numerator.bit_length() - margin_q.denominator.bit_length()
    return max(0, scale_bits - margin_bits)


def _exact_interior_rel_margin_bits(v: float, m3: float, k4: float) -> int | None:
    """Return bit-loss count of Hamburger interior margin if strictly interior, else None."""
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v > 0.0):
        return None
    return _exact_interior_rel_margin_bits_q(Fraction(v), Fraction(m3), Fraction(k4))


def _needs_mp_inputs(v: float, m3: float, k4: float) -> bool:
    """Return True whenever inputs risk float64 cancellation, overflow, or underflow."""
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4)):
        return True
    if v < 1e-20 or v > 1e20:
        return True
    if m3 != 0.0 and (abs(m3) < 1e-20 or abs(m3) > 1e20):
        return True
    if k4 != 0.0 and (abs(k4) < 1e-20 or abs(k4) > 1e20):
        return True
    if m3 != 0.0 and (abs(m3) < 1e-6 * (v ** 1.5) or abs(m3) > 1e4 * (v ** 1.5)):
        return True
    if k4 != 0.0 and (abs(k4) < 1e-6 * (v * v) or abs(k4) > 1e8 * (v * v)):
        return True
    rel_bits = _exact_interior_rel_margin_bits(v, m3, k4)
    if rel_bits is not None and rel_bits >= 4:
        return True
    return False


def _needed_dps(v: float, m3: float, k4: float) -> int:
    """Choose mpmath decimal precision with >=80 guard digits beyond extreme scales."""
    base = _MP_DPS
    rel_bits = _exact_interior_rel_margin_bits(v, m3, k4)
    if rel_bits is not None and rel_bits > 0:
        base = max(base, int(math.ceil(rel_bits / 3.321928)) + 80)
    if math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v > 0.0:
        with mp.workdps(80):
            vm = mp.mpf(v)
            m3m = abs(mp.mpf(m3))
            k4m = abs(mp.mpf(k4))
            if vm < 1:
                base = max(base, int(math.ceil(float(-mp.log10(vm)))) + 80)
            elif vm > 1:
                base = max(base, int(math.ceil(float(mp.log10(vm)))) + 80)
            if k4m > 0:
                ek_ratio = k4m / (vm * vm)
                if ek_ratio > 1:
                    base = max(base, 4 * int(math.ceil(float(mp.log10(ek_ratio)))) + 80)
                elif ek_ratio < 1:
                    base = max(base, 2 * int(math.ceil(float(-mp.log10(ek_ratio)))) + 80)
            if m3m > 0:
                scale = max(k4m, vm * vm) / m3m
                if scale > 1:
                    base = max(base, 4 * int(math.ceil(float(mp.log10(scale)))) + 80)
                inv_scale = m3m / (vm ** mp.mpf('1.5'))
                if 0 < inv_scale < 1:
                    base = max(base, 4 * int(math.ceil(float(-mp.log10(inv_scale)))) + 80)
                elif inv_scale > 1:
                    base = max(base, 4 * int(math.ceil(float(mp.log10(inv_scale)))) + 80)
    return base


def _needed_dps_q(
    vq: Fraction, m3q: Fraction, k4q: Fraction, extra_bits: int = 0
) -> int:
    """Choose mpmath decimal precision for exact-rational moments in DOMAIN."""
    rel_bits = _exact_interior_rel_margin_bits_q(vq, m3q, k4q)
    margin_dps = (
        int(math.ceil(min(rel_bits, _BOUNDARY_SNAP_BITS) / 3.321928))
        if (rel_bits is not None and rel_bits > 0)
        else 0
    )
    extra_dps = (
        int(math.ceil(min(extra_bits, _BOUNDARY_SNAP_BITS) / 3.321928))
        if extra_bits > 0
        else 0
    )
    base = _needed_dps(float(vq), float(m3q), float(k4q))
    return max(_MP_DPS, base + margin_dps + extra_dps + 120, 120)


def _comps_need_mp(
    comps: list[tuple[object, object, object]],
    k: float | None = None,
) -> tuple[bool, int]:
    """Return (use_mpmath, dps) whenever components need high-precision log-weight math."""
    _validate_components(comps)
    has_mp = False
    max_mp_bits = 0
    max_abs_mu = 0.0
    min_pos_abs_mu = float('inf')
    min_w = float('inf')
    max_w = 0.0
    min_pos_vv = float('inf')
    max_vv = 0.0
    a_floats: list[float] = []
    for w, mu, vv in comps:
        for val in (w, mu, vv):
            if isinstance(val, mp.mpf):
                has_mp = True
                bc = int(val._mpf_[3])
                if bc > max_mp_bits:
                    max_mp_bits = bc
        if w > 0:
            try:
                wf = float(w)
            except OverflowError:
                wf = 1e300
            if wf < min_w:
                min_w = wf
            if wf > max_w:
                max_w = wf
            try:
                muf = float(mu)
                am = abs(muf)
            except OverflowError:
                muf = 1e300
                am = 1e300
            if am > max_abs_mu:
                max_abs_mu = am
            if 0.0 < am < min_pos_abs_mu:
                min_pos_abs_mu = am
            try:
                vf = float(vv)
            except OverflowError:
                vf = 1e300
            if 0.0 < vf < min_pos_vv:
                min_pos_vv = vf
            if vf > max_vv:
                max_vv = vf
            if math.isfinite(muf) and math.isfinite(vf):
                a_floats.append(muf + 0.5 * vf)
    min_pos_a_gap = float('inf')
    for i in range(len(a_floats)):
        for j in range(i + 1, len(a_floats)):
            gap = abs(a_floats[i] - a_floats[j])
            if 0.0 < gap < min_pos_a_gap:
                min_pos_a_gap = gap
    use_mp = (
        has_mp
        or (max_abs_mu > 1e2)
        or (min_w < 1e-12)
        or (max_w > 1e2)
        or (min_pos_vv < 1e-8)
        or (max_vv > 1e2)
        or (0.0 < min_pos_abs_mu < 1e-4)
        or (0.0 < min_pos_a_gap < 1e-4)
        or (k is not None and math.isfinite(k) and k > 0.0 and (k < 1e-6 or k > 1e6))
    )
    if not use_mp:
        return False, _MP_DPS
    dps = _MP_DPS
    if max_mp_bits > 0:
        dps = max(dps, int(math.ceil(max_mp_bits / 3.321928)) + 20)
    with mp.workdps(max(80, dps)):
        a_mps: list[mp.mpf] = []
        for w, mu, vv in comps:
            if w > 0:
                wm = mp.mpf(w)
                if 0 < wm < 1:
                    dps = max(dps, int(math.ceil(float(-mp.log10(wm)))) + 80)
                mum = mp.mpf(mu)
                vvm = mp.mpf(vv)
                amu = abs(mum)
                if amu > 1:
                    dps = max(dps, int(math.ceil(float(mp.log10(amu)))) + 80)
                elif amu > 0:
                    dps = max(dps, int(math.ceil(float(-mp.log10(amu)))) + 80)
                avv = abs(vvm)
                if avv > 1:
                    dps = max(dps, int(math.ceil(float(mp.log10(avv)))) + 80)
                elif avv > 0:
                    dps = max(dps, int(math.ceil(float(-mp.log10(avv)))) + 80)
                a_mps.append(mum + vvm / 2)
        max_a = max((abs(a) for a in a_mps), default=mp.mpf(0))
        for i in range(len(a_mps)):
            for j in range(i + 1, len(a_mps)):
                da = abs(a_mps[i] - a_mps[j])
                if 0 < da < 1:
                    dps = max(dps, int(math.ceil(float(-mp.log10(da)))) + 80)
                if max_a > 0 and 0 < da < max_a:
                    rel_da = da / max_a
                    if 0 < rel_da < 1:
                        dps = max(dps, int(math.ceil(float(-mp.log10(rel_da)))) + 80)
        if k is not None and math.isfinite(k) and k > 0.0:
            lk_abs = abs(mp.log(mp.mpf(k)))
            if 0 < lk_abs < 1:
                dps = max(dps, int(math.ceil(float(-mp.log10(lk_abs)))) + 80)
            elif lk_abs > 1:
                dps = max(dps, int(math.ceil(float(mp.log10(lk_abs)))) + 80)
    return True, dps


def _mp_martingale_shift_active(
    active: list[tuple[mp.mpf, mp.mpf, mp.mpf]],
) -> tuple[mp.mpf, list[tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf]]]:
    """Cancellation-free log-space martingale shift at active mpmath precision.

    Uses the relative ``expm1``/``log1p`` shift form whenever ``sum w_i exp(a_i - a_max)``
    stays above ``0.5`` so tiny shifts (e.g. ``2^-400`` or ``2^-926``) are never added
    to ``O(1)`` ``log(w_i)`` terms; falls back to log-weight LSE in rare-weight
    large-shift regimes where ``sum w_i exp(a_i - a_max) <= 0.5``.
    """
    ws = [w for w, _, _ in active]
    w_sum = sum(ws)
    w_norm = [w / w_sum for w in ws]
    a_vals = [mu + vv / 2 for _, mu, vv in active]
    a_max = max(a_vals)
    da_vals = [a - a_max for a in a_vals]
    s_expm1 = sum(wn * mp.expm1(da) for wn, da in zip(w_norm, da_vals))
    if s_expm1 > mp.mpf('-0.5'):
        lse_a = mp.log1p(s_expm1)
        dw = w_sum - 1
        log_w_sum = mp.log1p(dw) if abs(dw) < mp.mpf('0.25') else mp.log(w_sum)
        c = -(a_max + lse_a + log_w_sum)
        out_rel: list[tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf]] = []
        for (w, _, vv), da in zip(active, da_vals):
            log_fwd = (da - lse_a) - log_w_sum
            wf = w * mp.exp(log_fwd)
            out_rel.append((w, wf, log_fwd, vv))
        return c, out_rel
    log_ws = [mp.log(w) for w in ws]
    log_terms = [lw + a for lw, a in zip(log_ws, a_vals)]
    mmax = max(log_terms)
    lse_off = mp.log(sum(mp.exp(t - mmax) for t in log_terms))
    c = -(mmax + lse_off)
    out_lse: list[tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf]] = []
    for (w, _, vv), lw, lt in zip(active, log_ws, log_terms):
        lwf = (lt - mmax) - lse_off
        wf = mp.exp(lwf)
        log_fwd = lwf - lw
        out_lse.append((w, wf, log_fwd, vv))
    return c, out_lse


def _mp_erfcx(z: mp.mpf) -> mp.mpf:
    """Scaled complementary error function erfcx(z) = exp(z^2) * erfc(z) for z > 0."""
    if z <= 0:
        return mp.exp(z * z) * mp.erfc(z)
    if z > 10000:
        # Asymptotic series converges rapidly for z > 1e4 without exp(z^2) blowup.
        inv_sqrt_pi = 1 / mp.sqrt(mp.pi)
        inv_2z2 = mp.mpf(1) / (2 * z * z)
        term = inv_sqrt_pi / z
        total = term
        tol = mp.power(10, -(mp.mp.dps + 15))
        for n in range(1, 60):
            next_term = -term * (2 * n - 1) * inv_2z2
            if abs(next_term) >= abs(term):
                break
            total += next_term
            term = next_term
            if abs(term) <= abs(total) * tol:
                break
        return max(total, mp.mpf(0))
    extra = int(math.ceil(float(mp.log10(max(mp.mpf(1), z * z))))) + 30
    with mp.workdps(mp.mp.dps + extra):
        zm = +z
        return mp.exp(zm * zm) * mp.erfc(zm)


def _mp_erfcx_diff(z_lo: mp.mpf, z_hi: mp.mpf) -> mp.mpf:
    """Cancellation-free erfcx(z_lo) - erfcx(z_hi) > 0 for 0 < z_lo <= z_hi."""
    h = z_hi - z_lo
    if h <= 0:
        return mp.mpf(0)
    if z_lo > 10000:
        inv_sqrt_pi = 1 / mp.sqrt(mp.pi)
        u1 = 1 / z_lo
        u2 = 1 / z_hi
        du = h / (z_lo * z_hi)
        total = inv_sqrt_pi * du
        coeff = inv_sqrt_pi
        tol = mp.power(10, -(mp.mp.dps + 15))
        p1 = u1
        p2 = u2
        prev_abs = abs(total)
        for n in range(1, 50):
            coeff = -coeff * (2 * n - 1) / 2
            # u1^(2n+1) - u2^(2n+1) = (u1 - u2) * sum_{j=0}^{2n} u1^(2n-j) u2^j
            deg = 2 * n
            p1_sq = u1 * u1
            p2_sq = u2 * u2
            p1 *= p1_sq
            p2 *= p2_sq
            s_pow = mp.mpf(0)
            a_pow = mp.power(u1, deg)
            r_u = u2 / u1
            for _ in range(deg + 1):
                s_pow += a_pow
                a_pow *= r_u
            term = coeff * du * s_pow
            if abs(term) >= prev_abs:
                break
            total += term
            prev_abs = abs(term)
            if prev_abs <= abs(total) * tol:
                break
        return max(total, mp.mpf(0))
    extra_cancel = int(math.ceil(float(mp.log10(max(mp.mpf(1), z_hi / h))))) + 40
    extra_z = int(math.ceil(float(mp.log10(max(mp.mpf(1), min(z_hi, mp.mpf(10000)) ** 2))))) + 30
    with mp.workdps(mp.mp.dps + extra_cancel + extra_z):
        e_lo = _mp_erfcx(+z_lo)
        e_hi = _mp_erfcx(+z_hi)
        return max(e_lo - e_hi, mp.mpf(0))


def _mp_gauss_call_component(
    w: mp.mpf,
    wf: mp.mpf,
    log_fwd: mp.mpf,
    vv: mp.mpf,
    km: mp.mpf,
    lk: mp.mpf,
) -> mp.mpf:
    """Cancellation-free mpmath forward-normalized Gaussian call component."""
    if w <= 0:
        return mp.mpf(0)
    delta = log_fwd - lk
    if vv <= 0:
        if delta <= 0:
            return mp.mpf(0)
        return w * km * mp.expm1(delta) if delta < 1 else wf - w * km
    s = mp.sqrt(vv)
    d1 = (delta + vv / 2) / s
    d2 = (delta - vv / 2) / s
    inv_s2 = 1 / mp.sqrt(2)
    if abs(d1) <= 2 and abs(d2) <= 2:
        if delta == 0:
            return wf * mp.erf(s / (2 * mp.sqrt(2)))
        wk = w * km
        diff_fwd = wk * mp.expm1(delta) if abs(delta) < 1 else (wf - wk)
        e1 = mp.erf(d1 * inv_s2)
        e2 = mp.erf(d2 * inv_s2)
        if d1 * d2 <= 0:
            erf_diff = e1 - e2
        else:
            ratio = max(abs(d1), abs(d2)) / s
            if ratio > 10:
                extra = int(math.ceil(float(mp.log10(ratio)))) + 40
                if extra <= 500:
                    with mp.workdps(mp.mp.dps + extra):
                        d1_h = (delta + vv / 2) / s
                        d2_h = (delta - vv / 2) / s
                        inv_s2_h = 1 / mp.sqrt(2)
                        erf_diff = mp.erf(d1_h * inv_s2_h) - mp.erf(d2_h * inv_s2_h)
                else:
                    m_mid = (d1 + d2) * inv_s2 / 2
                    h_half = s * inv_s2 / 2
                    m2 = m_mid * m_mid
                    h2 = h_half * h_half
                    c2 = (2 * m2 - 1) / 3
                    c4 = (4 * m2 * m2 - 12 * m2 + 3) / 30
                    erf_diff = (2 / mp.sqrt(mp.pi)) * mp.exp(-m2) * (2 * h_half) * (
                        1 + c2 * h2 + c4 * h2 * h2
                    )
            else:
                erf_diff = e1 - e2
        val = (diff_fwd + diff_fwd * e1 + wk * erf_diff) / 2
        return max(val, mp.mpf(0))
    if d2 > 2:
        wk = w * km
        diff_fwd = wk * mp.expm1(delta) if abs(delta) < 1 else (wf - wk)
        z2 = d2 * inv_s2
        z1 = d1 * inv_s2
        # Exact identity: wf * exp(-z1^2) == wk * exp(-z2^2).
        log_pref = mp.log(wk) - z2 * z2 if wk > 0 else mp.mpf('-inf')
        if log_pref < mp.mpf('-1e6'):
            put_part = mp.mpf(0)
        else:
            put_part = mp.mpf('0.5') * mp.exp(log_pref) * _mp_erfcx_diff(z2, z1)
        return max(diff_fwd + put_part, mp.mpf(0))
    if d1 < -2:
        z1 = -d1 * inv_s2
        z2 = -d2 * inv_s2
        # Exact identity: wf * Phi(d1) - wk * Phi(d2) = 0.5 * wf * exp(-z1^2) * (erfcx(z1) - erfcx(z2)).
        log_pref = mp.log(wf) - z1 * z1 if wf > 0 else mp.mpf('-inf')
        if log_pref < mp.mpf('-1e6'):
            return mp.mpf(0)
        val = mp.mpf('0.5') * mp.exp(log_pref) * _mp_erfcx_diff(z1, z2)
        return max(val, mp.mpf(0))
    # Middle-spanning regime: d1 >= -2 and d2 <= 2 (with d1 - d2 = s > 0).
    if d1 > 2:
        z1 = d1 * inv_s2
        log_t1_tail = -z1 * z1
        t1_tail = (
            mp.mpf(0)
            if log_t1_tail < mp.mpf('-1e6')
            else mp.mpf('0.5') * mp.exp(log_t1_tail) * _mp_erfcx(z1)
        )
        term1 = wf * (1 - t1_tail)
    else:
        term1 = wf * mp.ncdf(d1)
    if d2 < -2:
        z2 = -d2 * inv_s2
        log_pref2 = mp.log(wf) - (d1 * d1) / 2 if wf > 0 else mp.mpf('-inf')
        if log_pref2 < mp.mpf('-1e6'):
            term2 = mp.mpf(0)
        else:
            term2 = mp.mpf('0.5') * mp.exp(log_pref2) * _mp_erfcx(z2)
    else:
        term2 = w * km * mp.ncdf(d2)
    return max(term1 - term2, mp.mpf(0))


def _log10_ratio(num: float, den: float) -> float:
    """log10(num / den) for positive finite num, den, finite even when the
    binary64 quotient overflows (den subnormal)."""
    q = num / den
    if math.isfinite(q):
        return math.log10(q)
    return math.log10(num) - math.log10(den)


def _gauss_call_component(
    w: float, wf: float, log_fwd: float, vv: float, k: float, log_k: float
) -> float:
    """Stable forward-normalized Gaussian call component for all vv >= 0."""
    if not (
        math.isfinite(w)
        and math.isfinite(wf)
        and math.isfinite(log_fwd)
        and math.isfinite(vv)
        and math.isfinite(k)
        and math.isfinite(log_k)
        and w >= 0.0
        and wf >= 0.0
        and vv >= 0.0
        and k > 0.0
    ):
        raise ValueError(
            f'invalid Gaussian call component inputs: {(w, wf, log_fwd, vv, k, log_k)!r}'
        )
    if w == 0.0:
        return 0.0
    if vv <= 0.0:
        delta0 = log_fwd - log_k
        if delta0 <= 0.0:
            return 0.0
        wk0 = w * k
        if delta0 < 1.0 and 1e-100 < wk0 < 1e100:
            val0 = wk0 * math.expm1(delta0)
            if math.isfinite(val0) and val0 > 0.0:
                return val0
        if 1e-100 < wf < 1e100 and 1e-100 < wk0 < 1e100 and delta0 >= 1.0:
            return max(wf - wk0, 0.0)
        with mp.workdps(max(_MP_DPS, 80)):
            km = mp.mpf(k)
            return float(
                _mp_gauss_call_component(
                    mp.mpf(w), mp.mpf(wf), mp.mpf(log_fwd), mp.mpf(0), km, mp.log(km)
                )
            )
    s = math.sqrt(vv)
    d1 = (log_fwd - log_k + 0.5 * vv) / s
    d2 = d1 - s
    delta_f = abs(log_fwd - log_k)
    wk_f = w * k
    needs_mp = (
        not (math.isfinite(d1) and math.isfinite(d2))
        or vv < 1e-8
        or s < 1e-4 * max(1.0, abs(d1), abs(d2))
        or (abs(d1) < 1e-3 and abs(d2) < 1e-3)
        or abs(d1) > 6.0
        or abs(d2) > 6.0
        or delta_f < 1e-3
        or wf <= 1e-100
        or wf >= 1e100
        or wk_f <= 1e-100
        or wk_f >= 1e100
    )
    if not needs_mp:
        if d2 > 2.0:
            val = (
                (wf - wk_f)
                + wk_f * _k_norm_cdf_scalar(-d2)
                - wf * _k_norm_cdf_scalar(-d1)
            )
        else:
            val = wf * _k_norm_cdf_scalar(d1) - wk_f * _k_norm_cdf_scalar(d2)
        if math.isfinite(val) and val > 0.0:
            return val
    dps = _MP_DPS
    if 0.0 < vv < 1.0:
        dps = max(dps, int(math.ceil(-math.log10(vv))) + 80)
    elif vv > 1.0:
        dps = max(dps, int(math.ceil(math.log10(vv))) + 80)
    if 0.0 < delta_f < 1.0:
        dps = max(dps, int(math.ceil(-math.log10(delta_f))) + 80)
    elif delta_f > 1.0:
        dps = max(dps, int(math.ceil(math.log10(delta_f))) + 80)
    d_max = max(abs(d1), abs(d2)) if (math.isfinite(d1) and math.isfinite(d2)) else 1e6
    if d_max > 1.0:
        dps = max(dps, 2 * int(math.ceil(math.log10(d_max))) + 80)
    if s > 0.0 and d_max / s > 1.0:
        # d_max / s overflows to inf for subnormal s; take the log10 of the
        # ratio as a difference of logs then.
        dps = max(dps, int(math.ceil(_log10_ratio(d_max, s))) + 80)
    with mp.workdps(dps):
        km = mp.mpf(k)
        return float(
            _mp_gauss_call_component(
                mp.mpf(w),
                mp.mpf(wf),
                mp.mpf(log_fwd),
                mp.mpf(vv),
                km,
                mp.log(km),
            )
        )


def sha256_file(path: Path) -> str:
    """Return lowercase hexadecimal SHA-256 digest of an existing file."""
    path = _path_arg(path, 'path')
    h = hashlib.sha256()
    try:
        with path.open('rb') as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b''):
                h.update(chunk)
    except OSError as exc:
        raise DomainError('path_read', f'{_show(str(path))}: '
                          f'{type(exc).__name__}') from None
    return h.hexdigest()


def _k_norm_cdf_scalar(x: float) -> float:
    """Standard normal CDF Phi(x) via math.erfc."""
    return 0.5 * math.erfc(-x * _INV_SQRT2)


def _k_bs_call_scalar(k: float, v: float) -> float:
    """Forward-normalized Black-Scholes call price E[(e^X - k)_+] for all v >= 0."""
    if not (math.isfinite(k) and math.isfinite(v) and k >= 0.0 and v >= 0.0):
        raise ValueError(f'invalid _k_bs_call_scalar inputs: k={k!r}, v={v!r}')
    if k == 0.0:
        return 1.0
    return _gauss_call_component(1.0, 1.0, 0.0, v, k, math.log(k))


def _k_solve_depressed_cubic_pos(a: float, b: float, rhs: float) -> float:
    """Unique positive root u > 0 of a u^3 + b u = rhs (a > 0, rhs > 0).

    Dispatches extreme inputs or subnormal/overflowing intermediate ratios
    b/a, rhs/a to 80-digit mpmath using the original (a, b, rhs) coefficients
    before dividing, then rescales u = S * z with S = max(sqrt(|b/a|), cbrt(rhs/a))
    and applies Cardano-Viete seeding plus Newton root polishing.
    """
    if not (
        math.isfinite(a)
        and math.isfinite(b)
        and math.isfinite(rhs)
        and a > 0.0
        and rhs > 0.0
    ):
        raise ValueError(
            f'solve_depressed_cubic_pos requires finite a > 0 and rhs > 0; got {(a, b, rhs)!r}'
        )
    if (
        min(a, rhs) < 1e-290
        or (b != 0.0 and abs(b) < 1e-290)
        or max(a, abs(b), rhs) > 1e290
    ):
        with mp.workdps(max(_MP_DPS, 80)):
            return float(_mp_solve_depressed_cubic_pos(mp.mpf(a), mp.mpf(b), mp.mpf(rhs)))
    p = b / a
    q = rhs / a
    if (
        not (math.isfinite(p) and math.isfinite(q))
        or q < 1e-290
        or q > 1e290
        or (b != 0.0 and (abs(p) < 1e-290 or abs(p) > 1e290))
    ):
        with mp.workdps(max(_MP_DPS, 80)):
            return float(_mp_solve_depressed_cubic_pos(mp.mpf(a), mp.mpf(b), mp.mpf(rhs)))
    s_p = math.sqrt(abs(p)) if p != 0.0 else 0.0
    s_q = q ** (1.0 / 3.0) if q > 0.0 else 0.0
    scale = max(s_p, s_q)
    if (
        not math.isfinite(scale)
        or scale <= 1e-90
        or scale >= 1e90
    ):
        with mp.workdps(max(_MP_DPS, 80)):
            return float(_mp_solve_depressed_cubic_pos(mp.mpf(a), mp.mpf(b), mp.mpf(rhs)))
    p_s = (p / scale) / scale
    q_s = ((q / scale) / scale) / scale
    if not math.isfinite(p_s) or not math.isfinite(q_s) or q_s < 1e-290:
        with mp.workdps(max(_MP_DPS, 80)):
            return float(_mp_solve_depressed_cubic_pos(mp.mpf(a), mp.mpf(b), mp.mpf(rhs)))
    if abs(p_s) <= 1e-100:
        z = q_s ** (1.0 / 3.0)
    elif p_s > 0.0:
        if q_s <= 1e-150:
            z = q_s / p_s
        else:
            r_s = math.sqrt(p_s / 3.0)
            z = 2.0 * r_s * math.sinh(math.asinh(q_s / (2.0 * (r_s ** 3))) / 3.0)
    else:
        r_s = math.sqrt(-p_s / 3.0)
        arg = q_s / (2.0 * (r_s ** 3))
        if arg >= 1.0:
            z = 2.0 * r_s * math.cosh(math.acosh(arg) / 3.0)
        else:
            z = 2.0 * r_s * math.cos(math.acos(max(-1.0, min(1.0, arg))) / 3.0)
    z_floor = math.sqrt(-p_s) if p_s < 0.0 else 0.0
    for _ in range(10):
        f = (z * z + p_s) * z - q_s
        df = 3.0 * z * z + p_s
        if df <= 0.0:
            break
        z_next = z - f / df
        if z_next <= z_floor:
            z_next = 0.5 * (z + z_floor) if z_floor > 0.0 else 0.5 * z
        if abs(z_next - z) <= 1e-15 * max(1.0, abs(z)):
            z = z_next
            break
        z = z_next
    u = scale * z
    if math.isfinite(u) and u >= 1e-290:
        return u
    with mp.workdps(max(_MP_DPS, 80)):
        u_mp = float(_mp_solve_depressed_cubic_pos(mp.mpf(a), mp.mpf(b), mp.mpf(rhs)))
    return u_mp if (math.isfinite(u_mp) and u_mp > 0.0) else math.nextafter(0.0, 1.0)


def _mp_solve_depressed_cubic_pos(a: mp.mpf, b: mp.mpf, rhs: mp.mpf) -> mp.mpf:
    """Scale-safe working-precision mpmath unique positive root of a u^3 + b u = rhs."""
    if not (mp.isfinite(a) and mp.isfinite(b) and mp.isfinite(rhs) and a > 0 and rhs > 0):
        raise ValueError(
            f'_mp_solve_depressed_cubic_pos requires finite a > 0 and rhs > 0; got {(a, b, rhs)!r}'
        )
    p = b / a
    q = rhs / a
    s_p = mp.sqrt(abs(p)) if p != 0 else mp.mpf(0)
    s_q = mp.cbrt(q) if q > 0 else mp.mpf(0)
    scale = max(s_p, s_q)
    if scale == 0:
        return mp.mpf(0)
    p_s = (p / scale) / scale
    q_s = ((q / scale) / scale) / scale
    tiny_p = mp.power(10, -(mp.mp.dps + 20))
    if abs(p_s) <= tiny_p:
        z = mp.cbrt(q_s)
    elif p_s > 0:
        if q_s <= tiny_p:
            z = q_s / p_s
        else:
            r_s = mp.sqrt(p_s / 3)
            z = 2 * r_s * mp.sinh(mp.asinh(q_s / (2 * (r_s ** 3))) / 3)
    else:
        r_s = mp.sqrt(-p_s / 3)
        arg = q_s / (2 * (r_s ** 3))
        if arg >= 1:
            z = 2 * r_s * mp.cosh(mp.acosh(arg) / 3)
        else:
            z = 2 * r_s * mp.cos(mp.acos(max(mp.mpf(-1), min(mp.mpf(1), arg))) / 3)
    z_floor = mp.sqrt(-p_s) if p_s < 0 else mp.mpf(0)
    tol = mp.power(10, -(mp.mp.dps - 5))
    for _ in range(40):
        f = (z * z + p_s) * z - q_s
        df = 3 * z * z + p_s
        if df <= 0:
            break
        z_next = z - f / df
        if z_next <= z_floor:
            z_next = (z + z_floor) / 2
        if abs(z_next - z) <= tol * max(mp.mpf(1), abs(z)):
            z = z_next
            break
        z = z_next
    return scale * z


def _mp_bisect_depressed_cubic_pos(a: mp.mpf, b: mp.mpf, rhs: mp.mpf) -> mp.mpf:
    """Independent working-precision bisection solver for a u^3 + b u = rhs (a, rhs > 0)."""
    if not (mp.isfinite(a) and mp.isfinite(b) and mp.isfinite(rhs) and a > 0 and rhs > 0):
        raise ValueError(
            f'_mp_bisect_depressed_cubic_pos requires finite a > 0 and rhs > 0; got {(a, b, rhs)!r}'
        )
    if b < 0:
        lo = mp.sqrt(-b / a)
        hi = lo + mp.cbrt(rhs / a)
    else:
        lo = mp.mpf(0)
        hi = mp.cbrt(rhs / a)
        if b > 0:
            hi = min(hi, rhs / b)
    if hi <= lo:
        hi = lo + mp.mpf(1)
    while (a * hi * hi + b) * hi < rhs:
        hi *= 2
    iters = max(210, int(math.ceil(mp.mp.dps * 3.4)) + 10)
    for _ in range(iters):
        mid = (lo + hi) / 2
        if (a * mid * mid + b) * mid < rhs:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def _on_hamburger_boundary_q(
    vq: Fraction, m3q: Fraction, k4q: Fraction
) -> bool:
    """Return True iff exact rational (v, m3, k4) lies on or outside the cone."""
    if vq <= 0:
        return False
    return k4q * vq <= m3q * m3q - 2 * (vq ** 3)


def _on_hamburger_boundary_exact(v: float, m3: float, k4: float) -> bool:
    """Return True iff exact binary64 (v, m3, k4) lies on or outside the Hamburger cone."""
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v > 0.0):
        return False
    return _on_hamburger_boundary_q(Fraction(v), Fraction(m3), Fraction(k4))


def _mp_boundary_two_atom_components_q(
    vq: Fraction, m3q: Fraction, k4q: Fraction
) -> tuple[list[tuple[mp.mpf, mp.mpf, mp.mpf]], dict[str, mp.mpf]]:
    """Exact two-point boundary law (v1 = v2 = 0) from exact rational moments."""
    dps = max(_needed_dps_q(vq, m3q, k4q), 80)
    with mp.workdps(dps):
        vm = _qmp(vq)
        m3m = _qmp(m3q)
        zero = mp.mpf(0)
        if m3q == 0:
            s = mp.sqrt(vm)
            half = mp.mpf('0.5')
            comps = [(half, -s, zero), (half, s, zero)]
            return comps, {'mu2': s, 'v2': zero, 'lam': mp.mpf(1), 'u': vm, 'u_star': vm}
        sqrt_v = mp.sqrt(vm)
        x = -sqrt_v if m3q < 0 else sqrt_v
        r = abs(m3m) / (vm * sqrt_v)
        s2 = (mp.sqrt(r * r + 4) + r) / 2
        s1 = 1 / s2
        w2 = s1 / (s1 + s2)
        w1 = 1 - w2
        mu1 = -s1 * x
        mu2 = s2 * x
        comps = [(w1, mu1, zero), (w2, mu2, zero)]
        _validate_components(comps)
        return comps, {'mu2': mu2, 'v2': zero, 'lam': mp.mpf(1), 'u': vm, 'u_star': vm}


def _mp_boundary_two_atom_components(
    v_in: float, m3_in: float, k4_in: float
) -> tuple[list[tuple[mp.mpf, mp.mpf, mp.mpf]], dict[str, mp.mpf]]:
    """Exact two-point boundary law (v1 = v2 = 0) shared by all three M2GM operators."""
    if not (math.isfinite(v_in) and math.isfinite(m3_in) and math.isfinite(k4_in) and v_in >= 0.0):
        raise ValueError(f'invalid moment inputs: {(v_in, m3_in, k4_in)!r}')
    if v_in == 0.0:
        if m3_in != 0.0 or k4_in != 0.0:
            raise ValueError('zero variance requires m3 == 0 and k4 == 0')
        zero = mp.mpf(0)
        half = mp.mpf('0.5')
        return [(half, zero, zero), (half, zero, zero)], {
            'mu2': zero, 'v2': zero, 'lam': zero, 'u': zero, 'u_star': zero,
        }
    dps = max(_needed_dps(v_in, m3_in, k4_in), 80)
    with mp.workdps(dps):
        vm = mp.mpf(v_in)
        m3m = mp.mpf(m3_in)
        zero = mp.mpf(0)
        if m3m == 0:
            s = mp.sqrt(vm)
            half = mp.mpf('0.5')
            comps = [(half, -s, zero), (half, s, zero)]
            return comps, {'mu2': s, 'v2': zero, 'lam': mp.mpf(1), 'u': vm, 'u_star': vm}
        sqrt_v = mp.sqrt(vm)
        x = -sqrt_v if m3m < 0 else sqrt_v
        r = abs(m3m) / (vm * sqrt_v)
        s2 = (mp.sqrt(r * r + 4) + r) / 2
        s1 = 1 / s2
        w2 = s1 / (s1 + s2)
        w1 = 1 - w2
        mu1 = -s1 * x
        mu2 = s2 * x
        comps = [(w1, mu1, zero), (w2, mu2, zero)]
        _validate_components(comps)
        return comps, {'mu2': mu2, 'v2': zero, 'lam': mp.mpf(1), 'u': vm, 'u_star': vm}


def _k_mp_m2gm_reg_components(
    v_in: float,
    m3_in: float,
    k4_in: float,
    *,
    use_bisection: bool = False,
) -> tuple[list[tuple[mp.mpf, mp.mpf, mp.mpf]], dict[str, mp.mpf]]:
    """High-precision mpmath evaluation of Lean's exact m2gmRegMeasure formulas.

    Uses exact IEEE-754 binary64 lifts ``mp.mpf(x)`` (not decimal ``repr`` strings)
    and dynamic ``_needed_dps`` precision while tracking ``1 - lam`` directly to
    eliminate catastrophic cancellation as ``m3 -> 0±``.
    """
    if not (math.isfinite(v_in) and math.isfinite(m3_in) and math.isfinite(k4_in) and v_in >= 0.0):
        raise ValueError(f'invalid moment inputs: {(v_in, m3_in, k4_in)!r}')
    if v_in == 0.0:
        return _mp_boundary_two_atom_components(v_in, m3_in, k4_in)
    if _on_hamburger_boundary_exact(v_in, m3_in, k4_in):
        return _mp_boundary_two_atom_components(v_in, m3_in, k4_in)
    dps = _needed_dps(v_in, m3_in, k4_in)
    with mp.workdps(dps):
        v = mp.mpf(v_in)
        m3 = mp.mpf(m3_in)
        k4 = mp.mpf(k4_in)
        k4_min = (m3 * m3) / v - 2 * v * v
        k4_eff = max(k4, k4_min)
        if m3 == 0:
            if k4_eff == 0:
                half = mp.mpf('0.5')
                comps = [(half, mp.mpf(0), v), (half, mp.mpf(0), v)]
                return comps, {'mu2': mp.mpf(0), 'v2': v, 'lam': mp.mpf(0), 'u': mp.mpf(0)}
            if k4_eff > 0:
                r = mp.sqrt(3 * k4_eff) / v
                s2 = (mp.sqrt(r * r + 4) + r) / 2
                s1 = 1 / s2
                w2 = s1 / (s1 + s2)
                w1 = 1 - w2
                y = mp.sqrt(k4_eff / 3)
                v1 = max(v - s1 * y, mp.mpf(0))
                v2 = max(v + s2 * y, mp.mpf(0))
                comps = [(w1, mp.mpf(0), v1), (w2, mp.mpf(0), v2)]
                return comps, {'mu2': mp.mpf(0), 'v2': v2, 'lam': mp.mpf(0), 'u': mp.mpf(0)}
            u = min(v, mp.sqrt(-k4_eff / 2))
            s = mp.sqrt(u)
            diff_q = 2 * Fraction(v_in) ** 2 + Fraction(k4_in)
            v0 = mp.mpf(0) if diff_q <= 0 else _qmp(diff_q) / (2 * (v + u))
            half = mp.mpf('0.5')
            comps = [(half, -s, v0), (half, s, v0)]
            return comps, {'mu2': s, 'v2': v0, 'lam': mp.mpf(1), 'u': u}

        solver = _mp_bisect_depressed_cubic_pos if use_bisection else _mp_solve_depressed_cubic_pos
        m3_sq = m3 * m3
        u_star = min(solver(mp.mpf(2), k4_eff, m3_sq), v)
        denom_lam = 3 * v - 2 * u_star
        lam_min = min(mp.mpf(1), u_star / denom_lam)
        comp_min = max(mp.mpf(0), (3 * (v - u_star)) / denom_lam)
        if m3 < 0:
            comp_guard = min(mp.mpf(1), (2 * u_star) / abs(m3))
            one_minus_lam = min(comp_min, comp_guard)
            lam = 1 - one_minus_lam
        else:
            lam = lam_min
            one_minus_lam = comp_min
        lam = min(max(lam, mp.mpf(0)), mp.mpf(1))
        one_minus_lam = min(max(one_minus_lam, mp.mpf(0)), mp.mpf(1))
        if lam <= mp.mpf('0.5'):
            rhs = (1 + 4 * lam - 2 * lam * lam) * m3_sq
        else:
            rhs = (3 - 2 * one_minus_lam * one_minus_lam) * m3_sq
        u = min(solver(mp.mpf(6), 3 * k4_eff, rhs), v)
        sqrt_u = mp.sqrt(u)
        x = -sqrt_u if m3 < 0 else sqrt_u
        a_val = abs(m3) / sqrt_u
        b_val = lam * a_val
        y = one_minus_lam * a_val / 3
        r = b_val / u
        s2 = (mp.sqrt(r * r + 4) + r) / 2
        s1 = 1 / s2
        w2 = s1 / (s1 + s2)
        w1 = 1 - w2
        mu1 = -s1 * x
        mu2 = s2 * x
        v1 = max(v - u - s1 * y, mp.mpf(0))
        v2 = max(v - u + s2 * y, mp.mpf(0))
        if (v1 <= 0 or v2 <= 0) and not use_bisection:
            return _k_mp_m2gm_reg_components(v_in, m3_in, k4_in, use_bisection=True)
        comps = [(w1, mu1, v1), (w2, mu2, v2)]
        return comps, {'mu2': mu2, 'v2': v2, 'lam': lam, 'u': u, 'u_star': u_star}


def _k_mp_eval_mixture(
    comps: list[tuple[mp.mpf, mp.mpf, mp.mpf]],
    k_list: tuple[float, ...] = (0.5, 0.8, 1.0, 1.25, 2.0),
) -> tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf, list[mp.mpf]]:
    """High-precision mpmath evaluation of central moments, independent MGF(1), and calls."""
    _, dps = _comps_need_mp(comps)
    for k in k_list:
        _, dps_k = _comps_need_mp(comps, k=k)
        dps = max(dps, dps_k)
    with mp.workdps(dps):
        active = [(mp.mpf(w), mp.mpf(mu), mp.mpf(vv)) for w, mu, vv in comps if w > 0]
        c, shifted = _mp_martingale_shift_active(active)
        ws = [w for w, _, _ in active]
        mus = [mu + c for _, mu, _ in active]
        vs = [vv for _, _, vv in active]
        m1 = sum(w * mu for w, mu in zip(ws, mus))
        ds = [mu - m1 for mu in mus]
        v_bar = sum(w * vv for w, vv in zip(ws, vs))
        s_shift = sum(w * d * d for w, d in zip(ws, ds))
        v_tot = v_bar + s_shift
        m3_tot = sum(w * (d ** 3 + 3 * d * vv) for w, d, vv in zip(ws, ds, vs))
        k4_tot = (
            (sum(w * (d ** 4) for w, d in zip(ws, ds)) - 3 * s_shift * s_shift)
            + 6 * sum(w * d * d * (vv - v_bar) for w, d, vv in zip(ws, ds, vs))
            + 3 * sum(w * ((vv - v_bar) ** 2) for w, vv in zip(ws, vs))
        )
        # Independent MGF verification using the returned shifted means mu + c
        mgf1 = sum(
            w * mp.exp(mu_s + vv / 2)
            for w, mu_s, vv in zip(ws, mus, vs)
        )
        calls: list[mp.mpf] = []
        for k in k_list:
            km = mp.mpf(k)
            lk = mp.log(km)
            val = mp.mpf(0)
            for w, wf, lf, vv in shifted:
                val += _mp_gauss_call_component(w, wf, lf, vv, km, lk)
            calls.append(val)
        return v_tot, m3_tot, k4_tot, mgf1, calls


def _k_m2gm_reg_components(
    v: float, m3: float, k4: float
) -> tuple[
    list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
    dict[str, float | mp.mpf],
]:
    """Coupled-cubic M2GM-Reg mixture components and internal diagnostics.

    Matches Lean's exact zero test (``Challenge.lean:321-331``): takes the
    symmetric branch ONLY when ``m3 == 0.0``. For nonzero ``|m3| < 1e-8 v^{3/2}``,
    preserves ``mp.mpf`` outputs computed at dynamic ``_needed_dps`` precision
    so rare weights (e.g., ``p ~ 2.44e-395`` at ``m3 = -1e-100``) and ``1 - lam``
    never underflow ``float64``.
    """
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v >= 0.0):
        raise ValueError(f'invalid moment inputs: {(v, m3, k4)!r}')
    if v == 0.0:
        return _mp_boundary_two_atom_components(v, m3, k4)
    if _on_hamburger_boundary_exact(v, m3, k4):
        return _mp_boundary_two_atom_components(v, m3, k4)
    if _needs_mp_inputs(v, m3, k4):
        return _k_mp_m2gm_reg_components(v, m3, k4)

    k4_min = (m3 * m3) / v - 2.0 * v * v
    k4_eff = max(k4, k4_min)
    if m3 == 0.0:
        if k4_eff == 0.0:
            comps = [(0.5, 0.0, v), (0.5, 0.0, v)]
            return comps, {'mu2': 0.0, 'v2': v, 'lam': 0.0, 'u': 0.0}
        if k4_eff > 0.0:
            r = math.sqrt(3.0 * k4_eff) / v
            s2 = 0.5 * (math.sqrt(r * r + 4.0) + r)
            s1 = 1.0 / s2
            w1 = s2 / (s1 + s2)
            w2 = s1 / (s1 + s2)
            y = math.sqrt(k4_eff / 3.0)
            v1 = max(v - s1 * y, 0.0)
            v2 = max(v + s2 * y, 0.0)
            comps = [(w1, 0.0, v1), (w2, 0.0, v2)]
            return comps, {'mu2': 0.0, 'v2': v2, 'lam': 0.0, 'u': 0.0}
        u = min(v, math.sqrt(-0.5 * k4_eff))
        s = math.sqrt(u)
        diff = 2.0 * v * v + k4_eff
        v0 = max(diff / (2.0 * (v + u)), 0.0) if diff > 0.0 else 0.0
        if v0 < 0.05 * v:
            return _k_mp_m2gm_reg_components(v, m3, k4)
        comps = [(0.5, -s, v0), (0.5, s, v0)]
        return comps, {'mu2': s, 'v2': v0, 'lam': 1.0, 'u': u}

    m3_sq = m3 * m3
    u_star = min(_k_solve_depressed_cubic_pos(2.0, k4_eff, m3_sq), v)
    denom_lam = 3.0 * v - 2.0 * u_star
    if not math.isfinite(u_star) or u_star < 1e-140 or denom_lam <= 0.0:
        return _k_mp_m2gm_reg_components(v, m3, k4)
    lam_min = min(1.0, u_star / denom_lam)
    comp_min = max(0.0, (3.0 * (v - u_star)) / denom_lam)
    if m3 < 0.0:
        comp_guard = min(1.0, (2.0 * u_star) / abs(m3))
        one_minus_lam = min(comp_min, comp_guard)
        lam = 1.0 - one_minus_lam
    else:
        lam = lam_min
        one_minus_lam = comp_min
    lam = min(max(lam, 0.0), 1.0)
    one_minus_lam = min(max(one_minus_lam, 0.0), 1.0)
    if lam <= 0.5:
        rhs = (1.0 + 4.0 * lam - 2.0 * lam * lam) * m3_sq
    else:
        rhs = (3.0 - 2.0 * one_minus_lam * one_minus_lam) * m3_sq
    u = min(_k_solve_depressed_cubic_pos(6.0, 3.0 * k4_eff, rhs), v)
    if not math.isfinite(u) or u < 1e-140:
        return _k_mp_m2gm_reg_components(v, m3, k4)
    sqrt_u = math.sqrt(u)
    x = math.copysign(sqrt_u, m3)
    a_val = abs(m3) / sqrt_u
    b_val = lam * a_val
    y = one_minus_lam * a_val / 3.0
    r = b_val / u
    if not math.isfinite(r) or abs(r) > 1e70:
        return _k_mp_m2gm_reg_components(v, m3, k4)
    s2 = 0.5 * (math.sqrt(r * r + 4.0) + r)
    s1 = 1.0 / s2
    p = s1 / (s1 + s2)
    mu1 = -s1 * x
    mu2 = s2 * x
    v1 = max(v - u - s1 * y, 0.0)
    v2 = max(v - u + s2 * y, 0.0)
    comps = [(1.0 - p, mu1, v1), (p, mu2, v2)]
    if p < 1e-12 or v1 < 0.05 * v or v2 < 0.05 * v or not _float_moments_match(comps, v, m3, k4_eff):
        return _k_mp_m2gm_reg_components(v, m3, k4)
    _validate_components(comps)
    return comps, {'mu2': mu2, 'v2': v2, 'lam': lam, 'u': u, 'u_star': u_star}


def _mp_m2gm_eq_components(
    v: float, m3: float, k4: float
) -> list[tuple[mp.mpf, mp.mpf, mp.mpf]]:
    """High-precision mpmath evaluation of M2GM-Jump / M2GM-Eq components."""
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v >= 0.0):
        raise ValueError(f'invalid moment inputs: {(v, m3, k4)!r}')
    if v == 0.0:
        if m3 != 0.0 or k4 != 0.0:
            raise ValueError('zero variance requires m3 == 0 and k4 == 0')
        return [(mp.mpf(1), mp.mpf(0), mp.mpf(0))]
    if _on_hamburger_boundary_exact(v, m3, k4):
        return _mp_boundary_two_atom_components(v, m3, k4)[0]
    dps = _needed_dps(v, m3, k4)
    with mp.workdps(dps):
        vm = mp.mpf(v)
        m3m = mp.mpf(m3)
        k4m = max(mp.mpf(k4), (m3m * m3m) / vm - 2 * vm * vm)
        if m3m == 0:
            if k4m == 0:
                return [(mp.mpf(1), mp.mpf(0), vm)]
            if k4m < 0:
                u = min(vm, mp.sqrt(-k4m / 2))
                s = mp.sqrt(u)
                diff_q = 2 * Fraction(v) ** 2 + Fraction(k4)
                v0 = mp.mpf(0) if diff_q <= 0 else _qmp(diff_q) / (2 * (vm + u))
                half = mp.mpf('0.5')
                return [(half, -s, v0), (half, s, v0)]
            denom_m = 3 * vm * vm + 2 * k4m
            pm = (3 * vm * vm) / denom_m
            qm = (2 * k4m) / denom_m
            delta_m = denom_m / (3 * mp.sqrt(2) * vm)
            return [
                (qm, mp.mpf(0), max(vm - pm * delta_m, mp.mpf(0))),
                (pm, mp.mpf(0), vm + qm * delta_m),
            ]
        u = min(_mp_solve_depressed_cubic_pos(mp.mpf(2), k4m, m3m * m3m), vm)
        if u >= vm:
            u = min(_mp_bisect_depressed_cubic_pos(mp.mpf(2), k4m, m3m * m3m), vm)
        v0 = max(vm - u, mp.mpf(0))
        a_u = 2 * u * mp.sqrt(u)
        t = abs(m3m)
        denom = mp.hypot(a_u, t)
        w1 = (denom + t) / (2 * denom)
        w2 = (a_u / denom) * (a_u / (2 * (denom + t)))
        d_mag = denom / u
        d = -d_mag if m3m < 0 else d_mag
        comps_mp = [(w1, -w2 * d, v0), (w2, w1 * d, v0)]
        _validate_components(comps_mp)
        return comps_mp


def _k_m2gm_eq_components(
    v: float, m3: float, k4: float
) -> list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]]:
    """Equal-variance M2GM-Jump / M2GM-Eq two-Gaussian martingale mixture.

    Computes 1 - 2p = |m3| / hypot(2 u^{3/2}, |m3|) directly without forming
    q = 1 / (4 + m3^2 / u^3), eliminating skew erasure when m3^2 / u^3 < eps,
    and dispatches to dynamic-precision mpmath for extreme scales or small skews.
    """
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v >= 0.0):
        raise ValueError(f'invalid moment inputs: {(v, m3, k4)!r}')
    if v == 0.0:
        if m3 != 0.0 or k4 != 0.0:
            raise ValueError('zero variance requires m3 == 0 and k4 == 0')
        return [(1.0, 0.0, 0.0)]
    if _on_hamburger_boundary_exact(v, m3, k4):
        return _mp_boundary_two_atom_components(v, m3, k4)[0]
    if _needs_mp_inputs(v, m3, k4):
        return _mp_m2gm_eq_components(v, m3, k4)

    k4_min = (m3 * m3) / v - 2.0 * v * v
    k4_eff = max(k4, k4_min)
    if m3 == 0.0:
        if k4_eff == 0.0:
            return [(1.0, 0.0, v)]
        if k4_eff < 0.0:
            u = min(v, math.sqrt(-0.5 * k4_eff))
            s = math.sqrt(u)
            diff = 2.0 * v * v + k4_eff
            v0 = max(diff / (2.0 * (v + u)), 0.0) if diff > 0.0 else 0.0
            if v0 < 0.05 * v:
                return _mp_m2gm_eq_components(v, m3, k4)
            comps = [(0.5, -s, v0), (0.5, s, v0)]
            return comps if _float_moments_match(comps, v, m3, k4_eff) else _mp_m2gm_eq_components(v, m3, k4)
        denom = 3.0 * v * v + 2.0 * k4_eff
        p = (3.0 * v * v) / denom
        q = (2.0 * k4_eff) / denom
        delta = denom / (3.0 * math.sqrt(2.0) * v)
        comps = [
            (q, 0.0, max(v - p * delta, 0.0)),
            (p, 0.0, v + q * delta),
        ]
        return comps if _float_moments_match(comps, v, m3, k4_eff) else _mp_m2gm_eq_components(v, m3, k4)
    u = min(_k_solve_depressed_cubic_pos(2.0, k4_eff, m3 * m3), v)
    if not math.isfinite(u) or u < 1e-140:
        return _mp_m2gm_eq_components(v, m3, k4)
    v0 = max(v - u, 0.0)
    a_u = 2.0 * u * math.sqrt(u)
    t = abs(m3)
    denom = math.hypot(a_u, t)
    if not math.isfinite(denom) or denom <= 0.0:
        return _mp_m2gm_eq_components(v, m3, k4)
    w1 = (denom + t) / (2.0 * denom)
    w2 = (a_u / denom) * (a_u / (2.0 * (denom + t)))
    d = math.copysign(denom / u, m3)
    comps = [(w1, -w2 * d, v0), (w2, w1 * d, v0)]
    if w2 < 1e-12 or v0 < 0.05 * v or not _float_moments_match(comps, v, m3, k4_eff):
        return _mp_m2gm_eq_components(v, m3, k4)
    _validate_components(comps)
    return comps


def _svshift_feasible_q(
    vq: Fraction, m3q: Fraction, k4q: Fraction
) -> tuple[bool, int, bool]:
    """Exact rational decision of Defs.lean's inclusive predicate u + |h| <= v.

    Returns ``(feasible, rel_margin_bits, on_exact_boundary)`` for exact
    rational inputs with ``vq > 0`` and ``m3q != 0``.
    """
    if vq <= 0 or m3q == 0:
        return False, 0, False
    m3_sq = m3q * m3q
    k4_min_q = m3_sq / vq - 2 * vq * vq
    k4_eff = max(k4q, k4_min_q)
    if 6 * (vq ** 3) + 3 * k4_eff * vq - m3_sq <= 0:
        return False, 0, False
    if k4_eff >= 3 * vq * vq:
        return False, 0, False
    if k4_eff <= -2 * vq * vq:
        return True, 0, False
    disc = 6 * vq * vq + k4_eff
    a_term = 9 * vq * (54 * vq * vq + 7 * k4_eff) - m3_sq
    b_term = 9 * (22 * vq * vq + k4_eff)
    if a_term < 0:
        return False, 0, False
    a2 = a_term * a_term
    diff = a2 - (b_term * b_term) * disc
    if diff < 0:
        return False, 0, False
    if diff == 0:
        return True, 0, True
    a2_bits = a2.numerator.bit_length() - a2.denominator.bit_length()
    d_bits = diff.numerator.bit_length() - diff.denominator.bit_length()
    return True, max(0, a2_bits - d_bits), False


def _svshift_sym_feasible_q(vq: Fraction, k4q: Fraction) -> bool:
    """Exact rational decision of Defs.lean's symmetric SVShift predicate 0 < k4 <= 3 v^2."""
    if vq <= 0:
        return False
    k4_eff = max(k4q, -2 * vq * vq)
    return 0 < k4_eff <= 3 * vq * vq


def _svshift_feasible_exact(v: float, m3: float, k4: float) -> bool:
    """Exact rational decision of Defs.lean's inclusive predicate u + |h| <= v.

    For exact binary64 inputs with m3 != 0, projects k4 onto the Hamburger cone
    in exact rational arithmetic and decides u + |m3| / (3 sqrt(u)) <= v for the
    unique positive root u of 6 u^3 + 3 k4 u = m3^2 with zero floating-point
    rounding (exact on the boundary u + |h| = v and on either side).
    """
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v > 0.0):
        return False
    return _svshift_feasible_q(Fraction(v), Fraction(m3), Fraction(k4))[0]


def _svshift_sym_feasible_exact(v: float, k4: float) -> bool:
    """Exact rational decision of Defs.lean's symmetric SVShift predicate 0 < k4 <= 3 v^2."""
    if not (math.isfinite(v) and math.isfinite(k4) and v > 0.0):
        return False
    return _svshift_sym_feasible_q(Fraction(v), Fraction(k4))


def _mp_m2gm_svshift_components(
    v: float, m3: float, k4: float
) -> list[tuple[mp.mpf, mp.mpf, mp.mpf]]:
    """High-precision mpmath evaluation of M2GM-SVShift components."""
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v >= 0.0):
        raise ValueError(f'invalid moment inputs: {(v, m3, k4)!r}')
    if v == 0.0:
        return _mp_boundary_two_atom_components(v, m3, k4)[0]
    if _on_hamburger_boundary_exact(v, m3, k4):
        return _mp_boundary_two_atom_components(v, m3, k4)[0]
    dps = _needed_dps(v, m3, k4)
    with mp.workdps(dps):
        vm = mp.mpf(v)
        m3m = mp.mpf(m3)
        k4m = max(mp.mpf(k4), (m3m * m3m) / vm - 2 * vm * vm)
        if m3m == 0:
            if _svshift_sym_feasible_exact(v, k4):
                rt = mp.sqrt(k4m / 3)
                diff_q = 3 * Fraction(v) ** 2 - Fraction(k4)
                v1 = mp.mpf(0) if diff_q <= 0 else _qmp(diff_q) / (3 * (vm + rt))
                half = mp.mpf('0.5')
                comps_mp = [
                    (half, mp.mpf(0), v1),
                    (half, mp.mpf(0), vm + rt),
                ]
                _validate_components(comps_mp)
                return comps_mp
            return _mp_m2gm_eq_components(v, 0.0, k4)
        if _svshift_feasible_exact(v, m3, k4):
            u = _mp_solve_depressed_cubic_pos(mp.mpf(6), 3 * k4m, m3m * m3m)
            s = mp.sqrt(u)
            h = m3m / (3 * s)
            half = mp.mpf('0.5')
            comps_mp = [
                (half, -s, max(vm - u - h, mp.mpf(0))),
                (half, s, max(vm - u + h, mp.mpf(0))),
            ]
            _validate_components(comps_mp)
            return comps_mp
    return _mp_m2gm_eq_components(v, m3, k4)


def _k_m2gm_svshift_components(
    v: float, m3: float, k4: float
) -> list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]]:
    """Equal-weight SV+Shift mixture with Hamburger-cone Jump extension."""
    if not (math.isfinite(v) and math.isfinite(m3) and math.isfinite(k4) and v >= 0.0):
        raise ValueError(f'invalid moment inputs: {(v, m3, k4)!r}')
    if v == 0.0:
        return _mp_boundary_two_atom_components(v, m3, k4)[0]
    if _on_hamburger_boundary_exact(v, m3, k4):
        return _mp_boundary_two_atom_components(v, m3, k4)[0]
    if _needs_mp_inputs(v, m3, k4):
        return _mp_m2gm_svshift_components(v, m3, k4)
    k4_min = (m3 * m3) / v - 2.0 * v * v
    k4_eff = max(k4, k4_min)
    if m3 == 0.0:
        if _svshift_sym_feasible_exact(v, k4):
            diff_sv = 3.0 * v * v - k4_eff
            rt = math.sqrt(k4_eff / 3.0)
            v1 = max(diff_sv / (3.0 * (v + rt)), 0.0)
            if v1 < 0.05 * v:
                return _mp_m2gm_svshift_components(v, 0.0, k4)
            comps = [(0.5, 0.0, v1), (0.5, 0.0, v + rt)]
            return comps if _float_moments_match(comps, v, m3, k4_eff) else _mp_m2gm_svshift_components(v, m3, k4)
        return _k_m2gm_eq_components(v, 0.0, k4)
    if _svshift_feasible_exact(v, m3, k4):
        u = _k_solve_depressed_cubic_pos(6.0, 3.0 * k4_eff, m3 * m3)
        if not math.isfinite(u) or u < 1e-140:
            return _mp_m2gm_svshift_components(v, m3, k4)
        s = math.sqrt(u)
        h = m3 / (3.0 * s)
        if v - u - abs(h) <= 0.05 * v:
            return _mp_m2gm_svshift_components(v, m3, k4)
        comps = [(0.5, -s, max(v - u - h, 0.0)), (0.5, s, max(v - u + h, 0.0))]
        if not _float_moments_match(comps, v, m3, k4_eff):
            return _mp_m2gm_svshift_components(v, m3, k4)
        _validate_components(comps)
        return comps
    return _k_m2gm_eq_components(v, m3, k4)


def _k_mix_martingale_shift(
    comps: list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
    *,
    min_dps: int = 0,
) -> tuple[float | mp.mpf, list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf, float | mp.mpf]]]:
    """Compute exact log-space martingale drift c and cancellation-free log-forwards."""
    use_mp, dps = _comps_need_mp(comps)
    if use_mp or min_dps > 0:
        with mp.workdps(max(dps, min_dps)):
            active = [(mp.mpf(w), mp.mpf(mu), mp.mpf(vv)) for w, mu, vv in comps if w > 0]
            return _mp_martingale_shift_active(active)
    active_f = [(float(w), float(mu), float(vv)) for w, mu, vv in comps if w > 0.0]
    ws_f = [w for w, _, _ in active_f]
    w_sum_f = sum(ws_f)
    a_f = [mu + 0.5 * vv for _, mu, vv in active_f]
    a_max_f = max(a_f)
    da_f = [a - a_max_f for a in a_f]
    s_expm1_f = sum((w / w_sum_f) * math.expm1(da) for w, da in zip(ws_f, da_f))
    if math.isfinite(s_expm1_f) and s_expm1_f > -0.5:
        lse_a_f = math.log1p(s_expm1_f)
        dw_f = w_sum_f - 1.0
        log_w_sum_f = math.log1p(dw_f) if abs(dw_f) < 0.25 else math.log(w_sum_f)
        c_f = -(a_max_f + lse_a_f + log_w_sum_f)
        out_rel_f = []
        for (w, _, vv), da in zip(active_f, da_f):
            log_fwd = (da - lse_a_f) - log_w_sum_f
            wf = w * math.exp(log_fwd) if log_fwd > -745.0 else 0.0
            out_rel_f.append((w, wf, log_fwd, vv))
        return c_f, out_rel_f
    log_ws_f = [math.log(w) for w in ws_f]
    log_terms_f = [lw + a for lw, a in zip(log_ws_f, a_f)]
    mmax_f = max(log_terms_f)
    lse_off_f = math.log(sum(math.exp(t - mmax_f) for t in log_terms_f))
    c_f = -(mmax_f + lse_off_f)
    out_f = []
    for (w, _, vv), lw, lt in zip(active_f, log_ws_f, log_terms_f):
        lwf = (lt - mmax_f) - lse_off_f
        wf = math.exp(lwf) if lwf > -745.0 else 0.0
        log_fwd = lwf - lw
        out_f.append((w, wf, log_fwd, vv))
    return c_f, out_f


def _k_mix_call_scalar(
    k: float, comps: list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]]
) -> float:
    """Forward-normalized martingale Gaussian-mixture European call price."""
    if not (math.isfinite(k) and k >= 0.0):
        raise ValueError(f'mix_call_scalar requires finite strike k >= 0; got {k!r}')
    if k == 0.0:
        _validate_components(comps)
        return 1.0
    use_mp, dps = _comps_need_mp(comps, k=k)
    if use_mp:
        with mp.workdps(dps):
            _, shifted_mp = _k_mix_martingale_shift(comps, min_dps=dps)
            km = mp.mpf(k)
            lk = mp.log(km)
            total_mp = mp.mpf(0)
            for w, wf, log_fwd, vv in shifted_mp:
                total_mp += _mp_gauss_call_component(w, wf, log_fwd, vv, km, lk)
            return float(total_mp)
    log_k = math.log(k)
    _, shifted = _k_mix_martingale_shift(comps)
    total = 0.0
    for w, wf, log_fwd, vv in shifted:
        total += _gauss_call_component(
            float(w), float(wf), float(log_fwd), float(vv), k, log_k
        )
    return total


def _k_corrado_su_jmn_scalar(k: float, v: float, m3: float, k4: float) -> float:
    """Jurczenko-Maillet-Negrea (2004) martingale-restricted Gram-Charlier call."""
    if not (
        math.isfinite(k)
        and math.isfinite(v)
        and math.isfinite(m3)
        and math.isfinite(k4)
        and k > 0.0
        and v >= 0.0
    ):
        raise ValueError(f'invalid _k_corrado_su_jmn_scalar inputs: {(k, v, m3, k4)!r}')
    if v == 0.0:
        if m3 != 0.0 or k4 != 0.0:
            raise ValueError('zero variance requires m3 == 0 and k4 == 0')
        return max(1.0 - k, 0.0)
    if m3 == 0.0 and k4 == 0.0:
        return _k_bs_call_scalar(k, v)
    use_mp = v < 1e-8 or v > 1e100 or k < 1e-6 or k > 1e6
    s = 0.0
    skew = 0.0
    ekurt = 0.0
    w = 0.0
    d = 0.0
    if not use_mp:
        s = math.sqrt(v)
        skew = m3 / (v ** 1.5)
        ekurt = k4 / (v * v)
        w = 1.0 + (skew / 6.0) * (s ** 3) + (ekurt / 24.0) * (s ** 4)
        if not (math.isfinite(w) and w > 0.0):
            raise ValueError(f'non-positive JMN normalization factor w={w!r}')
        d = (-math.log(k) + 0.5 * v - math.log(w)) / s
        if (
            not math.isfinite(d)
            or abs(d) > 6.0
            or abs(d - s) > 6.0
            or s < 1e-4 * max(1.0, abs(d), abs(d - s))
        ):
            use_mp = True
    if use_mp:
        dps = max(_MP_DPS, int(math.ceil(abs(math.log10(v)))) + 80)
        lk_abs = abs(math.log(k))
        if lk_abs > 1.0:
            dps = max(dps, int(math.ceil(math.log10(lk_abs))) + 80)
        if math.isfinite(d) and max(abs(d), abs(d - s)) > 1.0:
            d_max = max(abs(d), abs(d - s))
            dps = max(dps, 2 * int(math.ceil(math.log10(d_max))) + 80)
            if s > 0.0 and d_max / s > 1.0:
                dps = max(dps, int(math.ceil(_log10_ratio(d_max, s))) + 80)
        with mp.workdps(dps):
            vm = mp.mpf(v)
            m3m = mp.mpf(m3)
            k4m = mp.mpf(k4)
            km = mp.mpf(k)
            sm = mp.sqrt(vm)
            skew_m = m3m / (vm * sm)
            ekurt_m = k4m / (vm * vm)
            wm = 1 + m3m / 6 + k4m / 24
            if not (wm > 0):
                raise ValueError(f'non-positive JMN normalization factor w={float(wm)!r}')
            dm = (-mp.log(km) + vm / 2 - mp.log(wm)) / sm
            d2m = dm - sm
            inv_s2 = 1 / mp.sqrt(2)
            # Re-check precision budget against exact mpmath dm, d2m.
            d_max_m = max(abs(dm), abs(d2m))
            need_dps = dps
            if d_max_m > 1:
                need_dps = max(need_dps, 2 * int(math.ceil(float(mp.log10(d_max_m)))) + 80)
            if d_max_m / sm > 1:
                need_dps = max(need_dps, int(math.ceil(float(mp.log10(d_max_m / sm)))) + 80)
            with mp.workdps(need_dps):
                dm = (-mp.log(km) + vm / 2 - mp.log(wm)) / sm
                d2m = dm - sm
                inv_s2 = 1 / mp.sqrt(2)
                log_exp_d = -(dm * dm) / 2
                if log_exp_d < mp.mpf('-1e6'):
                    phi_m = mp.mpf(0)
                else:
                    phi_m = mp.exp(log_exp_d) / mp.sqrt(2 * mp.pi)
                if dm < -2:
                    if log_exp_d < mp.mpf('-1e6'):
                        bs_m = mp.mpf(0)
                    else:
                        bs_m = mp.mpf('0.5') * mp.exp(log_exp_d) * (
                            _mp_erfcx(-dm * inv_s2) - _mp_erfcx(-d2m * inv_s2) / wm
                        )
                elif d2m > 2:
                    if log_exp_d < mp.mpf('-1e6'):
                        tail_m = mp.mpf(0)
                    else:
                        tail_m = mp.mpf('0.5') * mp.exp(log_exp_d) * (
                            _mp_erfcx(d2m * inv_s2) / wm - _mp_erfcx(dm * inv_s2)
                        )
                    bs_m = (1 - km) + tail_m
                else:
                    bs_m = mp.ncdf(dm) - km * mp.ncdf(d2m)
                q3_m = (sm * (2 * sm - dm) * phi_m) / 6
                q4_m = (sm * (dm * dm - 1 - 3 * sm * (dm - sm)) * phi_m) / 24
                return float(bs_m + (skew_m * q3_m + ekurt_m * q4_m) / wm)
    phi = math.exp(-0.5 * d * d) * _INV_SQRT2PI
    bs_part = _k_norm_cdf_scalar(d) - k * _k_norm_cdf_scalar(d - s)
    q3 = (1.0 / 6.0) * s * (2.0 * s - d) * phi
    q4 = (1.0 / 24.0) * s * (d * d - 1.0 - 3.0 * s * (d - s)) * phi
    return bs_part + (skew * q3 + ekurt * q4) / w


def _k_mixture_moments(
    comps: list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
) -> tuple[float, float, float, float]:
    """Return (var, m3, k4, mgf_at_1) with independent shift-c MGF verification."""
    c, _ = _k_mix_martingale_shift(comps)
    use_mp, dps = _comps_need_mp(comps)
    if not use_mp and math.isfinite(float(c)) and abs(float(c)) > 1e2:
        use_mp = True
        dps = max(_MP_DPS, int(math.ceil(math.log10(abs(float(c))))) + 80)
    if use_mp:
        with mp.workdps(dps):
            active_mp = [(mp.mpf(w), mp.mpf(mu), mp.mpf(vv)) for w, mu, vv in comps if w > 0]
            cm = mp.mpf(c)
            m1_mp = sum(w * mu for w, mu, _ in active_mp)
            v_bar_mp = sum(w * vv for w, _, vv in active_mp)
            s_shift_mp = sum(w * ((mu - m1_mp) ** 2) for w, mu, _ in active_mp)
            var_mp = v_bar_mp + s_shift_mp
            m3_mp = sum(
                w * ((mu - m1_mp) ** 3 + 3 * (mu - m1_mp) * vv)
                for w, mu, vv in active_mp
            )
            k4_mp = (
                (sum(w * ((mu - m1_mp) ** 4) for w, mu, _ in active_mp) - 3 * s_shift_mp * s_shift_mp)
                + 6 * sum(w * ((mu - m1_mp) ** 2) * (vv - v_bar_mp) for w, mu, vv in active_mp)
                + 3 * sum(w * ((vv - v_bar_mp) ** 2) for w, _, vv in active_mp)
            )
            mgf1_mp = sum(
                w * mp.exp((mu + vv / 2) + cm)
                if abs((mu + vv / 2) + cm) < 500
                else mp.exp(mp.log(w) + ((mu + vv / 2) + cm))
                for w, mu, vv in active_mp
            )
            return float(var_mp), float(m3_mp), float(k4_mp), float(mgf1_mp)
    active = [(float(w), float(mu), float(vv)) for w, mu, vv in comps if w > 0.0]
    cf = float(c)
    m1 = sum(w * mu for w, mu, _ in active)
    v_bar = sum(w * vv for w, _, vv in active)
    s_shift = sum(w * ((mu - m1) ** 2) for w, mu, _ in active)
    var = v_bar + s_shift
    m3 = sum(
        w * ((mu - m1) ** 3 + 3.0 * (mu - m1) * vv)
        for w, mu, vv in active
    )
    k4 = (
        (sum(w * ((mu - m1) ** 4) for w, mu, _ in active) - 3.0 * s_shift * s_shift)
        + 6.0 * sum(w * ((mu - m1) ** 2) * (vv - v_bar) for w, mu, vv in active)
        + 3.0 * sum(w * ((vv - v_bar) ** 2) for w, _, vv in active)
    )
    mgf1 = sum(
        w * math.exp((mu + 0.5 * vv) + cf)
        if abs((mu + 0.5 * vv) + cf) < 500.0
        else math.exp(math.log(w) + ((mu + 0.5 * vv) + cf))
        for w, mu, vv in active
    )
    return var, m3, k4, mgf1


def _k_count_arb_violations(ks: list[float], prices: list[float]) -> int:
    """Count static no-arbitrage bound, monotonicity, convexity, and nonfinite breaks."""
    if len(ks) != len(prices):
        raise ValueError(f'strike/price length mismatch: {len(ks)} vs {len(prices)}')
    for idx, k in enumerate(ks):
        if not math.isfinite(k):
            raise ValueError(f'nonfinite strike at index {idx}: {k!r}')
        if idx > 0 and k <= ks[idx - 1]:
            raise ValueError(f'strikes must be strictly increasing at index {idx}: {ks[idx - 1]!r} >= {k!r}')
    vnf = sum(1 for p in prices if not math.isfinite(p))
    if vnf > 0:
        return vnf
    vb = sum(
        1 for k, p in zip(ks, prices)
        if p < max(1.0 - k, 0.0) - 1e-9 or p > 1.0 + 1e-9
    )
    slopes = [
        (prices[i + 1] - prices[i]) / (ks[i + 1] - ks[i])
        for i in range(len(ks) - 1)
    ]
    vm = sum(1 for sl in slopes if sl > 1e-8 or sl < -1.0 - 1e-7)
    vc = sum(
        1 for i in range(len(slopes) - 1)
        if slopes[i + 1] - slopes[i] < -1e-7
    )
    return vb + vm + vc


def run_68_case_mpmath_parity() -> dict[str, float | int]:
    """Execute the 68-case 60-digit mpmath high-precision parity audit live.

    Compares the production Python routine ``m2gm_reg_components`` against a
    60-digit ``mpmath`` implementation of the formulas inside
    ``with mp.workdps(60):`` under exact IEEE-754 binary64 lifts ``mp.mpf(x)``
    (avoiding decimal ``repr`` string rounding artifacts and remaining
    invariant to ambient ``mp.mp.dps``). Separates exact binary64-representable
    Hamburger-boundary triples (Group C1, 6 cases all strictly on the boundary
    under exact rational lifting) from non-dyadic near-boundary / projection
    triples (Group C2, 6 cases: 3 outside-cone projected, 3 1-ULP inside), and
    explicitly counts inputs where ``m2gm_reg_components`` dispatches
    internally to the production ``mpmath`` or two-atom boundary path.
    """
    _ctx()
    parity_cases: list[tuple[str, str, float, float, float]] = []
    # A. Positive-skew m3 -> 0+ Kou corner: 7 skews x 3 ekurts x 2 vols = 42 cases
    for v in (0.04, 0.25):
        for ek in (3.0, 10.0, 50.0):
            for s in (1e-8, 1e-6, 1e-4, 1e-2, 0.0426, 0.1, 1.0):
                parity_cases.append(
                    ('interior', f'PosSkew_v={v}_ek={ek}_s={s}', v, s * (v ** 1.5), ek * v * v)
                )
    # B. Negative-skew heavy-tail & m3 -> 0- samples (9 cases)
    for name, v, s, ek in [
        ('NegHeavy_v0.5_s-3_ek50', 0.5, -3.0, 50.0),
        ('NegHeavy_v0.25_s-3_ek50', 0.25, -3.0, 50.0),
        ('NegHeavy_v1.0_s-4_ek50', 1.0, -4.0, 50.0),
        ('NegHeavy_v0.04_s-3_ek20', 0.04, -3.0, 20.0),
        ('NegTiny_v0.04_s-1e-6_ek10', 0.04, -1e-6, 10.0),
        ('NegTiny_v0.04_s-1e-4_ek10', 0.04, -1e-4, 10.0),
        ('NegTiny_v0.04_s-1e-2_ek10', 0.04, -1e-2, 10.0),
        ('SymZero_v0.04_s0_ek10', 0.04, 0.0, 10.0),
        ('SymZero_v0.25_s0_ek50', 0.25, 0.0, 50.0),
    ]:
        parity_cases.append(('interior', name, v, s * (v ** 1.5), ek * v * v))
    # C1. Exact binary64-representable Hamburger boundary m4 = m3^2/v + v^2 (6 cases)
    for v in (0.25, 1.0):
        for s in (-3.0, 0.0, 3.0):
            parity_cases.append(
                ('exact_boundary', f'ExactHambBdy_v={v}_s={s}', v, s * (v ** 1.5), (s * s - 2.0) * v * v)
            )
    # C2. Non-dyadic near-boundary / projection triples (6 cases: 3 outside, 3 inside)
    for v in (1e-4, 0.04):
        for s in (-3.0, 0.0, 3.0):
            parity_cases.append(
                ('near_boundary', f'NearHambBdy_v={v}_s={s}', v, s * (v ** 1.5), (s * s - 2.0) * v * v)
            )
    # D. Symmetric platykurtic, symmetric leptokurtic ray & Gaussian (5 cases)
    for name, v, s, ek in [
        ('PlatyBdy_v0.25', 0.25, 0.0, -1.999999),
        ('PlatyBdy_v1e-4', 1e-4, 0.0, -1.999999),
        ('SymLepto_v0.25_ek1', 0.25, 0.0, 1.0),
        ('SymLepto_v0.25_ek3', 0.25, 0.0, 3.0),
        ('Gaussian_v0.25', 0.25, 0.0, 0.0),
    ]:
        parity_cases.append(('sym_other', name, v, s * (v ** 1.5), ek * v * v))

    k_test = (0.5, 0.8, 1.0, 1.25, 2.0)
    max_rel_v = 0.0
    max_rel_m3 = 0.0
    max_rel_k4 = 0.0
    max_mgf = 0.0
    max_call_diff = 0.0
    arb_total = 0
    neg_bound_violations = 0
    pos_bound_violations = 0
    n_exact_bdy = 0
    n_exact_bdy_verified = 0
    n_near_bdy = 0
    n_near_bdy_outside = 0
    n_near_bdy_inside = 0
    n_mp_internal_dispatch = 0
    n_bdy_two_atom_dispatch = 0
    n_float64_component_constructions = 0

    with mp.workdps(_MP_DPS):
        for grp, _, v, m3, k4 in parity_cases:
            vf, m3f, k4f = Fraction(v), Fraction(m3), Fraction(k4)
            cone_diff = k4f * vf - (m3f * m3f - 2 * vf * vf * vf)
            if grp == 'exact_boundary':
                n_exact_bdy += 1
                if cone_diff == 0:
                    n_exact_bdy_verified += 1
            elif grp == 'near_boundary':
                n_near_bdy += 1
                if cone_diff < 0:
                    n_near_bdy_outside += 1
                elif cone_diff > 0:
                    n_near_bdy_inside += 1

            py_comps, py_diag = m2gm_reg_components(v, m3, k4)
            if _on_hamburger_boundary_exact(v, m3, k4):
                n_bdy_two_atom_dispatch += 1
            elif any(isinstance(val, mp.mpf) for comp in py_comps for val in comp):
                n_mp_internal_dispatch += 1
            else:
                n_float64_component_constructions += 1
            mp_comps, _ = mp_m2gm_reg_components(v, m3, k4)
            v_mp, m3_mp, k4_mp, mgf_mp, calls_mp = mp_eval_mixture(mp_comps, k_test)
            calls_py = [mix_call_scalar(k, py_comps) for k in k_test]
            arb_total += count_arb_violations(list(k_test), calls_py)
            # Exact binary64 lift inside 60-digit context (invariant to ambient mp.dps)
            v_m = mp.mpf(v)
            m3_m = mp.mpf(m3)
            k4_m = mp.mpf(k4)
            py_as_mp = [(mp.mpf(w), mp.mpf(mu), mp.mpf(vv)) for w, mu, vv in py_comps]
            v_py_mp, m3_py_mp, k4_py_mp, mgf_py_mp, _ = mp_eval_mixture(py_as_mp, ())
            max_rel_v = max(max_rel_v, float(abs(v_py_mp - v_m) / v_m))
            max_rel_m3 = max(
                max_rel_m3,
                float(abs(m3_py_mp - m3_m) / max(v_m ** mp.mpf('1.5'), abs(m3_m))),
            )
            max_rel_k4 = max(
                max_rel_k4,
                float(abs(k4_py_mp - k4_m) / max(v_m ** 2, abs(k4_m))),
            )
            max_mgf = max(max_mgf, float(abs(mgf_py_mp - 1)), float(abs(mgf_mp - 1)))
            max_call_diff = max(
                max_call_diff,
                max(float(abs(mp.mpf(cp) - cm)) for cp, cm in zip(calls_py, calls_mp)),
            )
            if m3 < 0.0:
                if mp.mpf(py_diag['mu2']) + mp.mpf('0.5') * mp.mpf(py_diag['v2']) > mp.mpf('0.5') * v_m + mp.mpf('1e-12'):
                    neg_bound_violations += 1
            if m3 > 0.0 and k4 > 0.0:
                ub = m3_m * (3 / v_m + 1 / mp.sqrt(k4_m))
                if not (0 < mp.mpf(py_diag['mu2']) <= ub + mp.mpf('1e-12')):
                    pos_bound_violations += 1

    return {
        'n_parity_cases': len(parity_cases),
        'n_exact_boundary': n_exact_bdy,
        'n_exact_boundary_verified': n_exact_bdy_verified,
        'n_near_boundary': n_near_bdy,
        'n_near_boundary_outside': n_near_bdy_outside,
        'n_near_boundary_inside': n_near_bdy_inside,
        'n_mp_internal_dispatch': n_mp_internal_dispatch,
        'n_boundary_two_atom_dispatch': n_bdy_two_atom_dispatch,
        'n_float64_component_constructions': n_float64_component_constructions,
        'max_rel_v': max_rel_v,
        'max_rel_m3': max_rel_m3,
        'max_rel_k4': max_rel_k4,
        'max_mgf': max_mgf,
        'max_call_diff': max_call_diff,
        'arb_total': arb_total,
        'neg_bound_violations': neg_bound_violations,
        'pos_bound_violations': pos_bound_violations,
    }


def _mp_m2gm_reg_components_std(
    v_in: float,
    skew_in: float,
    ekurt_in: float,
    *,
    use_bisection: bool = False,
) -> tuple[list[tuple[mp.mpf, mp.mpf, mp.mpf]], dict[str, mp.mpf]]:
    """High-precision standardized-shape M2GM-Reg component builder.

    Solves the scale-invariant cubics in ``(skew, ekurt)`` directly inside
    ``mpmath`` without forming dimensional ``skew * v^{3/2}`` or ``ekurt * v^2``
    in binary64, eliminating binary64 underflow down to subnormal ``v = 2^-1074``
    and budgeting precision across variance, relative Pearson-boundary margin,
    skewness, and excess kurtosis (including tiny ``ekurt = 1e-318``).
    """
    if not (
        math.isfinite(v_in)
        and math.isfinite(skew_in)
        and math.isfinite(ekurt_in)
        and v_in >= 0.0
    ):
        raise ValueError(f'invalid standardized moment inputs: {(v_in, skew_in, ekurt_in)!r}')
    if v_in == 0.0:
        zero = mp.mpf(0)
        half = mp.mpf('0.5')
        return [(half, zero, zero), (half, zero, zero)], {
            'mu2': zero, 'v2': zero, 'lam': zero, 'u': zero, 'u_star': zero,
        }
    s_q = Fraction(skew_in)
    ek_q = Fraction(ekurt_in)
    gap_q = ek_q - (s_q * s_q - 2)
    v_digits = int(math.ceil(abs(math.log10(v_in))))
    s_digits = int(math.ceil(abs(math.log10(abs(skew_in))))) if skew_in != 0.0 else 0
    ek_digits = int(math.ceil(abs(math.log10(abs(ekurt_in))))) if ekurt_in != 0.0 else 0
    rel_gap_digits = 0
    if gap_q > 0:
        scale_q = 1 + s_q * s_q + abs(ek_q)
        scale_bits = scale_q.numerator.bit_length() - scale_q.denominator.bit_length()
        gap_bits = gap_q.numerator.bit_length() - gap_q.denominator.bit_length()
        rel_gap_bits = max(0, scale_bits - gap_bits)
        rel_gap_digits = int(math.ceil(rel_gap_bits / 3.321928))
    extra = max(
        v_digits,
        rel_gap_digits,
        2 * s_digits + ek_digits,
        2 * ek_digits,
        s_digits + ek_digits + (v_digits + 1) // 2,
    )
    dps = max(_MP_DPS, extra + 120, 120)
    with mp.workdps(dps):
        vm = mp.mpf(v_in)
        sm = mp.mpf(skew_in)
        ekm = mp.mpf(ekurt_in)
        zero = mp.mpf(0)
        if gap_q <= 0:
            sqrt_v = mp.sqrt(vm)
            if sm == 0:
                half = mp.mpf('0.5')
                comps = [(half, -sqrt_v, zero), (half, sqrt_v, zero)]
                return comps, {'mu2': sqrt_v, 'v2': zero, 'lam': mp.mpf(1), 'u': vm, 'u_star': vm}
            x = -sqrt_v if sm < 0 else sqrt_v
            r = abs(sm)
            s2 = (mp.sqrt(r * r + 4) + r) / 2
            s1 = 1 / s2
            w2 = s1 / (s1 + s2)
            w1 = 1 - w2
            comps = [(w1, -s1 * x, zero), (w2, s2 * x, zero)]
            _validate_components(comps)
            return comps, {'mu2': s2 * x, 'v2': zero, 'lam': mp.mpf(1), 'u': vm, 'u_star': vm}

        if sm == 0:
            if ekm == 0:
                half = mp.mpf('0.5')
                comps = [(half, zero, vm), (half, zero, vm)]
                return comps, {'mu2': zero, 'v2': vm, 'lam': zero, 'u': zero}
            if ekm > 0:
                r = mp.sqrt(3 * ekm)
                s2 = (mp.sqrt(r * r + 4) + r) / 2
                s1 = 1 / s2
                w2 = s1 / (s1 + s2)
                w1 = 1 - w2
                y_sc = mp.sqrt(ekm / 3)
                v1 = vm * max(1 - s1 * y_sc, zero)
                v2 = vm * max(1 + s2 * y_sc, zero)
                comps = [(w1, zero, v1), (w2, zero, v2)]
                return comps, {'mu2': zero, 'v2': v2, 'lam': zero, 'u': zero}
            theta = min(mp.mpf(1), mp.sqrt(-ekm / 2))
            s_rt = mp.sqrt(vm * theta)
            v0 = vm * max(1 - theta, zero)
            half = mp.mpf('0.5')
            comps = [(half, -s_rt, v0), (half, s_rt, v0)]
            return comps, {'mu2': s_rt, 'v2': v0, 'lam': mp.mpf(1), 'u': vm * theta}

        solver = _mp_bisect_depressed_cubic_pos if use_bisection else _mp_solve_depressed_cubic_pos
        sm_sq = sm * sm
        theta_star = min(solver(mp.mpf(2), ekm, sm_sq), mp.mpf(1))
        denom_lam = 3 - 2 * theta_star
        lam_min = min(mp.mpf(1), theta_star / denom_lam)
        comp_min = max(zero, (3 * (1 - theta_star)) / denom_lam)
        if sm < 0:
            comp_guard = min(mp.mpf(1), (2 * theta_star) / (abs(sm) * mp.sqrt(vm)))
            one_minus_lam = min(comp_min, comp_guard)
            lam = 1 - one_minus_lam
        else:
            lam = lam_min
            one_minus_lam = comp_min
        lam = min(max(lam, zero), mp.mpf(1))
        one_minus_lam = min(max(one_minus_lam, zero), mp.mpf(1))
        if lam <= mp.mpf('0.5'):
            rhs = (1 + 4 * lam - 2 * lam * lam) * sm_sq
        else:
            rhs = (3 - 2 * one_minus_lam * one_minus_lam) * sm_sq
        theta = min(solver(mp.mpf(6), 3 * ekm, rhs), mp.mpf(1))
        sqrt_theta = mp.sqrt(theta)
        sqrt_u = mp.sqrt(vm * theta)
        x = -sqrt_u if sm < 0 else sqrt_u
        a_sc = abs(sm) / sqrt_theta
        y_sc = one_minus_lam * a_sc / 3
        r = (lam * a_sc) / theta
        s2 = (mp.sqrt(r * r + 4) + r) / 2
        s1 = 1 / s2
        w2 = s1 / (s1 + s2)
        w1 = 1 - w2
        mu1 = -s1 * x
        mu2 = s2 * x
        v1 = vm * max(1 - theta - s1 * y_sc, zero)
        v2 = vm * max(1 - theta + s2 * y_sc, zero)
        if (v1 <= 0 or v2 <= 0) and not use_bisection:
            return _mp_m2gm_reg_components_std(v_in, skew_in, ekurt_in, use_bisection=True)
        comps = [(w1, mu1, v1), (w2, mu2, v2)]
        return comps, {'mu2': mu2, 'v2': v2, 'lam': lam, 'u': vm * theta, 'u_star': vm * theta_star}


def _k_m2gm_reg_components_std(
    v: float, skew: float, ekurt: float
) -> tuple[
    list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
    dict[str, float | mp.mpf],
]:
    """Standardized-shape M2GM-Reg component builder safe across all scales."""
    if not (
        math.isfinite(v)
        and math.isfinite(skew)
        and math.isfinite(ekurt)
        and v >= 0.0
    ):
        raise ValueError(f'invalid standardized moment inputs: {(v, skew, ekurt)!r}')
    if v == 0.0:
        return _mp_m2gm_reg_components_std(0.0, skew, ekurt)
    s_q = Fraction(skew)
    ek_q = Fraction(ekurt)
    gap_q = ek_q - (s_q * s_q - 2)
    scale_q = 1 + s_q * s_q + abs(ek_q)
    if (
        gap_q <= Fraction(1, 16) * scale_q
        or v < 1e-20
        or v > 1e10
        or abs(skew) > 1e4
        or abs(ekurt) > 1e6
        or (skew != 0.0 and abs(skew) < 1e-4)
        or (ekurt != 0.0 and abs(ekurt) < 1e-4)
    ):
        return _mp_m2gm_reg_components_std(v, skew, ekurt)
    m3_f = skew * (v ** 1.5)
    k4_f = ekurt * (v * v)
    if (
        not (math.isfinite(m3_f) and math.isfinite(k4_f))
        or (skew != 0.0 and abs(m3_f) < 1e-250)
        or (ekurt != 0.0 and abs(k4_f) < 1e-250)
    ):
        return _mp_m2gm_reg_components_std(v, skew, ekurt)
    return _k_m2gm_reg_components(v, m3_f, k4_f)


# ---------------------------------------------------------------------------
# Adaptive-precision evaluation.  The direct pricing and shift functions
# evaluate their exact validated inputs in mpmath at an increasing working
# precision of P bits together with a heuristic condition-scaled error
# indicator E(P), raising P until E(P) <= 2^-T max(|val| - E(P), normal_min)
# (T = 60 for binary64 results, T = max(60, ...) for mpf results).  This
# adaptive stopping rule targets the DOMAIN tolerances tol_price / tol_moment
# empirically (as verified by the parity, boundary, and extreme-regime test
# suites) and does NOT claim a formal interval-arithmetic proof over mpmath's
# elementary-function internals (in particular, far-left normal CDF calls in
# extreme tails can exhibit large relative ULP error in mpmath even though
# their bounded-weight contribution to the call price stays negligible).
#
# Mixture calls (bs_call_scalar is the one-component case) use
#   a_i = mu_i + vv_i/2, da_i = a_i - max a (exact), L = log sum w_i e^{da_i},
#   ln F_i = da_i - L,  C = sum w_i [F_i Phi(d1_i) - k Phi(d2_i)],
#   d1_i, d2_i = (ln F_i - ln k)/s_i +- s_i/2,  s_i = sqrt(vv_i)
# (atoms vv_i = 0 contribute w_i (F_i - k)_+).  Phi arguments beyond +-2^16
# are clipped to 1 or 0 (tail magnitude < 2^-(2^30), negligible even at the
# maximum ambient mp_prec = 20000 bits).
# ---------------------------------------------------------------------------
_CERT_BITS = 60
_CERT_START = 128
# The working precision may exceed the target by at most _CERT_SLACK bits
# (the worst case inside DOMAIN, a value below normal_min with A near
# 1.5e13, needs about 1100 bits beyond the target).
_CERT_SLACK = 16384
_CLIP = 2 ** 16


def _qmp(q: Fraction) -> mp.mpf:
    """Correctly rounded mpf of an exact rational at the current precision."""
    return mp.mp.make_mpf(
        from_rational(q.numerator, q.denominator, mp.mp.prec, 'n'))


def _ncdf_clip(x: mp.mpf) -> mp.mpf:
    """Phi(x), with arguments beyond +-2^16 clipped to 1 or 0."""
    if x > _CLIP:
        return mp.mpf(1)
    if x < -_CLIP:
        return mp.mpf(0)
    return mp.ncdf(x)


def _certified(evaluate, bits: int = _CERT_BITS,
               min_prec: int = _CERT_START) -> list[mp.mpf]:
    """Values of evaluate() accepted at the first working precision whose
    heuristic error indicator meets the ``bits``-bit target (floor normal_min).

    evaluate() runs inside mp.workprec(P) and returns [(val, err), ...] with
    err a condition-scaled error indicator at precision P.
    """
    prec = max(_CERT_START, min_prec, bits + 68)
    while True:
        with mp.workprec(prec):
            pairs = evaluate()
            need = prec
            for val, err in pairs:
                floor = max(abs(val) - err, _qmp(_NORMAL_MIN_Q))
                lack = err / mp.ldexp(floor, -bits)
                if lack > 1:
                    need = max(need, prec + 8
                               + int(mp.ceil(mp.log(lack, 2))))
            if need == prec:
                return [val for val, _ in pairs]
        prec = max(prec + 64, need)
        if prec > bits + _CERT_SLACK:
            raise RuntimeError('adaptive evaluation exceeded '
                               f'{bits + _CERT_SLACK} bits')


def _shift_parts(comps_q: list[tuple[Fraction, Fraction, Fraction]],
                 ) -> tuple[Fraction, list[Fraction], float]:
    """Exact max a, da_i = a_i - max a, and A = max |a_i| (rounded up)."""
    a = [mu + vv / 2 for _, mu, vv in comps_q]
    a_max = max(a)
    return a_max, [x - a_max for x in a], float(max(abs(x) for x in a)) + 1


def _mp_log_forwards(comps_q: list[tuple[Fraction, Fraction, Fraction]],
                     da: list[Fraction],
                     ) -> tuple[list[mp.mpf], list[mp.mpf], mp.mpf]:
    """mpf weights, ln F_i = da_i - L and L at the current precision."""
    ws = [_qmp(w) for w, _, _ in comps_q]
    das = [_qmp(x) for x in da]
    lse = mp.log(mp.fsum(w * mp.exp(x) for w, x in zip(ws, das)))
    return ws, [x - lse for x in das], lse


def _cert_mix_call(kq: Fraction,
                   comps_q: list[tuple[Fraction, Fraction, Fraction]],
                   bits: int = _CERT_BITS) -> mp.mpf:
    """Adaptive-precision E[(e^X - k)_+] of the martingale mixture of comps_q."""
    _, da, big_a = _shift_parts(comps_q)
    s_max = math.sqrt(float(max(vv for _, _, vv in comps_q))) + 1
    kf = float(kq)
    lk_abs = abs(math.log(kf)) + 1
    min_prec = _CERT_START
    for _, _, vv in comps_q:
        if 0 < vv < 1:
            neg_exp = vv.denominator.bit_length() - vv.numerator.bit_length() + 1
            min_prec = max(min_prec, (neg_exp // 2) + 96)

    def evaluate() -> list[tuple[mp.mpf, mp.mpf]]:
        u = mp.ldexp(1, -mp.mp.prec)
        ws, lnf, _ = _mp_log_forwards(comps_q, da)
        km = _qmp(kq)
        lk = mp.log(km)
        delta = 2 ** 6 * u * (2 * big_a + 730)
        total = mp.mpf(0)
        extra_err = mp.mpf(0)
        for w, lf, (_, _, vv) in zip(ws, lnf, comps_q):
            fwd = mp.exp(lf)
            if vv == 0:
                total += w * max(fwd - km, 0)
                continue
            s = mp.sqrt(_qmp(vv))
            if delta > s / 16:
                extra_err += w * (fwd + km)
            x = (lf - lk) / s
            total += w * (fwd * _ncdf_clip(x + s / 2)
                          - km * _ncdf_clip(x - s / 2))
        err = 2 * (2 * delta + 2 ** 5 * u * (1 + kf) * (2 + s_max)
                   + 2 ** 5 * u * kf * lk_abs) + extra_err
        return [(total, err)]

    return max(_certified(evaluate, bits, min_prec=min_prec)[0], mp.mpf(0))


def _cert_shift(comps_q: list[tuple[Fraction, Fraction, Fraction]],
                bits: int) -> tuple[mp.mpf, list[tuple[mp.mpf, mp.mpf]]]:
    """Adaptive-precision c = -(max a + L) and (w_i F_i, ln F_i) per component."""
    a_max, da, big_a = _shift_parts(comps_q)

    def evaluate() -> list[tuple[mp.mpf, mp.mpf]]:
        u = mp.ldexp(1, -mp.mp.prec)
        ws, lnf, lse = _mp_log_forwards(comps_q, da)
        delta = 2 * 2 ** 6 * u * (2 * big_a + 730)
        c = -(_qmp(a_max) + lse)
        out = [(c, delta + 4 * u * abs(c) + u * big_a)]
        for w, lf in zip(ws, lnf):
            wf = w * mp.exp(lf)
            out += [(wf, wf * (4 * delta + 2 ** 6 * u)), (lf, delta)]
        return out

    vals = _certified(evaluate, bits)
    return vals[0], [(vals[1 + 2 * i], vals[2 + 2 * i])
                     for i in range(len(comps_q))]


def _cert_mgf(comps_q: list[tuple[Fraction, Fraction, Fraction]],
              bits: int) -> mp.mpf:
    """Adaptive-precision sum w_i e^{a_i + c} (MGF(1) after the martingale shift)."""
    a_max, da, big_a = _shift_parts(comps_q)

    def evaluate() -> list[tuple[mp.mpf, mp.mpf]]:
        u = mp.ldexp(1, -mp.mp.prec)
        ws, lnf, lse = _mp_log_forwards(comps_q, da)
        c = -(_qmp(a_max) + lse)
        total = mp.fsum(w * mp.exp((_qmp(a_max + x) + c))
                        for w, x in zip(ws, da))
        delta = 2 * 2 ** 6 * u * (4 * big_a + 730)
        return [(total, total * (4 * delta + 2 ** 6 * u))]

    return _certified(evaluate, bits)[0]


def _q_moments(comps_q: list[tuple[Fraction, Fraction, Fraction]],
               ) -> tuple[Fraction, Fraction, Fraction]:
    """Exact (var, m3, k4) of the mixture of comps_q (shift-invariant)."""
    m1 = sum(w * mu for w, mu, _ in comps_q)
    ds = [(w, mu - m1, vv) for w, mu, vv in comps_q]
    v_bar = sum(w * vv for w, _, vv in ds)
    s_shift = sum(w * d * d for w, d, _ in ds)
    m3 = sum(w * (d ** 3 + 3 * d * vv) for w, d, vv in ds)
    k4 = ((sum(w * d ** 4 for w, d, _ in ds) - 3 * s_shift * s_shift)
          + 6 * sum(w * d * d * (vv - v_bar) for w, d, vv in ds)
          + 3 * sum(w * (vv - v_bar) ** 2 for w, _, vv in ds))
    return v_bar + s_shift, m3, k4


def _cert_jmn(kq: Fraction, vq: Fraction, m3q: Fraction, k4q: Fraction,
              wq: Fraction) -> mp.mpf:
    """Adaptive-precision JMN Gram-Charlier call (w = 1 + m3/6 + k4/24 exact).

    price = Phi(d) - k Phi(d2) + (skew q3 + ekurt q4) / w with
    d = (-ln k + v/2 - ln w)/s, d2 = d - s, q3 = s (2s - d) phi(d)/6,
    q4 = s (d^2 - 1 - 3 s (d - s)) phi(d)/24.  Uses a condition-scaled
    heuristic error indicator to raise mpmath working precision adaptively.
    """
    kf = float(kq)
    n_abs = abs(math.log(kf)) + float(vq) / 2 + abs(math.log(float(wq))) + 1

    def evaluate() -> list[tuple[mp.mpf, mp.mpf]]:
        u = mp.ldexp(1, -mp.mp.prec)
        km, vm, wm = _qmp(kq), _qmp(vq), _qmp(wq)
        s = mp.sqrt(vm)
        skew = _qmp(m3q) / (vm * s)
        ekurt = _qmp(k4q) / (vm * vm)
        d = (-mp.log(km) + vm / 2 - mp.log(wm)) / s
        phi = mp.npdf(d)
        q3 = s * (2 * s - d) * phi / 6
        q4 = s * (d * d - 1 - 3 * s * (d - s)) * phi / 24
        val = (_ncdf_clip(d) - km * _ncdf_clip(d - s)
               + (skew * q3 + ekurt * q4) / wm)
        big_d = 1 + abs(d) + s
        kk = 2 ** 6 * ((1 + kf) + 2 * phi * (1 + 1 / wm)
                       * (1 + (abs(skew) + abs(ekurt)) * (1 + s) * big_d ** 4)
                       * (1 + n_abs / s + big_d))
        return [(val, 2 * u * kk)]

    return _certified(evaluate)[0]


# ---------------------------------------------------------------------------
# Exact-input operator constructors (used whenever any validated DOMAIN input
# is not an exact binary64 float, preserving exact rational branch selection
# and full accuracy across discontinuous and near-boundary regimes).
# ---------------------------------------------------------------------------
def _mp_m2gm_reg_components_q(
    vq: Fraction,
    m3q: Fraction,
    k4q: Fraction,
    *,
    use_bisection: bool = False,
) -> tuple[list[tuple[mp.mpf, mp.mpf, mp.mpf]], dict[str, mp.mpf]]:
    """Exact-input M2GM-Reg constructor operating on validated Fraction moments."""
    if _on_hamburger_boundary_q(vq, m3q, k4q):
        return _mp_boundary_two_atom_components_q(vq, m3q, k4q)
    rel_bits = _exact_interior_rel_margin_bits_q(vq, m3q, k4q)
    if rel_bits is not None and rel_bits >= _BOUNDARY_SNAP_BITS:
        return _mp_boundary_two_atom_components_q(vq, m3q, k4q)
    dps = _needed_dps_q(vq, m3q, k4q)
    with mp.workdps(dps):
        v = _qmp(vq)
        m3 = _qmp(m3q)
        k4 = _qmp(k4q)
        k4_eff = max(k4, (m3 * m3) / v - 2 * v * v)
        zero = mp.mpf(0)
        if m3q == 0:
            if k4q == 0:
                half = mp.mpf('0.5')
                comps = [(half, zero, v), (half, zero, v)]
                return comps, {'mu2': zero, 'v2': v, 'lam': zero, 'u': zero}
            if k4q > 0:
                r = mp.sqrt(3 * k4_eff) / v
                s2 = (mp.sqrt(r * r + 4) + r) / 2
                s1 = 1 / s2
                w2 = s1 / (s1 + s2)
                w1 = 1 - w2
                y = mp.sqrt(k4_eff / 3)
                v1 = _snap_vv_mp(max(v - s1 * y, zero))
                v2 = _snap_vv_mp(max(v + s2 * y, zero))
                comps = [(w1, zero, v1), (w2, zero, v2)]
                return comps, {'mu2': zero, 'v2': v2, 'lam': zero, 'u': zero}
            u = min(v, mp.sqrt(-k4_eff / 2))
            s = mp.sqrt(u)
            diff_q = 2 * vq * vq + k4q
            v0 = _snap_vv_mp(
                zero if diff_q <= 0 else _qmp(diff_q) / (2 * (v + u))
            )
            half = mp.mpf('0.5')
            comps = [(half, -s, v0), (half, s, v0)]
            return comps, {'mu2': s, 'v2': v0, 'lam': mp.mpf(1), 'u': u}

        solver = (
            _mp_bisect_depressed_cubic_pos
            if use_bisection
            else _mp_solve_depressed_cubic_pos
        )
        m3_sq = m3 * m3
        u_star = min(solver(mp.mpf(2), k4_eff, m3_sq), v)
        denom_lam = 3 * v - 2 * u_star
        lam_min = min(mp.mpf(1), u_star / denom_lam)
        comp_min = max(zero, (3 * (v - u_star)) / denom_lam)
        if m3q < 0:
            comp_guard = min(mp.mpf(1), (2 * u_star) / abs(m3))
            one_minus_lam = min(comp_min, comp_guard)
            lam = 1 - one_minus_lam
        else:
            lam = lam_min
            one_minus_lam = comp_min
        lam = min(max(lam, zero), mp.mpf(1))
        one_minus_lam = min(max(one_minus_lam, zero), mp.mpf(1))
        if lam <= mp.mpf('0.5'):
            rhs = (1 + 4 * lam - 2 * lam * lam) * m3_sq
        else:
            rhs = (3 - 2 * one_minus_lam * one_minus_lam) * m3_sq
        u = min(solver(mp.mpf(6), 3 * k4_eff, rhs), v)
        sqrt_u = mp.sqrt(u)
        x = -sqrt_u if m3q < 0 else sqrt_u
        a_val = abs(m3) / sqrt_u
        b_val = lam * a_val
        y = one_minus_lam * a_val / 3
        r = b_val / u
        s2 = (mp.sqrt(r * r + 4) + r) / 2
        s1 = 1 / s2
        w2 = s1 / (s1 + s2)
        w1 = 1 - w2
        mu1 = _snap_subnormal_mp(-s1 * x)
        mu2 = _snap_subnormal_mp(s2 * x)
        v1 = _snap_vv_mp(max(v - u - s1 * y, zero))
        v2 = _snap_vv_mp(max(v - u + s2 * y, zero))
        if (v1 <= 0 or v2 <= 0) and not use_bisection:
            return _mp_m2gm_reg_components_q(
                vq, m3q, k4q, use_bisection=True
            )
        comps = [(w1, mu1, v1), (w2, mu2, v2)]
        _validate_components(comps)
        return comps, {'mu2': mu2, 'v2': v2, 'lam': lam, 'u': u, 'u_star': u_star}


def _mp_m2gm_eq_components_q(
    vq: Fraction, m3q: Fraction, k4q: Fraction
) -> list[tuple[mp.mpf, mp.mpf, mp.mpf]]:
    """Exact-input M2GM-Jump/Eq constructor operating on validated Fraction moments."""
    if _on_hamburger_boundary_q(vq, m3q, k4q):
        return _mp_boundary_two_atom_components_q(vq, m3q, k4q)[0]
    rel_bits = _exact_interior_rel_margin_bits_q(vq, m3q, k4q)
    if rel_bits is not None and rel_bits >= _BOUNDARY_SNAP_BITS:
        return _mp_boundary_two_atom_components_q(vq, m3q, k4q)[0]
    dps = _needed_dps_q(vq, m3q, k4q)
    with mp.workdps(dps):
        vm = _qmp(vq)
        m3m = _qmp(m3q)
        k4m = max(_qmp(k4q), (m3m * m3m) / vm - 2 * vm * vm)
        zero = mp.mpf(0)
        if m3q == 0:
            if k4q == 0:
                return [(mp.mpf(1), zero, vm)]
            if k4q < 0:
                u = min(vm, mp.sqrt(-k4m / 2))
                s = mp.sqrt(u)
                diff_q = 2 * vq * vq + k4q
                v0 = _snap_vv_mp(
                    zero if diff_q <= 0 else _qmp(diff_q) / (2 * (vm + u))
                )
                half = mp.mpf('0.5')
                return [(half, -s, v0), (half, s, v0)]
            denom_m = 3 * vm * vm + 2 * k4m
            pm = (3 * vm * vm) / denom_m
            qm = (2 * k4m) / denom_m
            delta_m = denom_m / (3 * mp.sqrt(2) * vm)
            v1 = _snap_vv_mp(max(vm - pm * delta_m, zero))
            v2 = _snap_vv_mp(vm + qm * delta_m)
            return [(qm, zero, v1), (pm, zero, v2)]
        u = min(_mp_solve_depressed_cubic_pos(mp.mpf(2), k4m, m3m * m3m), vm)
        if u >= vm:
            u = min(_mp_bisect_depressed_cubic_pos(mp.mpf(2), k4m, m3m * m3m), vm)
        v0 = _snap_vv_mp(max(vm - u, zero))
        a_u = 2 * u * mp.sqrt(u)
        t = abs(m3m)
        denom = mp.hypot(a_u, t)
        w1 = (denom + t) / (2 * denom)
        w2 = (a_u / denom) * (a_u / (2 * (denom + t)))
        d_mag = denom / u
        d = -d_mag if m3q < 0 else d_mag
        comps_mp = [
            (w1, _snap_subnormal_mp(-w2 * d), v0),
            (w2, _snap_subnormal_mp(w1 * d), v0),
        ]
        _validate_components(comps_mp)
        return comps_mp


def _mp_m2gm_svshift_components_q(
    vq: Fraction, m3q: Fraction, k4q: Fraction
) -> list[tuple[mp.mpf, mp.mpf, mp.mpf]]:
    """Exact-input M2GM-SVShift constructor with exact rational branch selection."""
    if _on_hamburger_boundary_q(vq, m3q, k4q):
        return _mp_boundary_two_atom_components_q(vq, m3q, k4q)[0]
    rel_bits = _exact_interior_rel_margin_bits_q(vq, m3q, k4q)
    if rel_bits is not None and rel_bits >= _BOUNDARY_SNAP_BITS:
        return _mp_boundary_two_atom_components_q(vq, m3q, k4q)[0]
    if m3q == 0:
        if _svshift_sym_feasible_q(vq, k4q):
            diff_q = 3 * vq * vq - k4q
            dps = _needed_dps_q(vq, m3q, k4q)
            with mp.workdps(dps):
                vm = _qmp(vq)
                k4m = _qmp(k4q)
                rt = mp.sqrt(k4m / 3)
                zero = mp.mpf(0)
                half = mp.mpf('0.5')
                v1 = _snap_vv_mp(
                    zero if diff_q <= 0 else _qmp(diff_q) / (3 * (vm + rt))
                )
                v2 = vm + rt
                comps_mp = [(half, zero, v1), (half, zero, v2)]
                _validate_components(comps_mp)
                return comps_mp
        return _mp_m2gm_eq_components_q(vq, m3q, k4q)
    feas, sv_bits, on_bdy = _svshift_feasible_q(vq, m3q, k4q)
    if feas:
        dps = _needed_dps_q(vq, m3q, k4q, extra_bits=sv_bits)
        with mp.workdps(dps):
            vm = _qmp(vq)
            m3m = _qmp(m3q)
            k4m = max(_qmp(k4q), (m3m * m3m) / vm - 2 * vm * vm)
            u = _mp_solve_depressed_cubic_pos(mp.mpf(6), 3 * k4m, m3m * m3m)
            s = mp.sqrt(u)
            h = m3m / (3 * s)
            half = mp.mpf('0.5')
            zero = mp.mpf(0)
            if on_bdy:
                v1 = zero if m3q > 0 else _snap_vv_mp(max(vm - u - h, zero))
                v2 = zero if m3q < 0 else _snap_vv_mp(max(vm - u + h, zero))
            else:
                v1 = _snap_vv_mp(max(vm - u - h, zero))
                v2 = _snap_vv_mp(max(vm - u + h, zero))
            comps_mp = [(half, -s, v1), (half, s, v2)]
            _validate_components(comps_mp)
            return comps_mp
    return _mp_m2gm_eq_components_q(vq, m3q, k4q)


def _mp_m2gm_reg_components_std_q(
    vq: Fraction,
    sq: Fraction,
    eq: Fraction,
    *,
    use_bisection: bool = False,
) -> tuple[list[tuple[mp.mpf, mp.mpf, mp.mpf]], dict[str, mp.mpf]]:
    """Exact-input standardized-shape M2GM-Reg constructor on validated Fractions."""
    gap_q = eq - (sq * sq - 2)
    scale_q = 1 + sq * sq + abs(eq)
    rel_gap_bits = 0
    if gap_q > 0:
        scale_bits = scale_q.numerator.bit_length() - scale_q.denominator.bit_length()
        gap_bits = gap_q.numerator.bit_length() - gap_q.denominator.bit_length()
        rel_gap_bits = max(0, scale_bits - gap_bits)
    vf, sf, ef = float(vq), float(sq), float(eq)
    v_digits = int(math.ceil(abs(math.log10(vf))))
    s_digits = int(math.ceil(abs(math.log10(abs(sf))))) if sq != 0 else 0
    ek_digits = int(math.ceil(abs(math.log10(abs(ef))))) if eq != 0 else 0
    rel_gap_digits = int(math.ceil(min(rel_gap_bits, _BOUNDARY_SNAP_BITS) / 3.321928))
    extra = max(
        v_digits,
        rel_gap_digits,
        2 * s_digits + ek_digits,
        2 * ek_digits,
        s_digits + ek_digits + (v_digits + 1) // 2,
    )
    dps = max(_MP_DPS, extra + rel_gap_digits + 120, 120)
    with mp.workdps(dps):
        vm = _qmp(vq)
        sm = _qmp(sq)
        ekm = _qmp(eq)
        zero = mp.mpf(0)
        if gap_q <= 0 or rel_gap_bits >= _BOUNDARY_SNAP_BITS:
            sqrt_v = mp.sqrt(vm)
            if sq == 0:
                half = mp.mpf('0.5')
                comps = [(half, -sqrt_v, zero), (half, sqrt_v, zero)]
                return comps, {'mu2': sqrt_v, 'v2': zero, 'lam': mp.mpf(1), 'u': vm, 'u_star': vm}
            x = -sqrt_v if sq < 0 else sqrt_v
            r = abs(sm)
            s2 = (mp.sqrt(r * r + 4) + r) / 2
            s1 = 1 / s2
            w2 = s1 / (s1 + s2)
            w1 = 1 - w2
            comps = [(w1, -s1 * x, zero), (w2, s2 * x, zero)]
            _validate_components(comps)
            return comps, {'mu2': s2 * x, 'v2': zero, 'lam': mp.mpf(1), 'u': vm, 'u_star': vm}
        if sq == 0:
            if eq == 0:
                half = mp.mpf('0.5')
                comps = [(half, zero, vm), (half, zero, vm)]
                return comps, {'mu2': zero, 'v2': vm, 'lam': zero, 'u': zero}
            if eq > 0:
                r = mp.sqrt(3 * ekm)
                s2 = (mp.sqrt(r * r + 4) + r) / 2
                s1 = 1 / s2
                w2 = s1 / (s1 + s2)
                w1 = 1 - w2
                y_sc = mp.sqrt(ekm / 3)
                v1 = _snap_vv_mp(vm * max(1 - s1 * y_sc, zero))
                v2 = _snap_vv_mp(vm * max(1 + s2 * y_sc, zero))
                comps = [(w1, zero, v1), (w2, zero, v2)]
                return comps, {'mu2': zero, 'v2': v2, 'lam': zero, 'u': zero}
            theta = min(mp.mpf(1), mp.sqrt(-ekm / 2))
            s_rt = mp.sqrt(vm * theta)
            v0 = _snap_vv_mp(
                vm * _qmp(2 + eq) / (2 * (1 + theta))
            )
            half = mp.mpf('0.5')
            comps = [(half, -s_rt, v0), (half, s_rt, v0)]
            return comps, {'mu2': s_rt, 'v2': v0, 'lam': mp.mpf(1), 'u': vm * theta}
        solver = (
            _mp_bisect_depressed_cubic_pos
            if use_bisection
            else _mp_solve_depressed_cubic_pos
        )
        sm_sq = sm * sm
        theta_star = min(solver(mp.mpf(2), ekm, sm_sq), mp.mpf(1))
        denom_lam = 3 - 2 * theta_star
        lam_min = min(mp.mpf(1), theta_star / denom_lam)
        comp_min = max(zero, (3 * (1 - theta_star)) / denom_lam)
        if sq < 0:
            comp_guard = min(mp.mpf(1), (2 * theta_star) / (abs(sm) * mp.sqrt(vm)))
            one_minus_lam = min(comp_min, comp_guard)
            lam = 1 - one_minus_lam
        else:
            lam = lam_min
            one_minus_lam = comp_min
        lam = min(max(lam, zero), mp.mpf(1))
        one_minus_lam = min(max(one_minus_lam, zero), mp.mpf(1))
        if lam <= mp.mpf('0.5'):
            rhs = (1 + 4 * lam - 2 * lam * lam) * sm_sq
        else:
            rhs = (3 - 2 * one_minus_lam * one_minus_lam) * sm_sq
        theta = min(solver(mp.mpf(6), 3 * ekm, rhs), mp.mpf(1))
        sqrt_theta = mp.sqrt(theta)
        sqrt_u = mp.sqrt(vm * theta)
        x = -sqrt_u if sq < 0 else sqrt_u
        a_sc = abs(sm) / sqrt_theta
        y_sc = one_minus_lam * a_sc / 3
        r = (lam * a_sc) / theta
        s2 = (mp.sqrt(r * r + 4) + r) / 2
        s1 = 1 / s2
        w2 = s1 / (s1 + s2)
        w1 = 1 - w2
        mu1 = _snap_subnormal_mp(-s1 * x)
        mu2 = _snap_subnormal_mp(s2 * x)
        v1 = _snap_vv_mp(vm * max(1 - theta - s1 * y_sc, zero))
        v2 = _snap_vv_mp(vm * max(1 - theta + s2 * y_sc, zero))
        if (v1 <= 0 or v2 <= 0) and not use_bisection:
            return _mp_m2gm_reg_components_std_q(
                vq, sq, eq, use_bisection=True
            )
        comps = [(w1, mu1, v1), (w2, mu2, v2)]
        _validate_components(comps)
        return comps, {'mu2': mu2, 'v2': v2, 'lam': lam, 'u': vm * theta, 'u_star': vm * theta_star}


# ---------------------------------------------------------------------------
# Public numeric API: each function validates its exact inputs against
# DOMAIN_Q (before any float cast) and dispatches to the exact binary64
# kernels only when all inputs are already exact binary64 floats.  Validation
# and this dispatch use the exact inputs.  Other inputs are evaluated in high
# precision.  The working precision is not adaptive everywhere:
# solve_depressed_cubic_pos uses fixed 120-digit arithmetic, also for the
# choice of its branch.  The edge-case suite calls the kernels directly to
# exercise regimes beyond DOMAIN.
# ---------------------------------------------------------------------------
def norm_cdf_scalar(x: object) -> float:
    """Standard normal CDF Phi(x) for x in DOMAIN['cdf_x'].

    Evaluated via mpmath.ncdf at 128-bit working precision.
    """
    _ctx()
    xq = _ranged(x, 'cdf_x')
    with mp.workprec(128):
        return float(mp.ncdf(_qmp(xq)))


def bs_call_scalar(k: object, v: object) -> float:
    """Forward-normalized Black-Scholes call E[(e^X - k)_+] on DOMAIN."""
    _ctx()
    kq = _ranged(k, 'k')
    vq = _ranged(v, 'v')
    return float(_cert_mix_call(kq, [(Fraction(1), -vq / 2, vq)]))


def solve_depressed_cubic_pos(a: object, b: object, rhs: object) -> float:
    """Unique positive root of a u^3 + b u = rhs on DOMAIN['cubic_*']."""
    _ctx()
    aq = _ranged(a, 'cubic_a')
    bq = _ranged(b, 'cubic_b')
    rq = _ranged(rhs, 'cubic_rhs')
    if _all_bin64((a, b, rhs), (aq, bq, rq)):
        return _k_solve_depressed_cubic_pos(
            _flt(a, aq), _flt(b, bq), _flt(rhs, rq)
        )
    with mp.workdps(120):
        return float(_mp_solve_depressed_cubic_pos(_qmp(aq), _qmp(bq), _qmp(rq)))


def mp_m2gm_reg_components(
    v: object, m3: object, k4: object, *, use_bisection: bool = False
) -> tuple[list[tuple[mp.mpf, mp.mpf, mp.mpf]], dict[str, mp.mpf]]:
    """mpmath M2GM-Reg components for moments in DOMAIN."""
    _ctx()
    _need(type(use_bisection) is bool, 'use_bisection_type',
          type(use_bisection).__name__)
    vq, m3q, k4q = _moment_q(v, m3, k4)
    if _all_bin64((v, m3, k4), (vq, m3q, k4q)):
        return _k_mp_m2gm_reg_components(
            _flt(v, vq), _flt(m3, m3q), _flt(k4, k4q),
            use_bisection=use_bisection,
        )
    return _mp_m2gm_reg_components_q(vq, m3q, k4q, use_bisection=use_bisection)


def mp_eval_mixture(
    comps: object, k_list: object = (0.5, 0.8, 1.0, 1.25, 2.0)
) -> tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf, list[mp.mpf]]:
    """Moments, MGF(1) and calls of components in DOMAIN as mpf values.

    The moments are exact and rounded once to the ambient precision; MGF(1)
    and the calls are evaluated adaptively targeting 8 bits beyond it (at least 80).
    """
    _ctx()
    comps_q = _comp_q(comps)
    ks = _k_list_arg(k_list)
    bits = max(80, mp.mp.prec + 8)
    var, m3, k4 = _q_moments(comps_q)
    mgf = _cert_mgf(comps_q, bits)
    calls = [_cert_mix_call(kq, comps_q, bits) for kq in ks]
    return (_qmp(var), _qmp(m3), _qmp(k4), +mgf, [+c for c in calls])


def m2gm_reg_components(
    v: object, m3: object, k4: object
) -> tuple[
    list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
    dict[str, float | mp.mpf],
]:
    """M2GM-Reg components and diagnostics for moments in DOMAIN."""
    _ctx()
    vq, m3q, k4q = _moment_q(v, m3, k4)
    if _all_bin64((v, m3, k4), (vq, m3q, k4q)):
        return _k_m2gm_reg_components(
            _flt(v, vq), _flt(m3, m3q), _flt(k4, k4q)
        )
    return _mp_m2gm_reg_components_q(vq, m3q, k4q)


def m2gm_eq_components(
    v: object, m3: object, k4: object
) -> list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]]:
    """M2GM-Jump/Eq components for moments in DOMAIN."""
    _ctx()
    vq, m3q, k4q = _moment_q(v, m3, k4)
    if _all_bin64((v, m3, k4), (vq, m3q, k4q)):
        return _k_m2gm_eq_components(
            _flt(v, vq), _flt(m3, m3q), _flt(k4, k4q)
        )
    return _mp_m2gm_eq_components_q(vq, m3q, k4q)


def m2gm_svshift_components(
    v: object, m3: object, k4: object
) -> list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]]:
    """SV+Shift components for moments in DOMAIN."""
    _ctx()
    vq, m3q, k4q = _moment_q(v, m3, k4)
    if _all_bin64((v, m3, k4), (vq, m3q, k4q)):
        return _k_m2gm_svshift_components(
            _flt(v, vq), _flt(m3, m3q), _flt(k4, k4q)
        )
    return _mp_m2gm_svshift_components_q(vq, m3q, k4q)


def mix_martingale_shift(
    comps: object, *, min_dps: object = 0
) -> tuple[float | mp.mpf, list[tuple[float | mp.mpf, ...]]]:
    """Martingale drift c and (w, w F, ln F, vv) per positive-weight component.

    w is the exactly normalized weight.  With min_dps == 0 every value is the
    binary64 rounding of an adaptive-precision mpmath evaluation; otherwise
    every value is an mpf evaluated adaptively targeting max(60, ceil(3.33 min_dps) + 8) bits.
    """
    _ctx()
    dps = _int_arg(min_dps, 'min_dps')
    comps_q = _comp_q(comps)
    bits = _CERT_BITS if dps == 0 else max(_CERT_BITS, (dps * 333 + 99) // 100 + 8)
    c, rows = _cert_shift(comps_q, bits)
    if dps == 0:
        return float(c), [(float(w), float(wf), float(lf), float(vv))
                          for (w, _, vv), (wf, lf) in zip(comps_q, rows)]
    with mp.workprec(bits):
        return +c, [(_qmp(w), +wf, +lf, _qmp(vv))
                    for (w, _, vv), (wf, lf) in zip(comps_q, rows)]


def mix_call_scalar(k: object, comps: object) -> float:
    """Martingale Gaussian-mixture call for k and components in DOMAIN."""
    _ctx()
    kq = _ranged(k, 'k')
    return float(_cert_mix_call(kq, _comp_q(comps)))


def corrado_su_jmn_scalar(k: object, v: object, m3: object, k4: object) -> float:
    """JMN Gram-Charlier call for k and moments in DOMAIN (w >= jmn_w_min)."""
    _ctx()
    kq = _ranged(k, 'k')
    vq, m3q, k4q = _moment_q(v, m3, k4)
    w_q = 1 + m3q / 6 + k4q / 24
    _need(w_q >= DOMAIN_Q['jmn_w_min'], 'jmn_w', repr(float(w_q)))
    return float(_cert_jmn(kq, vq, m3q, k4q, w_q))


def mixture_moments(comps: object) -> tuple[float, float, float, float]:
    """(var, m3, k4, MGF(1)) of components in DOMAIN.

    The moments are exact and rounded once to binary64; MGF(1) is evaluated adaptively.
    """
    _ctx()
    comps_q = _comp_q(comps)
    var, m3, k4 = _q_moments(comps_q)
    return (float(var), float(m3), float(k4),
            float(_cert_mgf(comps_q, _CERT_BITS)))


def count_arb_violations(ks: object, prices: object) -> int:
    """Static no-arbitrage break count, evaluated exactly on DOMAIN inputs.

    Same tests as the kernel (bounds, monotonicity, convexity with the
    tolerances DOMAIN_Q['arb_tol'] = 10^-9, 10^-8, 10^-7) in exact rational
    arithmetic, so the count never depends on float rounding of slopes.
    """
    _ctx()
    _need(type(ks) in (list, tuple) and type(prices) in (list, tuple),
          'arb_type', f'{type(ks).__name__}, {type(prices).__name__}')
    _need(len(ks) == len(prices), 'arb_len', f'{len(ks)} vs {len(prices)}')
    lo, hi = DOMAIN['arb_n']
    _need(lo <= len(ks) <= hi, 'arb_n', str(len(ks)))
    kq = [_ranged(k, 'k') for k in ks]
    pq = [_ranged(p, 'arb_p') for p in prices]
    _need(all(a < b for a, b in zip(kq, kq[1:])), 'arb_order',
          'strikes must be strictly increasing')
    t9, t8, t7 = DOMAIN_Q['arb_tol']
    vb = sum(1 for k, p in zip(kq, pq)
             if p < max(1 - k, Fraction(0)) - t9 or p > 1 + t9)
    slopes = [(pq[i + 1] - pq[i]) / (kq[i + 1] - kq[i])
              for i in range(len(kq) - 1)]
    vm = sum(1 for sl in slopes if sl > t8 or sl < -1 - t7)
    vc = sum(1 for a, b in zip(slopes, slopes[1:]) if b - a < -t7)
    return vb + vm + vc


def m2gm_reg_components_std(
    v: object, skew: object, ekurt: object
) -> tuple[
    list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
    dict[str, float | mp.mpf],
]:
    """M2GM-Reg components from (v, skew, ekurt) in DOMAIN."""
    _ctx()
    vq = _ranged(v, 'v')
    sq = _ranged(skew, 'skew')
    eq = _ranged(ekurt, 'ekurt')
    gap = DOMAIN_Q['shape_gap']
    _need(sq == 0 or abs(sq) >= gap, 'std_skew_gap', val=skew)
    _need(eq == 0 or abs(eq) >= gap, 'std_ekurt_gap', val=ekurt)
    if _all_bin64((v, skew, ekurt), (vq, sq, eq)):
        return _k_m2gm_reg_components_std(
            _flt(v, vq), _flt(skew, sq), _flt(ekurt, eq)
        )
    return _mp_m2gm_reg_components_std_q(vq, sq, eq)


def _indep_phi(d: mp.mpf, inv_sqrt2: mp.mpf) -> mp.mpf:
    """Standard normal CDF via mp.erfc with safe clipping beyond +-2^16."""
    if d > _CLIP:
        return mp.mpf(1)
    if d < -_CLIP:
        return mp.mpf(0)
    return mp.erfc(-d * inv_sqrt2) / 2


def _independent_erfc_call(
    kq: Fraction,
    comps_mp: list[tuple[mp.mpf, mp.mpf, mp.mpf]],
    dps: int,
) -> mp.mpf:
    """Independent high-precision call oracle E[(e^X - k)_+] using mp.erfc directly."""
    with mp.workdps(dps):
        km = mp.mpf(kq.numerator) / kq.denominator
        lk = mp.log(km)
        c = -mp.log(mp.fsum(w * mp.exp(mu + vv / 2) for w, mu, vv in comps_mp))
        inv_sqrt2 = 1 / mp.sqrt(2)
        tot = mp.mpf(0)
        for w, mu, vv in comps_mp:
            if vv == 0:
                tot += w * max(mp.exp(c + mu) - km, mp.mpf(0))
            else:
                s = mp.sqrt(vv)
                lf = c + mu + vv / 2
                d1 = (lf - lk) / s + s / 2
                d2 = d1 - s
                p1 = _indep_phi(d1, inv_sqrt2)
                p2 = _indep_phi(d2, inv_sqrt2)
                tot += w * (mp.exp(lf) * p1 - km * p2)
        return tot


def _independent_cubic_bisect(
    a: mp.mpf, b: mp.mpf, rhs: mp.mpf, hi_bound: mp.mpf
) -> mp.mpf:
    """Self-contained pure bisection for the unique positive root of a u^3 + b u = rhs."""
    lo = mp.mpf(0)
    hi = hi_bound
    while (a * hi * hi + b) * hi < rhs:
        hi *= 2
    iters = int(mp.mp.prec) + 64
    for _ in range(iters):
        mid = (lo + hi) / 2
        if (a * mid * mid + b) * mid < rhs:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def _independent_exact_reg_call(
    vq: Fraction, m3q: Fraction, k4q: Fraction, kq: Fraction, dps: int
) -> mp.mpf:
    """Independent high-precision M2GM-Reg call oracle directly from Section 3 formulas.

    Uses only exact Fraction branch predicates, fresh pure bisection on the two
    Section 3 cubics, and direct mp.erfc evaluation (zero calls to production
    constructors, solvers, shifts, or pricers).
    """
    cone_margin_q = 2 * vq * vq + k4q - (m3q * m3q) / vq
    with mp.workdps(dps):
        vm = mp.mpf(vq.numerator) / vq.denominator
        m3m = mp.mpf(m3q.numerator) / m3q.denominator
        k4m = mp.mpf(k4q.numerator) / k4q.denominator
        zero = mp.mpf(0)
        half = mp.mpf('0.5')
        if cone_margin_q <= 0:
            sv = mp.sqrt(vm)
            if m3q == 0:
                comps = [(half, -sv, zero), (half, sv, zero)]
            else:
                r = abs(m3m) / (vm * sv)
                s2 = (mp.sqrt(r * r + 4) + r) / 2
                s1 = 1 / s2
                w2 = s1 / (s1 + s2)
                w1 = 1 - w2
                x = -sv if m3q < 0 else sv
                comps = [(w1, -s1 * x, zero), (w2, s2 * x, zero)]
            return _independent_erfc_call(kq, comps, dps)
        if m3q == 0:
            if k4q == 0:
                return _independent_erfc_call(kq, [(mp.mpf(1), zero, vm)], dps)
            if k4q < 0:
                u = mp.sqrt(-k4m / 2)
                w = (
                    mp.mpf((2 * vq * vq + k4q).numerator)
                    / (2 * vq * vq + k4q).denominator
                ) / (2 * (vm + u))
                sw = mp.sqrt(w)
                s = mp.sqrt(u)
                km = mp.mpf(kq.numerator) / kq.denominator
                inv_sqrt2 = 1 / mp.sqrt(2)
                tot = zero
                for fwd in (1 + mp.tanh(s), 1 - mp.tanh(s)):
                    d1 = mp.log(fwd / km) / sw + sw / 2
                    d2 = d1 - sw
                    p1 = _indep_phi(d1, inv_sqrt2)
                    p2 = _indep_phi(d2, inv_sqrt2)
                    tot += (fwd * p1 - km * p2) / 2
                return tot
            r = mp.sqrt(3 * k4m) / vm
            s2 = (mp.sqrt(r * r + 4) + r) / 2
            s1 = 1 / s2
            w2 = s1 / (s1 + s2)
            w1 = 1 - w2
            y = mp.sqrt(k4m / 3)
            return _independent_erfc_call(
                kq, [(w1, zero, vm - s1 * y), (w2, zero, vm + s2 * y)], dps
            )
        u_star = _independent_cubic_bisect(mp.mpf(2), k4m, m3m * m3m, vm)
        lam_min = u_star / (3 * vm - 2 * u_star)
        if m3q < 0:
            lam = max(lam_min, max(zero, 1 - (2 * u_star) / abs(m3m)))
        else:
            lam = lam_min
        rhs = (1 + 4 * lam - 2 * lam * lam) * (m3m * m3m)
        u = _independent_cubic_bisect(mp.mpf(6), 3 * k4m, rhs, vm)
        su = mp.sqrt(u)
        x = -su if m3q < 0 else su
        r = (lam * abs(m3m) / su) / u
        s2 = (mp.sqrt(r * r + 4) + r) / 2
        s1 = 1 / s2
        w2 = s1 / (s1 + s2)
        w1 = 1 - w2
        y = (1 - lam) * (abs(m3m) / su) / 3
        comps = [
            (w1, -s1 * x, vm - u - s1 * y),
            (w2, s2 * x, vm - u + s2 * y),
        ]
        return _independent_erfc_call(kq, comps, dps)


def run_exact_input_boundary_parity() -> dict[str, object]:
    """Verify exact-input branch selection & pricing in four separated check buckets.

    1. ``switch_oracle`` (20 independent price checks): symmetric k4 = 3 +- 2^-60
       and skewed u + |h| = v discontinuity switch tests (+ binary64 neighbors),
       each priced by an independent 120-digit mp.erfc oracle.
    2. ``hamburger_oracle`` (18 independent price checks): ordinary binary64
       near-Hamburger tail strikes (k4 = -2 + 2^-16), exact rational near-atom
       smoothing (k4 = -2 + 2^-1124, checking strict-interior vv > 0), symmetric
       and skewed Hamburger boundary perturbations +- 2^-60 at ATM and
       variance-sensitive near-atom strikes, and non-binary64 exact rationals/
       Decimals — each priced directly from (v, m3, k4) via Section 3 formulas,
       pure bisection, and mp.erfc (zero calls to production constructors/pricers).
    3. ``moment_and_wrapper_checks``: exact rational moment-recovery checks across
       all four public constructors plus standardized Reg, and separate
       Reg-vs-mp_Reg wrapper cross-consistency (never counted as an independent
       oracle).
    4. ``cubic_root_checks``: exact rational depressed-cubic root against
       independent pure bisection.
    """
    _ctx()
    eps = Fraction(1, 2 ** 60)
    ok_all = True

    def _check_moments_exact(
        comps: list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
        vq: Fraction,
        m3q: Fraction,
        k4q: Fraction,
    ) -> float:
        k4e = max(k4q, m3q * m3q / vq - 2 * vq * vq)
        comps_q = _comp_q(comps)
        vr, m3r, k4r = _q_moments(comps_q)
        with mp.workdps(120):
            vm = mp.mpf(vq.numerator) / vq.denominator
            m3m = mp.mpf(m3q.numerator) / m3q.denominator
            k4m = mp.mpf(k4e.numerator) / k4e.denominator
            ev = abs(mp.mpf(vr.numerator) / vr.denominator - vm) / vm
            e3 = abs(mp.mpf(m3r.numerator) / m3r.denominator - m3m) / max(
                vm ** mp.mpf('1.5'), abs(m3m)
            )
            e4 = abs(mp.mpf(k4r.numerator) / k4r.denominator - k4m) / max(
                vm * vm, abs(k4m)
            )
            return float(max(ev, e3, e4))

    # Bucket 1: Independent SV+Shift / Jump discontinuity switch oracle (20 price checks)
    switch_max_abs_err = 0.0
    switch_max_rel_err = 0.0
    switch_cases = 0
    switch_branches_ok = True
    max_moment_err = 0.0
    moment_checks = 0
    sym_table: list[dict[str, object]] = []

    sym_inputs = [
        ('bin64_pred_3', math.nextafter(3.0, 0.0), 'svshift'),
        ('exact_3_minus_2m60', Fraction(3) - eps, 'svshift'),
        ('exact_3', Fraction(3), 'svshift'),
        ('exact_3_plus_2m60', Fraction(3) + eps, 'jump'),
        ('bin64_succ_3', math.nextafter(3.0, 4.0), 'jump'),
    ]
    k_atm_comp1 = Fraction(53788284274, 100000000000)
    with mp.workdps(120):
        for label, k4_in, want_branch in sym_inputs:
            k4q = Fraction(k4_in)
            comps = m2gm_svshift_components(1, 0, k4_in)
            k4m = mp.mpf(k4q.numerator) / k4q.denominator
            if k4q <= 3:
                rt = mp.sqrt(k4m / 3)
                diff_m = mp.mpf((3 - k4q).numerator) / (3 - k4q).denominator
                v1_o = mp.mpf(0) if k4q == 3 else diff_m / (3 * (1 + rt))
                oracle_comps = [
                    (mp.mpf('0.5'), mp.mpf(0), v1_o),
                    (mp.mpf('0.5'), mp.mpf(0), 1 + rt),
                ]
            else:
                p_o = 3 / (3 + 2 * k4m)
                d_o = mp.sqrt(k4m / (3 * p_o * (1 - p_o)))
                oracle_comps = [
                    (1 - p_o, mp.mpf(0), 1 - p_o * d_o),
                    (p_o, mp.mpf(0), 1 + (1 - p_o) * d_o),
                ]
            got_branch = 'svshift' if abs(float(comps[0][0]) - 0.5) < 1e-6 else 'jump'
            if got_branch != want_branch:
                switch_branches_ok = False
            max_moment_err = max(
                max_moment_err, _check_moments_exact(comps, Fraction(1), Fraction(0), k4q)
            )
            moment_checks += 1
            for kq in (Fraction(1), k_atm_comp1):
                got_p = mix_call_scalar(kq, comps)
                ref_p = _independent_erfc_call(kq, oracle_comps, 120)
                a_err = float(abs(mp.mpf(got_p) - ref_p))
                r_err = float(abs(mp.mpf(got_p) - ref_p) / ref_p) if ref_p > 0 else a_err
                switch_max_abs_err = max(switch_max_abs_err, a_err)
                switch_max_rel_err = max(switch_max_rel_err, r_err)
                if kq == 1:
                    sym_table.append({
                        'case': label,
                        'branch': got_branch,
                        'public_call': got_p,
                        'oracle_call': float(ref_p),
                        'abs_err': a_err,
                        'rel_err': r_err,
                    })
                switch_cases += 1

    m3_sk = Fraction(189, 512)
    k4_sk = Fraction(11905, 4096)
    skew_inputs = [
        ('skew_pred', math.nextafter(float(k4_sk), 0.0), 'svshift'),
        ('skew_minus_2m60', k4_sk - eps, 'svshift'),
        ('skew_exact', k4_sk, 'svshift'),
        ('skew_plus_2m60', k4_sk + eps, 'jump'),
        ('skew_succ', math.nextafter(float(k4_sk), 4.0), 'jump'),
    ]
    with mp.workdps(120):
        for _label, k4_in, want_branch in skew_inputs:
            k4q = Fraction(k4_in)
            comps = m2gm_svshift_components(1, m3_sk, k4_in)
            m3m = mp.mpf(m3_sk.numerator) / m3_sk.denominator
            k4m = mp.mpf(k4q.numerator) / k4q.denominator
            if want_branch == 'svshift':
                u_o = _independent_cubic_bisect(mp.mpf(6), 3 * k4m, m3m * m3m, mp.mpf(1))
                s_o = mp.sqrt(u_o)
                h_o = m3m / (3 * s_o)
                oracle_comps = [
                    (mp.mpf('0.5'), -s_o, max(1 - u_o - h_o, mp.mpf(0))),
                    (mp.mpf('0.5'), s_o, max(1 - u_o + h_o, mp.mpf(0))),
                ]
            else:
                u_o = _independent_cubic_bisect(mp.mpf(2), k4m, m3m * m3m, mp.mpf(1))
                v0_o = max(1 - u_o, mp.mpf(0))
                a_u = 2 * u_o * mp.sqrt(u_o)
                den = mp.hypot(a_u, abs(m3m))
                w1_o = (den + abs(m3m)) / (2 * den)
                w2_o = (a_u / den) * (a_u / (2 * (den + abs(m3m))))
                d_o = den / u_o
                oracle_comps = [(w1_o, -w2_o * d_o, v0_o), (w2_o, w1_o * d_o, v0_o)]
            got_branch = 'svshift' if abs(float(comps[0][0]) - 0.5) < 1e-6 else 'jump'
            if got_branch != want_branch:
                switch_branches_ok = False
            max_moment_err = max(
                max_moment_err, _check_moments_exact(comps, Fraction(1), m3_sk, k4q)
            )
            moment_checks += 1
            for kq in (Fraction(1), Fraction(1, 2)):
                got_p = mix_call_scalar(kq, comps)
                ref_p = _independent_erfc_call(kq, oracle_comps, 120)
                a_err = float(abs(mp.mpf(got_p) - ref_p))
                r_err = float(abs(mp.mpf(got_p) - ref_p) / ref_p) if ref_p > 0 else a_err
                switch_max_abs_err = max(switch_max_abs_err, a_err)
                switch_max_rel_err = max(switch_max_rel_err, r_err)
                switch_cases += 1

    # Bucket 2: Independent Hamburger-boundary & near-Hamburger price oracle (18 checks)
    with mp.workdps(535):
        k_near_atom_1500 = Fraction(
            int(mp.ceil(mp.ldexp(1 + mp.tanh(mp.mpf(1)), 1500))), 2 ** 1500
        )
    k4_bin64_m16 = -2.0 + 2.0 ** -16
    k4_exact_m1124 = Fraction(-2) + Fraction(1, 2 ** 1124)

    hamburger_price_specs: list[tuple[str, object, object, object, object, int, bool]] = [
        ('bin64_sym_m16_tail1', 1.0, 0.0, k4_bin64_m16, 1.7788807050096618, 120, True),
        ('bin64_sym_m16_tail2', 1.0, 0.0, k4_bin64_m16, 1.8317673247495028, 120, True),
        ('exact_sym_m1124_near_atom', 1, 0, k4_exact_m1124, k_near_atom_1500, 535, True),
        ('exact_sym_m60_atm', Fraction(1), Fraction(0), Fraction(-2) + eps, Fraction(1), 160, True),
        ('exact_sym_m60_upper_atom', Fraction(1), Fraction(0), Fraction(-2) + eps, Fraction(1761594156, 10 ** 9), 160, True),
        ('exact_sym_bdy_atm', Fraction(1), Fraction(0), Fraction(-2), Fraction(1), 120, False),
        ('exact_sym_proj_atm', Fraction(1), Fraction(0), Fraction(-2) - eps, Fraction(1), 120, False),
        ('exact_pos_m60_atm', Fraction(1), Fraction(1), Fraction(-1) + eps, Fraction(1), 160, True),
        ('exact_pos_m60_upper_atom', Fraction(1), Fraction(1), Fraction(-1) + eps, Fraction(2827008595, 10 ** 9), 160, True),
        ('exact_pos_bdy_atm', Fraction(1), Fraction(1), Fraction(-1), Fraction(1), 120, False),
        ('exact_pos_proj_atm', Fraction(1), Fraction(1), Fraction(-1) - eps, Fraction(1), 120, False),
        ('exact_neg_m60_atm', Fraction(1), Fraction(-1), Fraction(-1) + eps, Fraction(1), 160, True),
        ('exact_neg_m60_upper_atom', Fraction(1), Fraction(-1), Fraction(-1) + eps, Fraction(1327761815, 10 ** 9), 160, True),
        ('exact_neg_bdy_atm', Fraction(1), Fraction(-1), Fraction(-1), Fraction(1), 120, False),
        ('exact_neg_proj_atm', Fraction(1), Fraction(-1), Fraction(-1) - eps, Fraction(1), 120, False),
        ('exact_rational_interior', Fraction(1, 3), Fraction(-1, 7), Fraction(5, 9), Fraction(1), 120, True),
        ('decimal_interior', Decimal('0.04'), Decimal('-0.004'), Decimal('0.016'), Fraction(1), 120, True),
        ('exact_sym_m60_deep_tail', Fraction(1), Fraction(0), Fraction(-2) + eps, Fraction(1761594156, 10 ** 9) + Fraction(1, 2 ** 32), 160, True),
    ]
    hamb_max_abs_err = 0.0
    hamb_max_rel_err = 0.0
    hamb_strict_pos_ok = True
    near_hamb_table: list[dict[str, object]] = []
    for label, v_in, m3_in, k4_in, k_in, dps, want_pos_vv in hamburger_price_specs:
        vq, m3q, k4q, kq = Fraction(v_in), Fraction(m3_in), Fraction(k4_in), Fraction(k_in)
        comps, _ = m2gm_reg_components(v_in, m3_in, k4_in)
        if want_pos_vv and not all(c[2] > 0 for c in comps):
            hamb_strict_pos_ok = False
        got_p = mix_call_scalar(k_in, comps)
        ref_p = _independent_exact_reg_call(vq, m3q, k4q, kq, dps)
        with mp.workdps(dps):
            diff = abs(mp.mpf(got_p) - ref_p)
            a_err = float(diff)
            r_err = float(diff / ref_p) if ref_p > 0 else a_err
        hamb_max_abs_err = max(hamb_max_abs_err, a_err)
        hamb_max_rel_err = max(hamb_max_rel_err, r_err)
        if label in ('bin64_sym_m16_tail1', 'bin64_sym_m16_tail2', 'exact_sym_m1124_near_atom'):
            near_hamb_table.append({
                'case': label,
                'public_call': got_p,
                'oracle_call': float(ref_p),
                'abs_err': a_err,
                'rel_err': r_err,
                'strict_interior_vv_pos': all(c[2] > 0 for c in comps),
            })

    # Bucket 3: Exact rational moment checks & separate Reg/mp_Reg wrapper consistency
    moment_triples = [
        (Fraction(1), Fraction(0), Fraction(-2) + eps),
        (Fraction(1), Fraction(0), Fraction(-2)),
        (Fraction(1), Fraction(0), Fraction(-2) - eps),
        (Fraction(1), Fraction(1), Fraction(-1) + eps),
        (Fraction(1), Fraction(1), Fraction(-1)),
        (Fraction(1), Fraction(1), Fraction(-1) - eps),
        (Fraction(1), Fraction(-1), Fraction(-1) + eps),
        (Fraction(1), Fraction(-1), Fraction(-1) - eps),
        (Fraction(1, 3), Fraction(-1, 7), Fraction(5, 9)),
        (Decimal('0.04'), Decimal('-0.004'), Decimal('0.016')),
    ]
    wrapper_max_abs_diff = 0.0
    wrapper_checks = 0
    for v_in, m3_in, k4_in in moment_triples:
        vq, m3q, k4q = Fraction(v_in), Fraction(m3_in), Fraction(k4_in)
        c_reg, _ = m2gm_reg_components(v_in, m3_in, k4_in)
        c_mp, _ = mp_m2gm_reg_components(v_in, m3_in, k4_in)
        c_eq = m2gm_eq_components(v_in, m3_in, k4_in)
        c_sv = m2gm_svshift_components(v_in, m3_in, k4_in)
        for comps in (c_reg, c_mp, c_eq, c_sv):
            max_moment_err = max(
                max_moment_err, _check_moments_exact(comps, vq, m3q, k4q)
            )
            moment_checks += 1
        wrapper_max_abs_diff = max(
            wrapper_max_abs_diff,
            abs(mix_call_scalar(1, c_reg) - mix_call_scalar(1, c_mp)),
        )
        wrapper_checks += 1

    c_std, _ = m2gm_reg_components_std(Fraction(1), Fraction(1), Fraction(-1) + eps)
    max_moment_err = max(
        max_moment_err, _check_moments_exact(c_std, Fraction(1), Fraction(1), Fraction(-1) + eps)
    )
    moment_checks += 1

    # Bucket 4: Independent exact depressed-cubic root check
    u_got = solve_depressed_cubic_pos(Fraction(2), Fraction(1, 3), Fraction(1, 7))
    with mp.workdps(120):
        u_ref = _independent_cubic_bisect(
            mp.mpf(2), mp.mpf(1) / 3, mp.mpf(1) / 7, mp.mpf(2)
        )
        u_err = float(abs(mp.mpf(u_got) - u_ref) / u_ref)

    ok_all = (
        ok_all
        and switch_branches_ok
        and hamb_strict_pos_ok
        and switch_max_abs_err < 1e-14
        and switch_max_rel_err < 1e-14
        and hamb_max_abs_err < 1e-14
        and hamb_max_rel_err < 1e-13
        and max_moment_err < 1e-14
        and wrapper_max_abs_diff < 1e-15
        and u_err < 1e-14
    )
    return {
        'ok': ok_all,
        'switch_oracle': {
            'n_independent_price_cases': switch_cases,
            'all_branches_ok': switch_branches_ok,
            'max_abs_err': switch_max_abs_err,
            'max_rel_err': switch_max_rel_err,
            'sym_svshift_jump_table': sym_table,
        },
        'hamburger_oracle': {
            'n_independent_price_cases': len(hamburger_price_specs),
            'strict_interior_vv_pos_ok': hamb_strict_pos_ok,
            'max_abs_err': hamb_max_abs_err,
            'max_rel_err': hamb_max_rel_err,
            'near_hamburger_regressions': near_hamb_table,
        },
        'moment_and_wrapper_checks': {
            'n_exact_moment_checks': moment_checks,
            'max_moment_rel_err': max_moment_err,
            'n_wrapper_consistency_checks': wrapper_checks,
            'wrapper_max_abs_diff': wrapper_max_abs_diff,
        },
        'cubic_root_checks': {
            'n_independent_root_checks': 1,
            'max_rel_err': u_err,
        },
    }


def verify_sabr_boundary_diagnostics(
    sabr_diag: dict[str, object], sb: dict[str, object]
) -> dict[str, object]:
    """Derive all observed SABR simulation counts live from attempt rows and cross-check.

    DOMAIN: exactly the objects loaded from the deposited JSON files.
    """
    _pinned_obj(sabr_diag, 'sabr_boundary_diagnostics.json', 'sabr_data')
    _pinned_obj(sb, 'synthetic_benchmark_results.json', 'sb_data')
    meta = sabr_diag['metadata']
    attempts = sabr_diag['attempts']
    summary_stored = sabr_diag['summary']
    n_paths = int(meta['n_paths_per_draw'])
    n_attempts = len(attempts)
    accepted = [r for r in attempts if r['accepted']]
    rejected = [r for r in attempts if not r['accepted']]
    n_accepted = len(accepted)
    n_rejected = len(rejected)
    n_rej_boundary = sum(
        1 for r in rejected if r.get('rejection_reason') == 'terminal_floor_fraction_gt_1e-4'
    )
    n_rej_var = sum(
        1 for r in rejected if r.get('rejection_reason') == 'variance_out_of_range'
    )
    acc_floored = [int(r['n_paths_floored']) for r in accepted]
    n_acc_with_floor = sum(1 for c in acc_floored if c > 0)
    total_floored_acc = sum(acc_floored)
    max_floored_acc = max(acc_floored) if acc_floored else 0
    total_paths_acc = n_accepted * n_paths
    pct_floored_acc = 100.0 * total_floored_acc / float(total_paths_acc)

    # Cross-check accepted draws against synthetic_benchmark_results.json SABR cone points
    sb_cone_sabr = [
        (float(pt['skew']), float(pt['ekurt']))
        for pt in sb['cone_sample_points']
        if pt['family'] == 'SABR'
    ]
    cone_match = len(sb_cone_sabr) == n_accepted
    max_skew_diff = 0.0
    max_ek_diff = 0.0
    if cone_match:
        for row, (sk_sb, ek_sb) in zip(accepted, sb_cone_sabr):
            max_skew_diff = max(max_skew_diff, abs(float(row['skew']) - sk_sb))
            max_ek_diff = max(max_ek_diff, abs(float(row['ekurt']) - ek_sb))
        cone_match = max_skew_diff < 1e-12 and max_ek_diff < 1e-10

    attempt_ids_ok = [int(r['attempt_id']) for r in attempts] == list(range(1, n_attempts + 1))
    summary_match = (
        int(summary_stored['n_attempts']) == n_attempts
        and int(summary_stored['n_accepted']) == n_accepted
        and int(summary_stored['n_rejected']) == n_rejected
        and int(summary_stored['n_rejected_boundary_filter']) == n_rej_boundary
        and int(summary_stored['n_rejected_variance_filter']) == n_rej_var
        and int(summary_stored['n_accepted_with_floored_paths']) == n_acc_with_floor
        and int(summary_stored['total_paths_accepted']) == total_paths_acc
        and int(summary_stored['total_floored_paths_accepted']) == total_floored_acc
        and int(summary_stored['max_floored_paths_per_accepted_draw']) == max_floored_acc
        and abs(float(summary_stored['pct_floored_paths_accepted']) - pct_floored_acc) < 1e-15
    )
    sb_meta_match = (
        int(meta['seed']) == int(sb['metadata']['seed'])
        and n_accepted == int(sb['by_family']['SABR']['n_instances'])
        and str(meta['synthetic_benchmark_results_sha256'])
        == EXPECTED_DATA_SHA256['synthetic_benchmark_results.json']
    )
    ok = attempt_ids_ok and summary_match and sb_meta_match and cone_match
    return {
        'ok': ok,
        'n_attempts': n_attempts,
        'n_accepted': n_accepted,
        'n_rejected': n_rejected,
        'n_rejected_boundary_filter': n_rej_boundary,
        'n_rejected_variance_filter': n_rej_var,
        'n_accepted_with_floored_paths': n_acc_with_floor,
        'total_paths_accepted': total_paths_acc,
        'total_floored_paths_accepted': total_floored_acc,
        'pct_floored_paths_accepted': pct_floored_acc,
        'max_floored_paths_per_accepted_draw': max_floored_acc,
        'max_skew_diff_vs_sb': max_skew_diff,
        'max_ekurt_diff_vs_sb': max_ek_diff,
    }


def verify_real_market_fallback_diagnostics(
    fb_diag: dict[str, object], rm: dict[str, object]
) -> dict[str, object]:
    """Cross-check ATM-inversion fallback counts and OPRA stubs against rm.

    DOMAIN: exactly the objects loaded from the deposited JSON files.
    """
    _pinned_obj(fb_diag, 'real_market_fallback_diagnostics.json', 'fb_data')
    _pinned_obj(rm, 'real_market_results.json', 'rm_data')
    meta = fb_diag['metadata']
    full_blk = fb_diag['full_chains']
    p1_blk = fb_diag['protocol1_cross_strike']
    p2a_blk = fb_diag['protocol2a_wing_extrapolation']
    p3_blk = fb_diag['protocol3_next_day_oot']
    stub_blk = fb_diag['opra_stub_filter']
    cal_blk = fb_diag['atm_calibration_brackets']

    syms = ('SPX', 'SPXW', 'SPY', 'TSLA', 'KO')
    meta_ok = (
        str(meta['raw_zip_sha256']) == EXPECTED_RAW_ZIP_SHA256
        and str(meta['real_market_results_sha256'])
        == EXPECTED_DATA_SHA256['real_market_results.json']
        and int(meta['n_trading_days']) == int(rm['metadata']['n_trading_days'])
    )

    full_total = sum(int(full_blk['by_symbol'][s]['n_chains']) for s in syms)
    full_fb = sum(int(full_blk['by_symbol'][s]['n_fallbacks']) for s in syms)
    full_ok = (
        full_total == int(full_blk['total_chains'])
        == int(rm['hamburger_cone_empirical']['total_chains'])
        and full_fb == int(full_blk['total_fallbacks']) == 0
        and all(
            int(full_blk['by_symbol'][s]['n_chains'])
            == int(rm['hamburger_cone_empirical']['by_symbol'][s]['n_chains'])
            and int(full_blk['by_symbol'][s]['n_fallbacks']) == 0
            for s in syms
        )
    )

    p1_total = sum(int(p1_blk['by_symbol'][s]['n_folds']) for s in syms)
    p1_fb = sum(int(p1_blk['by_symbol'][s]['n_fallbacks']) for s in syms)
    p1_rm_all = rm['protocol1_cross_strike']['ALL']
    p1_rm_eur = rm['protocol1_cross_strike']['by_market_group']['European Index']
    p1_c_all = p1_blk['clean_excluding_fallbacks']['ALL']
    p1_c_eur = p1_blk['clean_excluding_fallbacks']['European Index']
    p1_ok = (
        p1_total == int(p1_blk['total_folds']) == int(p1_rm_all['n_folds'])
        and p1_fb == int(p1_blk['total_fallbacks']) == 0
        and all(
            int(p1_blk['by_symbol'][s]['n_folds'])
            == int(rm['protocol1_cross_strike']['by_symbol'][s]['n_folds'])
            and int(p1_blk['by_symbol'][s]['n_fallbacks']) == 0
            for s in syms
        )
        and int(p1_c_all['n_calls']) == int(p1_rm_all['n_calls'])
        and abs(float(p1_c_all['rmse_bs_atm']) - float(p1_rm_all['models']['BS-ATM']['rmse'])) < 1e-12
        and abs(float(p1_c_all['rmse_m2gm_reg']) - float(p1_rm_all['models']['M2GM-Reg']['rmse'])) < 1e-12
        and int(p1_c_eur['n_calls']) == int(p1_rm_eur['n_calls'])
        and abs(float(p1_c_eur['rmse_bs_atm']) - float(p1_rm_eur['models']['BS-ATM']['rmse'])) < 1e-12
        and abs(float(p1_c_eur['rmse_m2gm_reg']) - float(p1_rm_eur['models']['M2GM-Reg']['rmse'])) < 1e-12
    )

    p2a_total = sum(int(p2a_blk['by_symbol'][s]['n_chains']) for s in syms)
    p2a_fb = sum(int(p2a_blk['by_symbol'][s]['n_fallbacks']) for s in syms)
    p2a_ok = (
        p2a_total == int(p2a_blk['total_chains'])
        == int(rm['protocol2_wing_extrapolation']['ALL']['n_chains'])
        and p2a_fb == int(p2a_blk['total_fallbacks']) == 0
        and all(int(p2a_blk['by_symbol'][s]['n_fallbacks']) == 0 for s in syms)
    )

    p3_total = sum(int(p3_blk['by_symbol'][s]['n_chains']) for s in syms)
    p3_cur = sum(int(p3_blk['by_symbol'][s]['cur_fallbacks']) for s in syms)
    p3_prev = sum(int(p3_blk['by_symbol'][s]['prev_fallbacks']) for s in syms)
    p3_either = sum(int(p3_blk['by_symbol'][s]['either_fallbacks']) for s in syms)
    p3_rm_all = rm['protocol3_next_day_oot']['ALL']
    p3_rm_eur = rm['protocol3_next_day_oot']['by_market_group']['European Index']
    p3_c_all = p3_blk['clean_excluding_either_day_fallbacks']['ALL']
    p3_c_eur = p3_blk['clean_excluding_either_day_fallbacks']['European Index']
    p3_ok = (
        p3_total == int(p3_blk['total_chain_transitions']) == int(p3_rm_all['n_chains'])
        and p3_cur == int(p3_blk['cur_day_fallbacks']) == 0
        and p3_prev == int(p3_blk['prev_day_fallbacks']) == 0
        and p3_either == int(p3_blk['either_day_fallbacks']) == 0
        and all(
            int(p3_blk['by_symbol'][s]['n_chains'])
            == int(rm['protocol3_next_day_oot']['by_symbol'][s]['n_chains'])
            and int(p3_blk['by_symbol'][s]['either_fallbacks']) == 0
            for s in syms
        )
        and int(p3_c_all['n_calls']) == int(p3_rm_all['n_calls'])
        and abs(float(p3_c_all['rmse_bs_atm']) - float(p3_rm_all['models']['BS-ATM']['rmse'])) < 1e-12
        and abs(float(p3_c_all['rmse_m2gm_reg']) - float(p3_rm_all['models']['M2GM-Reg']['rmse'])) < 1e-12
        and abs(float(p3_c_all['rmse_m2gm_reg_ratio']) - float(p3_rm_all['models']['M2GM-Reg-Ratio']['rmse'])) < 1e-12
        and abs(float(p3_c_all['rmse_m2gm_reg_naive_vatm']) - float(p3_rm_all['models']['M2GM-Reg-NaiveVATM']['rmse'])) < 1e-12
        and int(p3_c_eur['n_calls']) == int(p3_rm_eur['n_calls'])
        and abs(float(p3_c_eur['rmse_bs_atm']) - float(p3_rm_eur['models']['BS-ATM']['rmse'])) < 1e-12
        and abs(float(p3_c_eur['rmse_m2gm_reg']) - float(p3_rm_eur['models']['M2GM-Reg']['rmse'])) < 1e-12
        and abs(float(p3_c_eur['rmse_m2gm_reg_ratio']) - float(p3_rm_eur['models']['M2GM-Reg-Ratio']['rmse'])) < 1e-12
        and abs(float(p3_c_eur['rmse_m2gm_reg_naive_vatm']) - float(p3_rm_eur['models']['M2GM-Reg-NaiveVATM']['rmse'])) < 1e-12
    )

    stub_total = int(stub_blk['total_removed'])
    stub_eq = int(stub_blk['ask_eq_99999'])
    stub_gt = int(stub_blk['ask_gt_99999'])
    stub_lt = int(stub_blk['ask_lt_99999'])
    stub_ok = (
        stub_total == int(rm['metadata']['opra_stub_quotes_removed']) == 252
        and stub_eq == stub_total
        and stub_gt == 0
        and stub_lt == 0
    )

    p3_cal = cal_blk['protocol3_next_day_oot']
    p1_cal = cal_blk['protocol1_atmcal']
    p3_cal_total = sum(int(p3_cal['by_symbol'][s]['n_chains']) for s in syms)
    p3_cal_fail = sum(int(p3_cal['by_symbol'][s]['bracket_failures']) for s in syms)
    p3_cal_res_all = float(p3_cal['max_abs_atm_price_residual_all'])
    p3_cal_res_eur = float(p3_cal['max_abs_atm_price_residual_eur'])
    p1_cal_total = sum(int(p1_cal['by_symbol'][s]['n_folds']) for s in syms)
    p1_cal_fail = sum(int(p1_cal['by_symbol'][s]['bracket_failures']) for s in syms)
    p1_cal_res_all = float(p1_cal['max_abs_atm_price_residual_all'])
    p1_cal_res_eur = float(p1_cal['max_abs_atm_price_residual_eur'])
    cal_ok = (
        p3_cal_total == int(p3_cal['total_transitions']) == int(p3_rm_all['n_chains'])
        and p3_cal_fail == int(p3_cal['bracket_failures']) == 0
        and int(p3_cal['upper_bracket_failures']) == 0
        and int(p3_cal['lower_bracket_failures']) == 0
        and all(
            int(p3_cal['by_symbol'][s]['n_chains'])
            == int(rm['protocol3_next_day_oot']['by_symbol'][s]['n_chains'])
            and int(p3_cal['by_symbol'][s]['bracket_failures']) == 0
            for s in syms
        )
        and 0.0 < p3_cal_res_eur <= p3_cal_res_all < 1e-9
        and p1_cal_total == int(p1_cal['total_folds']) == int(p1_rm_all['n_folds'])
        and p1_cal_fail == int(p1_cal['bracket_failures']) == 0
        and all(
            int(p1_cal['by_symbol'][s]['n_folds'])
            == int(rm['protocol1_cross_strike']['by_symbol'][s]['n_folds'])
            and int(p1_cal['by_symbol'][s]['bracket_failures']) == 0
            for s in syms
        )
        and 0.0 < p1_cal_res_eur <= p1_cal_res_all < 1e-9
    )

    ok = meta_ok and full_ok and p1_ok and p2a_ok and p3_ok and stub_ok and cal_ok
    return {
        'ok': ok,
        'full_chains': full_total,
        'full_fallbacks': full_fb,
        'p1_folds': p1_total,
        'p1_fallbacks': p1_fb,
        'p2a_chains': p2a_total,
        'p2a_fallbacks': p2a_fb,
        'p3_chains': p3_total,
        'p3_cur_fallbacks': p3_cur,
        'p3_prev_fallbacks': p3_prev,
        'p3_either_fallbacks': p3_either,
        'p3_cal_bracket_failures': p3_cal_fail,
        'p3_cal_max_resid_all': p3_cal_res_all,
        'p3_cal_max_resid_eur': p3_cal_res_eur,
        'p1_cal_bracket_failures': p1_cal_fail,
        'p1_cal_max_resid_all': p1_cal_res_all,
        'p1_cal_max_resid_eur': p1_cal_res_eur,
        'opra_stubs_removed': stub_total,
        'opra_stubs_ask_eq_99999': stub_eq,
        'opra_stubs_ask_gt_99999': stub_gt,
        'opra_stubs_ask_lt_99999': stub_lt,
    }


def run_edge_case_verification() -> dict[str, float | int]:
    """Verify M2GM-Reg/SVShift/Jump across analytical edge cases and sub-1e-15 probes.

    Calls the _k_ kernels directly: these regressions deliberately exercise
    regimes beyond DOMAIN (subnormal, 1e-100 and 1e16-scale inputs).
    """
    _ctx()
    k_grid = [math.exp(-2.0 + 4.0 * i / 80.0) for i in range(81)]
    edge_cases = [
        (0.04, 0.0, 0.0),
        (0.25, 0.0, 0.0),
        (1.00, 0.0, 0.0),
        (0.04, 1e-6 * (0.04 ** 1.5), 10.0 * (0.04 ** 2)),
        (0.04, 1e-9 * (0.04 ** 1.5), 10.0 * (0.04 ** 2)),
        (0.04, 0.0426 * (0.04 ** 1.5), 10.0 * (0.04 ** 2)),
        (0.04, 1e-6 * (0.04 ** 1.5), 50.0 * (0.04 ** 2)),
        (0.25, 1e-6 * (0.25 ** 1.5), 10.0 * (0.25 ** 2)),
        (0.04, -1e-6 * (0.04 ** 1.5), 10.0 * (0.04 ** 2)),
        (0.04, -1e-9 * (0.04 ** 1.5), 10.0 * (0.04 ** 2)),
        (0.50, -3.0 * (0.50 ** 1.5), 50.0 * (0.50 ** 2)),
        (0.04, -2.73 * (0.04 ** 1.5), 13.49 * (0.04 ** 2)),
        (0.16, 0.0, 5.0 * (0.16 ** 2)),
        (0.16, 0.0, -1.5 * (0.16 ** 2)),
        (0.25, -0.25, (0.25 ** 2) / 0.25 - 2.0 * (0.25 ** 2)),
        (0.25, 0.30, (0.30 ** 2) / 0.25 - 2.0 * (0.25 ** 2)),
        (0.09, 0.0, -2.0 * (0.09 ** 2)),
        (0.25, -0.05, 0.05),
        (0.25, -0.20, 0.25),
        (1.00, -1.50, 4.00),
    ]

    max_v_err = 0.0
    max_m3_err = 0.0
    max_k4_err = 0.0
    max_mgf_err = 0.0
    total_arb = 0
    neg_bound_violations = 0
    pos_bound_violations = 0

    for v, m3, k4 in edge_cases:
        comps_reg, diag = _k_m2gm_reg_components(v, m3, k4)
        for comps in (
            comps_reg,
            _k_m2gm_svshift_components(v, m3, k4),
            _k_m2gm_eq_components(v, m3, k4),
        ):
            vr, m3r, k4r, mgf1 = _k_mixture_moments(comps)
            # True dimensionless residual scales (never floored at 1.0)
            max_v_err = max(max_v_err, abs(vr - v) / v)
            max_m3_err = max(max_m3_err, abs(m3r - m3) / max(v ** 1.5, abs(m3)))
            max_k4_err = max(max_k4_err, abs(k4r - k4) / max(v * v, abs(k4)))
            max_mgf_err = max(max_mgf_err, abs(mgf1 - 1.0))
            prices = [_k_mix_call_scalar(k, comps) for k in k_grid]
            total_arb += _k_count_arb_violations(k_grid, prices)

        if m3 < 0.0:
            if diag['mu2'] + 0.5 * diag['v2'] > 0.5 * v + 1e-12:
                neg_bound_violations += 1
        if m3 > 0.0 and k4 > 0.0:
            rhs = m3 * (3.0 / v + 1.0 / math.sqrt(k4))
            if not (0.0 < diag['mu2'] <= rhs + 1e-12):
                pos_bound_violations += 1

    # Explicit sub-cutoff & above-cutoff regression probes around 1e-15 * v^(3/2)
    v_cut, k4_cut = 0.04, 0.016
    cutoff_probes = (
        -5e-15 * (v_cut ** 1.5),
        -5e-16 * (v_cut ** 1.5),
        +5e-16 * (v_cut ** 1.5),
        +5e-15 * (v_cut ** 1.5),
    )
    cutoff_max_bisect_diff = 0.0
    cutoff_neg_5e16_call = 0.0
    cutoff_pos_5e16_mu2 = 0.0
    cutoff_pos_5e16_ub = 0.0
    for m3_c in cutoff_probes:
        comps_c, diag_c = _k_m2gm_reg_components(v_cut, m3_c, k4_cut)
        call_c = _k_mix_call_scalar(1.0, comps_c)
        mp_comps_b, _ = _k_mp_m2gm_reg_components(v_cut, m3_c, k4_cut, use_bisection=True)
        _, _, _, _, calls_b = _k_mp_eval_mixture(mp_comps_b, (1.0,))
        cutoff_max_bisect_diff = max(cutoff_max_bisect_diff, abs(call_c - float(calls_b[0])))
        if m3_c < 0.0:
            if diag_c['mu2'] + 0.5 * diag_c['v2'] > 0.5 * v_cut + 1e-12:
                neg_bound_violations += 1
            if abs(m3_c / (v_cut ** 1.5) + 5e-16) < 1e-25:
                cutoff_neg_5e16_call = call_c
        else:
            ub_c = m3_c * (3.0 / v_cut + 1.0 / math.sqrt(k4_cut))
            if not (0.0 < diag_c['mu2'] <= ub_c * (1.0 + 1e-12)):
                pos_bound_violations += 1
            if abs(m3_c / (v_cut ** 1.5) - 5e-16) < 1e-25:
                cutoff_pos_5e16_mu2 = float(diag_c['mu2'])
                cutoff_pos_5e16_ub = ub_c

    # Regression checks for tiny-kurtosis, tiny-variance Gaussian, ultra-rare Jump/Reg, and drift-cancellation probes
    sym_tiny_comps = _k_m2gm_eq_components(1.0, 0.0, 1e-18)
    sym_tiny_v, sym_tiny_m3, sym_tiny_k4, sym_tiny_mgf = _k_mixture_moments(sym_tiny_comps)
    sym_tiny_ok = (
        abs(sym_tiny_v - 1.0) < 1e-14
        and abs(sym_tiny_m3) < 1e-14
        and abs(sym_tiny_k4 - 1e-18) / 1e-18 < 1e-13
        and abs(sym_tiny_mgf - 1.0) < 1e-14
    )

    gauss_tiny_v = 1e-16
    gauss_tiny_bs = _k_bs_call_scalar(1.0, gauss_tiny_v)
    gauss_tiny_mix = _k_mix_call_scalar(1.0, _k_m2gm_reg_components(gauss_tiny_v, 0.0, 0.0)[0])
    gauss_tiny_exact = math.erf(math.sqrt(gauss_tiny_v) / (2.0 * math.sqrt(2.0)))
    gauss_tiny_ok = (
        abs(gauss_tiny_bs - gauss_tiny_exact) < 1e-22
        and abs(gauss_tiny_mix - gauss_tiny_exact) < 1e-22
    )

    jump_rare_comps = _k_m2gm_eq_components(0.04, 1e-100, 0.016)
    jump_rare_call = _k_mix_call_scalar(1.0, jump_rare_comps)
    _, _, _, jump_rare_mgf = _k_mixture_moments(jump_rare_comps)
    jump_rare_ok = (abs(jump_rare_call - 1.0) < 1e-12 and abs(jump_rare_mgf - 1.0) < 1e-14)

    reg_rare_neg_comps, reg_rare_neg_diag = _k_m2gm_reg_components(0.04, -1e-100, 0.016)
    reg_rare_neg_v, reg_rare_neg_m3, reg_rare_neg_k4, reg_rare_neg_mgf = _k_mixture_moments(
        reg_rare_neg_comps
    )
    reg_rare_neg_call = _k_mix_call_scalar(1.0, reg_rare_neg_comps)
    reg_rare_neg_ok = (
        abs(reg_rare_neg_v - 0.04) / 0.04 < 1e-14
        and abs(reg_rare_neg_m3 - (-1e-100)) / 1e-100 < 1e-14
        and abs(reg_rare_neg_k4 - 0.016) / 0.016 < 1e-14
        and abs(reg_rare_neg_mgf - 1.0) < 1e-14
        and math.isfinite(reg_rare_neg_call)
        and 0.0 < reg_rare_neg_call < 1.0
        and reg_rare_neg_diag['mu2'] + mp.mpf('0.5') * reg_rare_neg_diag['v2'] <= mp.mpf(0.02)
    )

    reg_rare_pos_comps, reg_rare_pos_diag = _k_m2gm_reg_components(0.04, 1e-100, 0.016)
    reg_rare_pos_v, reg_rare_pos_m3, reg_rare_pos_k4, reg_rare_pos_mgf = _k_mixture_moments(
        reg_rare_pos_comps
    )
    reg_rare_pos_call = _k_mix_call_scalar(1.0, reg_rare_pos_comps)
    reg_rare_pos_ub = mp.mpf(1e-100) * (mp.mpf(3) / mp.mpf(0.04) + 1 / mp.sqrt(mp.mpf(0.016)))
    reg_rare_pos_ok = (
        abs(reg_rare_pos_v - 0.04) / 0.04 < 1e-14
        and abs(reg_rare_pos_m3 - 1e-100) / 1e-100 < 1e-14
        and abs(reg_rare_pos_k4 - 0.016) / 0.016 < 1e-14
        and abs(reg_rare_pos_mgf - 1.0) < 1e-14
        and math.isfinite(reg_rare_pos_call)
        and 0.0 < reg_rare_pos_call < 1.0
        and 0 < reg_rare_pos_diag['mu2'] <= reg_rare_pos_ub
    )

    # Regression: Jump skew preservation across 1.1e-8 dispatch threshold (both signs)
    eq_skew_preserve_ok = True
    for v_s, m3_s, k4_s in (
        (1.0, +1.1e-8, -1.0),
        (1.0, -1.1e-8, -1.0),
        (0.04, +1.1e-8 * (0.04 ** 1.5), -(0.04 ** 2)),
        (0.04, -1.1e-8 * (0.04 ** 1.5), -(0.04 ** 2)),
    ):
        cs = _k_m2gm_eq_components(v_s, m3_s, k4_s)
        vs, m3r, k4r, mgfs = _k_mixture_moments(cs)
        if not (
            abs(vs - v_s) / v_s < 1e-12
            and abs(m3r - m3_s) / abs(m3_s) < 1e-12
            and abs(k4r - k4_s) / abs(k4_s) < 1e-12
            and abs(mgfs - 1.0) < 1e-12
        ):
            eq_skew_preserve_ok = False

    # Regression: extreme-scale cubic inputs without ZeroDivisionError or underflow
    cubic_extreme_scale_ok = True
    c_reg_240, diag_240 = _k_m2gm_reg_components(1.0, 0.1, 1e-240)
    call_240 = _k_mix_call_scalar(1.0, c_reg_240)
    if not (
        abs(float(diag_240['u_star']) - 0.170997594668) < 1e-10
        and abs(float(diag_240['u']) - 0.127686037828) < 1e-10
        and abs(call_240 - 0.391906811807) < 1e-10
    ):
        cubic_extreme_scale_ok = False
    for v_x, m3_x, k4_x in ((1.0, 0.1, 1e-240), (1e-110, 1e-165, 1e-220)):
        for comps_x in (
            _k_m2gm_reg_components(v_x, m3_x, k4_x)[0],
            _k_m2gm_eq_components(v_x, m3_x, k4_x),
            _k_m2gm_svshift_components(v_x, m3_x, k4_x),
        ):
            vx, m3x, k4x, mgfx = _k_mixture_moments(comps_x)
            cx = _k_mix_call_scalar(1.0, comps_x)
            if not (
                abs(vx - v_x) / v_x < 1e-12
                and abs(m3x - m3_x) / abs(m3_x) < 1e-12
                and abs(k4x - k4_x) / max(v_x * v_x, abs(k4_x)) < 1e-12
                and abs(mgfx - 1.0) < 1e-12
                and math.isfinite(cx)
                and 0.0 <= cx <= 1.0
            ):
                cubic_extreme_scale_ok = False

    # Regression: extreme-kurtosis rare-atom preservation on (1e-40, +-1e-59, 1e59)
    extreme_rare_atom_ok = True
    for v_e, m3_e, k4_e in (
        (1e-40, -1e-59, 1e59),
        (1e-40, +1e-59, 1e59),
    ):
        reg_e, diag_e = _k_m2gm_reg_components(v_e, m3_e, k4_e)
        eq_e = _k_m2gm_eq_components(v_e, m3_e, k4_e)
        sv_e = _k_m2gm_svshift_components(v_e, m3_e, k4_e)
        if m3_e < 0.0:
            if diag_e['mu2'] + mp.mpf('0.5') * diag_e['v2'] > mp.mpf('0.5') * mp.mpf(v_e):
                extreme_rare_atom_ok = False
        else:
            ub_e = mp.mpf(m3_e) * (mp.mpf(3) / mp.mpf(v_e) + 1 / mp.sqrt(mp.mpf(k4_e)))
            if not (0 < diag_e['mu2'] <= ub_e):
                extreme_rare_atom_ok = False
        for comps_e in (reg_e, eq_e, sv_e):
            if len(comps_e) != 2:
                extreme_rare_atom_ok = False
                continue
            for w_e, mu_e, vv_e in comps_e:
                if not (
                    _is_finite_num(w_e)
                    and _is_finite_num(mu_e)
                    and _is_finite_num(vv_e)
                    and w_e > 0
                    and vv_e >= 0
                ):
                    extreme_rare_atom_ok = False
            ve, m3r_e, k4r_e, mgfe = _k_mixture_moments(comps_e)
            ce = _k_mix_call_scalar(1.0, comps_e)
            if not (
                abs(ve - v_e) / v_e < 1e-12
                and abs(m3r_e - m3_e) / abs(m3_e) < 1e-12
                and abs(k4r_e - k4_e) / abs(k4_e) < 1e-12
                and abs(mgfe - 1.0) < 1e-12
                and math.isfinite(ce)
                and 0.0 <= ce <= 1.0
            ):
                extreme_rare_atom_ok = False

    # Regression: cancellation-free ATM calls at v = 1e-16, 1e-200, 1e-300 and 2-comp tiny v1
    tiny_v_atm_ok = True
    for v_t in (1e-16, 1e-200, 1e-300):
        bs_t = _k_bs_call_scalar(1.0, v_t)
        mix_t = _k_mix_call_scalar(1.0, _k_m2gm_reg_components(v_t, 0.0, 0.0)[0])
        with mp.workdps(80):
            exact_t = float(mp.erf(mp.sqrt(mp.mpf(v_t)) / (2 * mp.sqrt(2))))
        if not (
            bs_t > 0.0
            and mix_t > 0.0
            and abs(bs_t - exact_t) / exact_t < 1e-12
            and abs(mix_t - exact_t) / exact_t < 1e-12
            and abs(mix_t - bs_t) / bs_t < 1e-12
        ):
            tiny_v_atm_ok = False
    # Two-component mixtures with tiny component variance v_1 = 1e-200
    mix_tiny_2c_a = [(0.25, 0.0, 1e-200), (0.75, 0.0, 1e-250)]
    call_2c_a = _k_mix_call_scalar(1.0, mix_tiny_2c_a)
    with mp.workdps(350):
        exact_2c_a = float(
            mp.mpf('0.25') * mp.erf(mp.sqrt(mp.mpf('1e-200')) / (2 * mp.sqrt(2)))
            + mp.mpf('0.75') * mp.erf(mp.sqrt(mp.mpf('1e-250')) / (2 * mp.sqrt(2)))
        )
    if not (call_2c_a > 0.0 and abs(call_2c_a - exact_2c_a) / exact_2c_a < 1e-12):
        tiny_v_atm_ok = False
    mix_tiny_2c_b = [(0.5, 0.0, 1e-200), (0.5, -0.02, 0.04)]
    call_2c_b = _k_mix_call_scalar(1.0, mix_tiny_2c_b)
    exact_2c_b = 0.5 * _k_bs_call_scalar(1.0, 1e-200) + 0.5 * _k_bs_call_scalar(1.0, 0.04)
    if not (call_2c_b > 0.0 and abs(call_2c_b - exact_2c_b) / exact_2c_b < 1e-12):
        tiny_v_atm_ok = False
    # Verify nonfinite zero-weight atoms are rejected rather than silently dropped
    nonfinite_atom_rejected = False
    try:
        _k_mix_call_scalar(1.0, [(1.0, 0.0, 1e-40), (0.0, float('-inf'), float('nan'))])
    except ValueError:
        nonfinite_atom_rejected = True
    if not nonfinite_atom_rejected:
        extreme_rare_atom_ok = False

    # Regression: _k_count_arb_violations rejects NaN/Inf prices
    arb_nan_guard_ok = (
        _k_count_arb_violations([0.8, 1.0, 1.2], [0.2, float('nan'), 0.05]) > 0
        and _k_count_arb_violations([0.8, 1.0, 1.2], [0.2, float('inf'), 0.05]) > 0
    )

    # Regression: exact binary64 SVShift feasibility boundary and both neighboring sides
    v_b = 1.0
    m3_b = 189.0 / 512.0
    k4_b = 11905.0 / 4096.0
    sv_bdry_comps = _k_m2gm_svshift_components(v_b, m3_b, k4_b)
    sv_bdry_call = _k_mix_call_scalar(1.0, sv_bdry_comps)
    sv_bdry_v, sv_bdry_m3, sv_bdry_k4, sv_bdry_mgf = _k_mixture_moments(sv_bdry_comps)
    with mp.workdps(80):
        half_mp = mp.mpf('0.5')
        exact_bdry_call = float(
            _k_mp_eval_mixture(
                [
                    (half_mp, mp.mpf('-0.125'), mp.mpf(0)),
                    (half_mp, mp.mpf('0.125'), mp.mpf(63) / mp.mpf(32)),
                ],
                [mp.mpf(1)],
            )[4][0]
        )
    sv_in_comps = _k_m2gm_svshift_components(v_b, math.nextafter(m3_b, 0.0), k4_b)
    sv_in_call = _k_mix_call_scalar(1.0, sv_in_comps)
    sv_out_comps = _k_m2gm_svshift_components(v_b, math.nextafter(m3_b, 1.0), k4_b)
    sv_out_call = _k_mix_call_scalar(1.0, sv_out_comps)
    svshift_exact_boundary_ok = (
        abs(float(sv_bdry_comps[0][0]) - 0.5) < 1e-14
        and abs(float(sv_bdry_comps[1][0]) - 0.5) < 1e-14
        and abs(float(sv_bdry_comps[0][1]) - (-0.125)) < 1e-14
        and abs(float(sv_bdry_comps[1][1]) - 0.125) < 1e-14
        and abs(float(sv_bdry_comps[0][2])) < 1e-14
        and abs(float(sv_bdry_comps[1][2]) - (63.0 / 32.0)) < 1e-14
        and abs(sv_bdry_call - exact_bdry_call) < 1e-12
        and abs(sv_bdry_v - v_b) < 1e-13
        and abs(sv_bdry_m3 - m3_b) < 1e-13
        and abs(sv_bdry_k4 - k4_b) < 1e-13
        and abs(sv_bdry_mgf - 1.0) < 1e-13
        and abs(float(sv_in_comps[0][0]) - 0.5) < 1e-14
        and abs(sv_in_call - exact_bdry_call) < 1e-10
        and abs(float(sv_out_comps[0][0]) - 0.5) > 0.1
        and abs(sv_out_call - 0.701789181212334) < 1e-9
    )

    # Regression: _k_solve_depressed_cubic_pos without floor or subnormal q_s loss
    cubic_tiny_representable_ok = True
    for a_c, b_c, rhs_c in (
        (1.0, 1.0, 2.0 ** -1010),
        (1.0, 10.0, 1e-305),
        (1.0, 1.0, 1e-100),
        (1.0, 1e120, 1e-142),
    ):
        u_c = _k_solve_depressed_cubic_pos(a_c, b_c, rhs_c)
        with mp.workdps(80):
            um = mp.mpf(u_c)
            rel_res = abs((mp.mpf(a_c) * (um ** 3) + mp.mpf(b_c) * um) - mp.mpf(rhs_c)) / mp.mpf(rhs_c)
        if not (math.isfinite(u_c) and u_c > 0.0 and rel_res < mp.mpf('1e-14')):
            cubic_tiny_representable_ok = False

    # Regression: exact binary64 symmetric (m3 == 0) SVShift vs Jump boundary
    v_sym = 0.1
    k4_sym_hi = 0.030000000000000006  # exact Fraction(k4) > 3 * Fraction(v)^2 -> Jump
    k4_sym_lo = math.nextafter(k4_sym_hi, 0.0)  # exact Fraction(k4) < 3 * Fraction(v)^2 -> equal-weight SVShift
    sym_hi_comps = _k_m2gm_svshift_components(v_sym, 0.0, k4_sym_hi)
    sym_hi_mp = _mp_m2gm_svshift_components(v_sym, 0.0, k4_sym_hi)
    sym_hi_call = _k_mix_call_scalar(1.0, sym_hi_comps)
    sym_lo_comps = _k_m2gm_svshift_components(v_sym, 0.0, k4_sym_lo)
    sym_lo_mp = _mp_m2gm_svshift_components(v_sym, 0.0, k4_sym_lo)
    sym_lo_call = _k_mix_call_scalar(1.0, sym_lo_comps)
    with mp.workdps(105):
        v_sq = mp.mpf(v_sym) ** 2
        k4_hi_m = mp.mpf(k4_sym_hi)
        denom_hi = 3 * v_sq + 2 * k4_hi_m
        p_hi_ref = (3 * v_sq) / denom_hi
        q_hi_ref = (2 * k4_hi_m) / denom_hi
        delta_hi = denom_hi / (3 * mp.sqrt(2) * mp.mpf(v_sym))
        call_hi_ref = float(
            _k_mp_eval_mixture(
                [
                    (q_hi_ref, mp.mpf(0), max(mp.mpf(v_sym) - p_hi_ref * delta_hi, mp.mpf(0))),
                    (p_hi_ref, mp.mpf(0), mp.mpf(v_sym) + q_hi_ref * delta_hi),
                ],
                [mp.mpf(1)],
            )[4][0]
        )
        k4_lo_m = mp.mpf(k4_sym_lo)
        delta_lo = mp.sqrt(4 * k4_lo_m / 3)
        half_m = mp.mpf('0.5')
        call_lo_ref = float(
            _k_mp_eval_mixture(
                [
                    (half_m, mp.mpf(0), max(mp.mpf(v_sym) - half_m * delta_lo, mp.mpf(0))),
                    (half_m, mp.mpf(0), mp.mpf(v_sym) + half_m * delta_lo),
                ],
                [mp.mpf(1)],
            )[4][0]
        )
    svshift_sym_exact_boundary_ok = (
        abs(float(sym_hi_comps[1][0]) - float(p_hi_ref)) < 1e-14
        and abs(float(sym_hi_comps[0][0]) - float(q_hi_ref)) < 1e-14
        and abs(float(sym_hi_mp[1][0]) - float(p_hi_ref)) < 1e-14
        and abs(sym_hi_call - call_hi_ref) < 1e-12
        and abs(sym_hi_call - 0.1133285286274386) < 1e-12
        and abs(float(sym_lo_comps[0][0]) - 0.5) < 1e-14
        and abs(float(sym_lo_comps[1][0]) - 0.5) < 1e-14
        and abs(float(sym_lo_mp[0][0]) - 0.5) < 1e-14
        and abs(sym_lo_call - call_lo_ref) < 1e-12
        and abs(sym_lo_call - 0.10369701760302522) < 1e-12
    )

    # Regression: cancellation-free BS and Gaussian-collapse calls just off ATM at v = 1e-32
    bs_tiny_v_off_atm_ok = True
    v_off = 1e-32
    for k_off in (math.nextafter(1.0, math.inf), math.nextafter(1.0, 0.0)):
        bs_off = _k_bs_call_scalar(k_off, v_off)
        with mp.workdps(105):
            km = mp.mpf(k_off)
            exact_off = float(
                _mp_gauss_call_component(
                    mp.mpf(1), mp.mpf(1), mp.mpf(0), mp.mpf(v_off), km, mp.log(km)
                )
            )
        if not (bs_off > 0.0 and exact_off > 0.0 and abs(bs_off - exact_off) / exact_off < 1e-12):
            bs_tiny_v_off_atm_ok = False
        for comps_off in (
            _k_m2gm_reg_components(v_off, 0.0, 0.0)[0],
            _k_m2gm_eq_components(v_off, 0.0, 0.0),
            _k_m2gm_svshift_components(v_off, 0.0, 0.0),
        ):
            mix_off = _k_mix_call_scalar(k_off, comps_off)
            if not (
                mix_off > 0.0
                and abs(mix_off - exact_off) / exact_off < 1e-12
                and abs(mix_off - bs_off) / bs_off < 1e-12
            ):
                bs_tiny_v_off_atm_ok = False

    # Regression: cancellation-free MGF and atom-splitting invariance at large variance
    mgf_large_v_split_ok = True
    for v_big in (1e18, 1e16):
        ref_v, ref_m3, ref_k4, ref_mgf = _k_mixture_moments([(1.0, 0.0, v_big)])
        if not (
            abs(ref_v - v_big) <= 1e-14 * v_big
            and ref_m3 == 0.0
            and ref_k4 == 0.0
            and ref_mgf == 1.0
        ):
            mgf_large_v_split_ok = False
        for split_comps in (
            _k_m2gm_reg_components(v_big, 0.0, 0.0)[0],
            _k_m2gm_eq_components(v_big, 0.0, 0.0),
            _k_m2gm_svshift_components(v_big, 0.0, 0.0),
            [(0.25, 0.0, v_big)] * 4,
        ):
            sv, sm3, sk4, smgf = _k_mixture_moments(split_comps)
            if not (
                abs(sv - ref_v) <= 1e-14 * v_big
                and abs(sm3 - ref_m3) <= 1e-14 * (v_big ** 1.5)
                and abs(sk4 - ref_k4) <= 1e-14 * (v_big * v_big)
                and abs(smgf - 1.0) < 1e-15
            ):
                mgf_large_v_split_ok = False
    for base_mix, split_mix in (
        (
            [(0.3, -10.0, 1e16), (0.7, 30.0, 1e16)],
            [(0.1, -10.0, 1e16), (0.2, -10.0, 1e16), (0.2, 30.0, 1e16), (0.5, 30.0, 1e16)],
        ),
        (
            [(0.3, -0.5, 0.2), (0.7, 0.25, 0.8)],
            [(0.12, -0.5, 0.2), (0.18, -0.5, 0.2), (0.25, 0.25, 0.8), (0.45, 0.25, 0.8)],
        ),
    ):
        bv, bm3, bk4, bmgf = _k_mixture_moments(base_mix)
        sv, sm3, sk4, smgf = _k_mixture_moments(split_mix)
        if not (
            abs(sv - bv) <= 1e-13 * max(1.0, abs(bv))
            and abs(sm3 - bm3) <= 1e-13 * max(1.0, abs(bm3), bv ** 1.5)
            and abs(sk4 - bk4) <= 1e-13 * max(1.0, abs(bk4), bv * bv)
            and abs(bmgf - 1.0) < 1e-14
            and abs(smgf - 1.0) < 1e-14
        ):
            mgf_large_v_split_ok = False

    # Regression: _k_solve_depressed_cubic_pos pre-ratio subnormal dispatch on original (a, b, rhs)
    cubic_pre_ratio_subnormal_ok = True
    for a_c, b_c, rhs_c in (
        (6.0, 3e-158, 2.0 ** -1071),
        (1e308, 1e148, 3e-16),
        (1e200, 1e40, 1e-120),
    ):
        u_c = _k_solve_depressed_cubic_pos(a_c, b_c, rhs_c)
        with mp.workdps(80):
            um = mp.mpf(u_c)
            rel_res = abs((mp.mpf(a_c) * (um ** 3) + mp.mpf(b_c) * um) - mp.mpf(rhs_c)) / mp.mpf(rhs_c)
        if not (math.isfinite(u_c) and u_c > 0.0 and rel_res < mp.mpf('1e-14')):
            cubic_pre_ratio_subnormal_ok = False

    # Regression: exact rational Hamburger-boundary and projection two-atom collapse
    boundary_two_atom_ok = True
    def _check_two_atom(v_t: float, m3_t: float, k4_t: float, k_above_exact: float | None = None) -> bool:
        all_ops = (
            _k_m2gm_reg_components(v_t, m3_t, k4_t)[0],
            _k_m2gm_eq_components(v_t, m3_t, k4_t),
            _k_m2gm_svshift_components(v_t, m3_t, k4_t),
        )
        for comps_b in all_ops:
            if len(comps_b) != 2 or comps_b[0][2] != 0 or comps_b[1][2] != 0:
                return False
            c_b, shifted_b = _k_mix_martingale_shift(comps_b)
            with mp.workdps(80):
                atoms = sorted(
                    (mp.exp(lf), w) for w, _, lf, _ in shifted_b
                )
                lo_a, w_lo = atoms[0]
                hi_a, w_hi = atoms[1]
                k_hi_above = float(hi_a)
                while mp.mpf(k_hi_above) <= hi_a:
                    k_hi_above = math.nextafter(k_hi_above, math.inf)
                k_hi_below = math.nextafter(k_hi_above, 0.0)
                k_lo_below = float(lo_a)
                while mp.mpf(k_lo_below) >= lo_a:
                    k_lo_below = math.nextafter(k_lo_below, 0.0)
                k_lo_above = math.nextafter(k_lo_below, math.inf)
                if _k_mix_call_scalar(k_hi_above, comps_b) != 0.0:
                    return False
                if k_above_exact is not None and _k_mix_call_scalar(k_above_exact, comps_b) != 0.0:
                    return False
                c_hi_b = _k_mix_call_scalar(k_hi_below, comps_b)
                exp_hi_b = float(w_hi * (hi_a - mp.mpf(k_hi_below)))
                if not (c_hi_b > 0.0 and abs(c_hi_b - exp_hi_b) <= 1e-12 * max(exp_hi_b, 1e-30)):
                    return False
                c_lo_b = _k_mix_call_scalar(k_lo_below, comps_b)
                exp_lo_b = float(mp.mpf(1) - mp.mpf(k_lo_below))
                if abs(c_lo_b - exp_lo_b) > 1e-13:
                    return False
                c_lo_a = _k_mix_call_scalar(k_lo_above, comps_b)
                exp_lo_a = float(w_hi * (hi_a - mp.mpf(k_lo_above)))
                if abs(c_lo_a - exp_lo_a) > 1e-13 * max(1.0, exp_lo_a):
                    return False
        return True

    for v_b, m3_b, k4_b, k_ref in (
        (1.0, 1.0, -1.25, 2.8270085949805863),
        (1.0, 1.0, -1.0, 2.8270085949805863),
        (1.0, -1.0, -1.25, None),
        (0.25, 0.0, -0.125, None),
        (0.25, 0.0, -0.2, None),
        (2.0 ** -14, -3.0 * (2.0 ** -21), 7.0 * (2.0 ** -28), None),
        (2.0 ** -14, 0.0, -2.0 * (2.0 ** -28), None),
        (2.0 ** -4, 3.0 * (2.0 ** -6), 7.0 * (2.0 ** -8), None),
    ):
        if not _check_two_atom(v_b, m3_b, k4_b, k_ref):
            boundary_two_atom_ok = False
    # Check all 14 empirical inadmissible CSV rows (including TSLA 2022-12-14 156 DTE)
    csv_bdy_path = Path(__file__).resolve().parent / 'data' / 'real_market_cone_chains.csv'
    inadm_checked = 0
    with csv_bdy_path.open(newline='', encoding='utf-8') as fh_bdy:
        for row_b in csv.DictReader(fh_bdy):
            v_r = float(row_b['v'])
            s_r = float(row_b['skew'])
            ek_r = float(row_b['ekurt'])
            if ek_r < s_r * s_r - 2.0:
                inadm_checked += 1
                k_tsla = 1.3782983740474286 if (
                    row_b['date'] == '2022-12-14' and row_b['symbol'] == 'TSLA' and row_b['dte'] == '156'
                ) else None
                if not _check_two_atom(v_r, s_r * (v_r ** 1.5), ek_r * v_r * v_r, k_tsla):
                    boundary_two_atom_ok = False
    if inadm_checked != 14:
        boundary_two_atom_ok = False
    # Strictly interior point 1 ULP inside Hamburger boundary retains positive variances
    k4_int_1ulp = math.nextafter(-1.0, 0.0)
    if _on_hamburger_boundary_exact(1.0, 1.0, k4_int_1ulp):
        boundary_two_atom_ok = False
    int_comps = _k_m2gm_reg_components(1.0, 1.0, k4_int_1ulp)[0]
    if not (float(int_comps[0][2]) > 0.0 and float(int_comps[1][2]) > 0.0):
        boundary_two_atom_ok = False

    # Strict-interior 1-ULP near-boundary positive-variance and call-price preservation
    strict_interior_near_boundary_ok = True
    for m3_nb, k4_bdy in (
        (0.25, -1.9375),
        (-0.25, -1.9375),
        (0.125, -1.984375),
        (0.0625, -1.99609375),
    ):
        k4_nb = math.nextafter(k4_bdy, 0.0)
        if _on_hamburger_boundary_exact(1.0, m3_nb, k4_nb):
            strict_interior_near_boundary_ok = False
        reg_nb = _k_m2gm_reg_components(1.0, m3_nb, k4_nb)[0]
        eq_nb = _k_m2gm_eq_components(1.0, m3_nb, k4_nb)
        sv_nb = _k_m2gm_svshift_components(1.0, m3_nb, k4_nb)
        for cs_nb in (reg_nb, eq_nb, sv_nb):
            if not (len(cs_nb) == 2 and float(cs_nb[0][2]) > 0.0 and float(cs_nb[1][2]) > 0.0):
                strict_interior_near_boundary_ok = False
            vr_nb, m3r_nb, k4r_nb, mgf_nb = _k_mixture_moments(cs_nb)
            if not (
                abs(vr_nb - 1.0) < 1e-13
                and abs(m3r_nb - m3_nb) < 1e-13
                and abs(k4r_nb - k4_nb) < 1e-13
                and abs(mgf_nb - 1.0) < 1e-13
            ):
                strict_interior_near_boundary_ok = False
        if m3_nb == 0.25:
            v1_nb, v2_nb = float(reg_nb[0][2]), float(reg_nb[1][2])
            c_nb = _k_mix_call_scalar(1.9498166547283673, reg_nb)
            if (
                abs(v1_nb - 4.25945471230870e-17) / 4.25945471230870e-17 > 1e-11
                or abs(v2_nb - 7.01357907619289e-17) / 7.01357907619289e-17 > 1e-11
                or abs(c_nb - 2.85318928282783e-9) / 2.85318928282783e-9 > 1e-10
            ):
                strict_interior_near_boundary_ok = False

    # Cancellation-free centered fourth-cumulant diagnostic on tiny k4 (1e-100..1e-300)
    # and tiny standardized excess kurtosis across scales (1e11, 2^-101, 1e-4, 0.04, 2^-1074)
    tiny_k4_moment_diag_ok = True
    for k4_t in (1e-100, 1e-200, 1e-300):
        cs_t = _k_m2gm_reg_components(1.0, 0.0, k4_t)[0]
        vr_t, m3r_t, k4r_t, mgf_t = _k_mixture_moments(cs_t)
        if not (
            abs(vr_t - 1.0) < 1e-14
            and abs(m3r_t) == 0.0
            and abs(k4r_t - k4_t) / k4_t < 1e-12
            and abs(mgf_t - 1.0) < 1e-14
        ):
            tiny_k4_moment_diag_ok = False
    with mp.workdps(520):
        for v_std, ek_std in (
            (1e11, 1e-300),
            (2.0 ** -101, 1e-300),
            (1e-4, 1e-318),
            (0.04, 1e-300),
            (float.fromhex('0x0.0000000000001p-1022'), float.fromhex('0x0.0000000000001p-1022')),
        ):
            cs_std, _ = _k_m2gm_reg_components_std(v_std, 0.0, ek_std)
            v_bar_s = sum(mp.mpf(w) * mp.mpf(vv) for w, _, vv in cs_std)
            k4_centered = 3 * sum(
                mp.mpf(w) * ((mp.mpf(vv) - v_bar_s) ** 2) for w, _, vv in cs_std
            )
            k4_target = mp.mpf(ek_std) * (mp.mpf(v_std) ** 2)
            if not (
                k4_centered > 0
                and abs(v_bar_s - mp.mpf(v_std)) / mp.mpf(v_std) < mp.mpf('1e-14')
                and abs(k4_centered - k4_target) / k4_target < mp.mpf('1e-12')
            ):
                tiny_k4_moment_diag_ok = False

    # Tiny-scale relative-accuracy regression: exact symmetric outside-cone
    # counterexample (2^-800, 0, -2^-1074), asymmetric projected two-atom inputs
    # down to v = 2^-1000, and tiny-v interior M2GM-Reg/SVShift/Jump calls
    # verified against an independent 500-digit oracle (rel < 1e-14).
    tiny_scale_rel_ok = True

    def _oracle_500_call(
        comps_o: list[tuple[float | mp.mpf, float | mp.mpf, float | mp.mpf]],
        k_o: float,
    ) -> float:
        with mp.workdps(500):
            act_o = [(mp.mpf(w), mp.mpf(mu), mp.mpf(vv)) for w, mu, vv in comps_o if w > 0]
            mgf_o = sum(w * mp.exp(mu + vv / 2) for w, mu, vv in act_o)
            c_o = -mp.log(mgf_o)
            km_o = mp.mpf(k_o)
            lk_o = mp.log(km_o)
            tot_o = mp.mpf(0)
            for w_o, mu_o, vv_o in act_o:
                ms_o = mu_o + c_o
                if vv_o == 0:
                    tot_o += w_o * max(mp.exp(ms_o) - km_o, mp.mpf(0))
                else:
                    s_o = mp.sqrt(vv_o)
                    d1_o = (ms_o + vv_o - lk_o) / s_o
                    d2_o = d1_o - s_o
                    tot_o += w_o * (mp.exp(ms_o + vv_o / 2) * mp.ncdf(d1_o) - km_o * mp.ncdf(d2_o))
            return float(tot_o)

    with mp.workdps(500):
        exact_sym_2m800 = float(mp.mpf('0.5') * mp.tanh(mp.power(2, -400)))
    for fn_ts in (
        lambda a, b, c: _k_m2gm_reg_components(a, b, c)[0],
        _k_m2gm_svshift_components,
        _k_m2gm_eq_components,
    ):
        c_sym_ts = _k_mix_call_scalar(1.0, fn_ts(2.0 ** -800, 0.0, -(2.0 ** -1074)))
        if not (
            math.isfinite(c_sym_ts)
            and c_sym_ts > 0.0
            and abs(c_sym_ts - exact_sym_2m800) / exact_sym_2m800 < 1e-14
        ):
            tiny_scale_rel_ok = False

    for v_ts, m3_ts, k4_ts in (
        (2.0 ** -600, -(2.0 ** -901), -(2.0 ** -1074)),
        (2.0 ** -600, +(2.0 ** -901), -(2.0 ** -1074)),
        (2.0 ** -800, -(2.0 ** -1074), -(2.0 ** -1074)),
        (2.0 ** -1000, 0.0, -(2.0 ** -1074)),
        (2.0 ** -1000, -(2.0 ** -1074), -(2.0 ** -1074)),
        (2.0 ** -1000, +(2.0 ** -1074), -(2.0 ** -1074)),
        (2.0 ** -200, -(2.0 ** -301), 2.0 ** -399),
        (2.0 ** -500, -(2.0 ** -751), 2.0 ** -999),
        (2.0 ** -500, +(2.0 ** -751), 2.0 ** -999),
        (2.0 ** -500, 0.0, -(2.0 ** -1001)),
        (2.0 ** -1000, 0.0, 2.0 ** -1074),
    ):
        for fn_ts in (
            lambda a, b, c: _k_m2gm_reg_components(a, b, c)[0],
            _k_m2gm_svshift_components,
            _k_m2gm_eq_components,
        ):
            cs_ts = fn_ts(v_ts, m3_ts, k4_ts)
            for k_ts in (1.0, 1.0 - 2.0 ** -52, 1.0 + 2.0 ** -52):
                got_ts = _k_mix_call_scalar(k_ts, cs_ts)
                ref_ts = _oracle_500_call(cs_ts, k_ts)
                if ref_ts > 1e-300 and (
                    not math.isfinite(got_ts)
                    or abs(got_ts - ref_ts) / ref_ts >= 1e-14
                ):
                    tiny_scale_rel_ok = False

    # Regression 22: Gaussian/BS tail-term accuracy and strike monotonicity across the
    # binary64 Phi(d2) underflow transition (e.g. v=16, k=exp(146) and adjacent extreme strikes).
    gauss_tail_monotonicity_ok = True
    k_tail_146 = math.exp(146.0)
    k_mono_1 = 2.233510867696503e63
    k_mono_2 = 2.2335108676965666e63
    with mp.workdps(150):
        def _oracle_bs_150(kv: float, vv: float) -> float:
            km = mp.mpf(kv)
            vm = mp.mpf(vv)
            sm = mp.sqrt(vm)
            lkm = mp.log(km)
            d1m = (-lkm + vm / 2) / sm
            d2m = (-lkm - vm / 2) / sm
            is2 = 1 / mp.sqrt(2)
            return float((mp.erfc(-d1m * is2) - km * mp.erfc(-d2m * is2)) / 2)

        ref_146 = _oracle_bs_150(k_tail_146, 16.0)
        ref_m1 = _oracle_bs_150(k_mono_1, 16.0)
        ref_m2 = _oracle_bs_150(k_mono_2, 16.0)
    c_bs_146 = _k_bs_call_scalar(k_tail_146, 16.0)
    c_reg_146 = _k_mix_call_scalar(k_tail_146, _k_m2gm_reg_components(16.0, 0.0, 0.0)[0])
    c_jmn_146 = _k_corrado_su_jmn_scalar(k_tail_146, 16.0, 0.0, 0.0)
    for got_146 in (c_bs_146, c_reg_146, c_jmn_146):
        if not (math.isfinite(got_146) and got_146 > 0.0 and abs(got_146 - ref_146) / ref_146 < 1e-14):
            gauss_tail_monotonicity_ok = False
    c_m1 = _k_bs_call_scalar(k_mono_1, 16.0)
    c_m2 = _k_bs_call_scalar(k_mono_2, 16.0)
    if not (
        c_m1 > c_m2 > 0.0
        and abs(c_m1 - ref_m1) / ref_m1 < 1e-14
        and abs(c_m2 - ref_m2) / ref_m2 < 1e-14
    ):
        gauss_tail_monotonicity_ok = False
    # Check strict monotonicity across the full d2 underflow transition band.
    tail_ks = [math.exp(120.0 + 2.0 * i) for i in range(18)]
    tail_bs = [_k_bs_call_scalar(kv, 16.0) for kv in tail_ks]
    tail_reg = [_k_mix_call_scalar(kv, _k_m2gm_reg_components(16.0, -4.0, 64.0)[0]) for kv in tail_ks]
    for seq in (tail_bs, tail_reg):
        if any(not math.isfinite(x) or x < 0.0 for x in seq):
            gauss_tail_monotonicity_ok = False
        for i_s in range(len(seq) - 1):
            if seq[i_s + 1] > seq[i_s] or (seq[i_s] > 0.0 and seq[i_s + 1] >= seq[i_s]):
                gauss_tail_monotonicity_ok = False

    jump_drift_max_err = 0.0
    for gamma_probe in (1e-9, 5e-16):
        jc_d = _k_m2gm_eq_components(0.04, gamma_probe * (0.04 ** 1.5), 0.016)
        _, _, _, mgf_d = _k_mixture_moments(jc_d)
        jump_drift_max_err = max(jump_drift_max_err, abs(mgf_d - 1.0))

    max_gauss_err = 0.0
    for v in (0.04, 0.25, 1.0):
        c_bs = [_k_bs_call_scalar(k, v) for k in k_grid]
        for comps in (
            _k_m2gm_reg_components(v, 0.0, 0.0)[0],
            _k_m2gm_svshift_components(v, 0.0, 0.0),
            _k_m2gm_eq_components(v, 0.0, 0.0),
        ):
            c_m = [_k_mix_call_scalar(k, comps) for k in k_grid]
            max_gauss_err = max(
                max_gauss_err, max(abs(a - b) for a, b in zip(c_m, c_bs))
            )

    max_sv_err = 0.0
    for v_sv, eta in ((0.04, 0.2), (0.25, 0.6), (1.0, 0.8)):
        sv_c = [
            (0.5, -0.5 * v_sv * (1.0 - eta), v_sv * (1.0 - eta)),
            (0.5, -0.5 * v_sv * (1.0 + eta), v_sv * (1.0 + eta)),
        ]
        vr, m3r, k4r, _ = _k_mixture_moments(sv_c)
        rec_c = _k_m2gm_svshift_components(vr, m3r, k4r)
        max_sv_err = max(
            max_sv_err,
            max(
                abs(_k_mix_call_scalar(k, rec_c) - _k_mix_call_scalar(k, sv_c))
                for k in k_grid
            ),
        )

    max_jump_err = 0.0
    for v0, p, jmp in ((0.04, 0.05, -0.5), (0.25, 0.12, -0.3), (1.0, 0.2, -0.1)):
        jc = [(1.0 - p, 0.0, v0), (p, jmp, v0)]
        vr, m3r, k4r, _ = _k_mixture_moments(jc)
        rec_c = _k_m2gm_eq_components(vr, m3r, k4r)
        max_jump_err = max(
            max_jump_err,
            max(
                abs(_k_mix_call_scalar(k, rec_c) - _k_mix_call_scalar(k, jc))
                for k in k_grid
            ),
        )

    v_p = 0.04
    k4_p = 10.0 * v_p * v_p
    m3_pos = 1e-6 * (v_p ** 1.5)
    m3_neg = -1e-6 * (v_p ** 1.5)
    c_reg_pos = _k_mix_call_scalar(1.0, _k_m2gm_reg_components(v_p, m3_pos, k4_p)[0])
    c_reg_zero = _k_mix_call_scalar(1.0, _k_m2gm_reg_components(v_p, 0.0, k4_p)[0])
    c_reg_neg = _k_mix_call_scalar(1.0, _k_m2gm_reg_components(v_p, m3_neg, k4_p)[0])
    c_eq_pos = _k_mix_call_scalar(1.0, _k_m2gm_eq_components(v_p, m3_pos, k4_p))
    c_bs_p = _k_bs_call_scalar(1.0, v_p)

    return {
        'n_edge_cases': len(edge_cases),
        'max_v_err': max_v_err,
        'max_m3_err': max_m3_err,
        'max_k4_err': max_k4_err,
        'max_mgf_err': max_mgf_err,
        'max_gauss_err': max_gauss_err,
        'max_sv_err': max_sv_err,
        'max_jump_err': max_jump_err,
        'total_arb': total_arb,
        'neg_bound_violations': neg_bound_violations,
        'pos_bound_violations': pos_bound_violations,
        'cutoff_max_bisect_diff': cutoff_max_bisect_diff,
        'cutoff_neg_5e16_call': cutoff_neg_5e16_call,
        'cutoff_pos_5e16_mu2': cutoff_pos_5e16_mu2,
        'cutoff_pos_5e16_ub': cutoff_pos_5e16_ub,
        'sym_tiny_ok': sym_tiny_ok,
        'gauss_tiny_ok': gauss_tiny_ok,
        'gauss_tiny_atm': gauss_tiny_bs,
        'jump_rare_ok': jump_rare_ok,
        'jump_rare_call': jump_rare_call,
        'reg_rare_neg_ok': reg_rare_neg_ok,
        'reg_rare_neg_call': reg_rare_neg_call,
        'reg_rare_pos_ok': reg_rare_pos_ok,
        'reg_rare_pos_call': reg_rare_pos_call,
        'eq_skew_preserve_ok': eq_skew_preserve_ok,
        'cubic_extreme_scale_ok': cubic_extreme_scale_ok,
        'extreme_rare_atom_ok': extreme_rare_atom_ok,
        'tiny_v_atm_ok': tiny_v_atm_ok,
        'arb_nan_guard_ok': arb_nan_guard_ok,
        'svshift_exact_boundary_ok': svshift_exact_boundary_ok,
        'cubic_tiny_representable_ok': cubic_tiny_representable_ok,
        'svshift_sym_exact_boundary_ok': svshift_sym_exact_boundary_ok,
        'bs_tiny_v_off_atm_ok': bs_tiny_v_off_atm_ok,
        'mgf_large_v_split_ok': mgf_large_v_split_ok,
        'cubic_pre_ratio_subnormal_ok': cubic_pre_ratio_subnormal_ok,
        'boundary_two_atom_ok': boundary_two_atom_ok,
        'strict_interior_near_boundary_ok': strict_interior_near_boundary_ok,
        'tiny_k4_moment_diag_ok': tiny_k4_moment_diag_ok,
        'tiny_scale_rel_ok': tiny_scale_rel_ok,
        'gauss_tail_monotonicity_ok': gauss_tail_monotonicity_ok,
        'jump_drift_max_err': jump_drift_max_err,
        'probe_reg_pos': c_reg_pos,
        'probe_reg_zero': c_reg_zero,
        'probe_reg_neg': c_reg_neg,
        'probe_eq_pos': c_eq_pos,
        'probe_bs': c_bs_p,
    }


def _replay_multiscale_125_grid() -> dict[str, float | int]:
    """Replay the deterministic 125-draw multiScaleMeasure 61-strike grid live."""
    v_vals = [0.04 + 0.24 * i for i in range(5)]
    eta_vals = [0.20 + 0.15 * i for i in range(5)]
    j_vals = [-0.50 + 0.10 * i for i in range(5)]
    max_ratios: list[float] = []
    rmse_wins = 0
    maxr_wins = 0
    for v_ms in v_vals:
        for eta in eta_vals:
            for j_val in j_vals:
                comps_ms = [
                    (0.5, 0.0, v_ms),
                    (0.25, j_val, v_ms * (1.0 + eta)),
                    (0.25, -0.5 * j_val, v_ms * (1.0 - 0.5 * eta)),
                ]
                v_tot, m3_tot, k4_tot, _ = mixture_moments(comps_ms)
                s_tot = math.sqrt(v_tot)
                k_grid = [
                    math.exp(-3.5 * s_tot + (6.5 * s_tot) * idx / 60.0)
                    for idx in range(61)
                ]
                c_true = [mix_call_scalar(k, comps_ms) for k in k_grid]
                c_bs = [bs_call_scalar(k, v_tot) for k in k_grid]
                comps_reg = m2gm_reg_components(v_tot, m3_tot, k4_tot)[0]
                c_reg = [mix_call_scalar(k, comps_reg) for k in k_grid]
                err_bs = [abs(a - b) for a, b in zip(c_bs, c_true)]
                err_reg = [abs(a - b) for a, b in zip(c_reg, c_true)]
                sup_bs = max(err_bs)
                sup_reg = max(err_reg)
                ratio = sup_reg / sup_bs
                max_ratios.append(ratio)
                if ratio < 1.0:
                    maxr_wins += 1
                rmse_bs = math.sqrt(sum(e * e for e in err_bs) / len(err_bs))
                rmse_reg = math.sqrt(sum(e * e for e in err_reg) / len(err_reg))
                if rmse_reg < rmse_bs:
                    rmse_wins += 1
    max_ratios_sorted = sorted(max_ratios)
    n_tot = len(max_ratios_sorted)
    return {
        'n_instances': n_tot,
        'maxr_wins': maxr_wins,
        'maxr_losses': n_tot - maxr_wins,
        'maxr_win_pct': 100.0 * maxr_wins / n_tot,
        'rmse_wins': rmse_wins,
        'rmse_losses': n_tot - rmse_wins,
        'rmse_win_pct': 100.0 * rmse_wins / n_tot,
        'median_sup_ratio': max_ratios_sorted[n_tot // 2],
        'max_sup_ratio': max_ratios_sorted[-1],
    }


def analyze_cone_chains(csv_path: Path) -> dict[str, object]:
    """Partition all empirical option chains into 3 exact Hamburger categories.

    DOMAIN: exactly the deposited real_market_cone_chains.csv (SHA-256 pinned).
    """
    csv_path = _path_arg(csv_path, 'csv_path')
    _need(sha256_file(csv_path)
          == EXPECTED_DATA_SHA256['real_market_cone_chains.csv'],
          'csv_sha', str(csv_path), exc=IntegrityError)
    total = 0
    n_sv = 0
    n_cone_out = 0
    n_non_hamb = 0
    by_sym: dict[str, dict[str, int]] = {}
    rows: list[tuple[str, float, float, bool, bool]] = []
    with csv_path.open(newline='', encoding='utf-8') as fh:
        for r in csv.DictReader(fh):
            sym = r['symbol']
            s = float(r['skew'])
            ek = float(r['ekurt'])
            in_sv = r['in_svshift'] == 'True'
            in_hamb = ek >= s * s - 2.0
            rows.append((sym, s, ek, in_sv, in_hamb))
            total += 1
            rec = by_sym.setdefault(sym, {'total': 0, 'sv': 0, 'cone_out': 0, 'non_hamb': 0})
            rec['total'] += 1
            if in_sv:
                n_sv += 1
                rec['sv'] += 1
            elif in_hamb:
                n_cone_out += 1
                rec['cone_out'] += 1
            else:
                n_non_hamb += 1
                rec['non_hamb'] += 1
    return {
        'total': total,
        'n_sv': n_sv,
        'n_cone_out': n_cone_out,
        'n_non_hamb': n_non_hamb,
        'by_sym': by_sym,
        'rows': rows,
    }


def _inv_bs_iv(ks: list[float], prices: list[float], t_yr: float) -> list[float]:
    """Fail-closed inversion of forward-normalized call prices to annualized BS IV (%)."""
    if not (math.isfinite(t_yr) and t_yr > 0.0):
        raise ValueError(f'_inv_bs_iv requires finite t_yr > 0; got {t_yr!r}')
    out: list[float] = []
    for k_val, p_val in zip(ks, prices):
        if not (math.isfinite(k_val) and k_val > 0.0 and math.isfinite(p_val)):
            out.append(float('nan'))
            continue
        intr = max(1.0 - k_val, 0.0)
        lo, hi = 1e-9, 8.0
        f_lo = bs_call_scalar(k_val, lo)
        f_hi = bs_call_scalar(k_val, hi)
        if not (
            intr + 1e-9 < p_val < 1.0 - 1e-9
            and f_lo <= p_val <= f_hi
        ):
            out.append(float('nan'))
            continue
        best_v = lo if abs(f_lo - p_val) <= abs(f_hi - p_val) else hi
        best_res = min(abs(f_lo - p_val), abs(f_hi - p_val))
        for _ in range(48):
            mid = 0.5 * (lo + hi)
            f_mid = bs_call_scalar(k_val, mid)
            mid_res = abs(f_mid - p_val)
            if mid_res < best_res:
                best_v, best_res = mid, mid_res
            if f_mid < p_val:
                lo = mid
            else:
                hi = mid
        cand = 0.5 * (lo + hi)
        cand_res = abs(bs_call_scalar(k_val, cand) - p_val)
        v_sol = cand if cand_res < best_res else best_v
        if min(cand_res, best_res) > 1e-8:
            out.append(float('nan'))
            continue
        out.append(100.0 * math.sqrt(v_sol / t_yr))
    return out


def generate_figures(
    data_dir: Path,
    outdir: Path,
    rm: dict,
    sb: dict,
    cone_part: dict[str, object],
) -> list[str]:
    """Render four crisp publication-grade 300-DPI PNG figures.

    DOMAIN: data_dir holds the SHA-256-pinned deposited files; rm, sb and
    cone_part are exactly the objects loaded or derived from them; outdir is a
    str/Path that is not an existing non-directory.
    """
    data_dir = _path_arg(data_dir, 'data_dir', is_dir=True)
    for fname, expected in EXPECTED_DATA_SHA256.items():
        fpath = data_dir / fname
        _need(fpath.is_file() and sha256_file(fpath) == expected, 'data_sha',
              fname, exc=IntegrityError)
    _need(type(outdir) is str or isinstance(outdir, Path), 'outdir_type',
          type(outdir).__name__)
    outdir = Path(outdir)
    _need(_absent_or_dir(outdir), 'outdir_kind', val=str(outdir))
    _pinned_obj(rm, 'real_market_results.json', 'rm_data')
    _pinned_obj(sb, 'synthetic_benchmark_results.json', 'sb_data')
    _pinned_obj(cone_part, 'cone_part', 'cone_data')
    _ctx()
    # Every write target is checked before anything is written: the figures
    # are drawn into hidden .part files and moved into place only after all
    # four rendered, so a failure leaves no partial output behind.
    targets = [outdir / name for name in _FIGURE_NAMES]
    parts = {name: outdir / f'.{name}.part' for name in _FIGURE_NAMES}
    for target in targets:
        _need(_absent_or_file(target), 'outdir_target', val=str(target))
    for part in parts.values():
        _need(_absent(part), 'outdir_part', val=str(part))
    import matplotlib

    matplotlib.use('Agg')
    import matplotlib.pyplot as plt

    outdir.mkdir(parents=True, exist_ok=True)
    try:
        with matplotlib.rc_context(dict(_FIGURE_RC)):
            created = _render_figures(data_dir, parts, rm, sb, cone_part)
        for name, target in zip(_FIGURE_NAMES, targets):
            os.replace(parts[name], target)
    finally:
        plt.close('all')
        for part in parts.values():
            if part.is_file():
                part.unlink()
    return created


_FIGURE_NAMES = ('fig1_hero_cone.png', 'fig2_singularity_cure.png',
                 'fig3_real_market_smile.png', 'fig4_dominance_landscape.png')
_FIGURE_RC = MappingProxyType({
    'font.family': 'DejaVu Sans',
    'font.size': 9.5,
    'axes.titlesize': 10.5,
    'axes.titleweight': 'bold',
    'axes.labelsize': 9.5,
    'axes.edgecolor': '#334155',
    'axes.linewidth': 0.8,
    'xtick.labelsize': 8.5,
    'ytick.labelsize': 8.5,
    'legend.fontsize': 8.2,
    'figure.facecolor': 'white',
    'axes.facecolor': 'white',
})


def _absent(path: Path) -> bool:
    """True iff nothing (not even a dangling symlink) exists at path."""
    try:
        return not path.is_symlink() and not path.exists()
    except (OSError, ValueError):
        return False


def _absent_or_file(path: Path) -> bool:
    """True iff path does not exist or is a regular file (not a symlink)."""
    try:
        return _absent(path) or (not path.is_symlink() and path.is_file())
    except (OSError, ValueError):
        return False


def _absent_or_dir(path: Path) -> bool:
    """True iff path does not exist or is a directory."""
    try:
        return _absent(path) or path.is_dir()
    except (OSError, ValueError):
        return False


def _render_figures(data_dir: Path, parts: dict[str, Path], rm: dict,
                    sb: dict, cone_part: dict[str, object]) -> list[str]:
    """Draw the four figures into the PNG files parts[name]."""
    import matplotlib.pyplot as plt
    import numpy as np

    NAVY = '#1B365D'
    TEAL = '#0E7C7B'
    CORAL = '#C84B31'
    AMBER = '#D97706'
    SLATE = '#64748B'
    PURPLE = '#6D28D9'

    created: list[str] = []

    # Figure 1 (Hero): Hamburger 4-Moment Cone Geometry & 3-Category Partition
    rows = cone_part['rows']
    n_cone_chains = int(cone_part['total'])
    pct_in_all = 100.0 * int(cone_part['n_sv']) / n_cone_chains
    pct_cone_out_all = 100.0 * int(cone_part['n_cone_out']) / n_cone_chains
    n_non_hamb_all = int(cone_part['n_non_hamb'])
    pct_non_hamb_all = 100.0 * n_non_hamb_all / n_cone_chains

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.8, 3.8), gridspec_kw={'width_ratios': [1.34, 1.0]}
    )
    s_grid = np.linspace(-4.2, 2.2, 500)
    hamb = s_grid ** 2 - 2.0
    ax1.fill_between(
        s_grid, -3.6, hamb, color='#F1F5F9', hatch='///', edgecolor='#CBD5E1',
        linewidth=0.0, zorder=1
    )
    ax1.plot(
        s_grid, hamb, color=NAVY, linewidth=2.0,
        label=r'Hamburger cone ($\kappa_4/v^2 \geq \gamma_1^2 - 2$)', zorder=4
    )

    sv_max_gamma = 2.0 / math.sqrt(3.0)
    sv_s = np.linspace(-sv_max_gamma + 1e-4, sv_max_gamma - 1e-4, 401)
    sv_k_lo = []
    sv_k_hi = []
    for sv in sv_s:
        g = abs(float(sv))
        if g < 1e-6:
            sv_k_lo.append(-2.0)
            sv_k_hi.append(3.0)
        else:
            u0 = (g / 6.0) ** (2.0 / 3.0)

            def _f_sv(uu: float, gg: float = g) -> float:
                return uu + gg / (3.0 * math.sqrt(uu))

            lo_u, hi_u = 1e-12, u0
            for _ in range(52):
                mid = 0.5 * (lo_u + hi_u)
                if _f_sv(mid) > 1.0:
                    lo_u = mid
                else:
                    hi_u = mid
            u_min = hi_u
            lo_u, hi_u = u0, 1.0
            for _ in range(52):
                mid = 0.5 * (lo_u + hi_u)
                if _f_sv(mid) <= 1.0:
                    lo_u = mid
                else:
                    hi_u = mid
            u_max = lo_u
            sv_k_lo.append((g * g) / (3.0 * u_max) - 2.0 * u_max * u_max)
            sv_k_hi.append((g * g) / (3.0 * u_min) - 2.0 * u_min * u_min)
    sv_k_lo_arr = np.array(sv_k_lo)
    sv_k_hi_arr = np.array(sv_k_hi)
    ax1.fill_between(
        sv_s, sv_k_lo_arr, sv_k_hi_arr,
        color='#5EEAD4', alpha=0.58, zorder=2,
        label=f'SV+Shift subcone ({pct_in_all:.1f}%)'
    )
    ax1.plot(sv_s, sv_k_hi_arr, color=TEAL, linewidth=1.6, linestyle='--', zorder=4)
    ax1.plot(sv_s, sv_k_lo_arr, color=TEAL, linewidth=1.6, linestyle='--', zorder=4)

    x_jr_pos = np.geomspace(math.sqrt(3.0), 120.0, 400)
    denom_pos = x_jr_pos ** 6 - 3.0 * x_jr_pos ** 4 + 9.0 * x_jr_pos ** 2 + 9.0
    jr_k_pos = 72.0 * (x_jr_pos ** 2 - 1.0) / denom_pos
    jr_s_pos = -24.0 * x_jr_pos * (x_jr_pos ** 2 - 3.0) / denom_pos
    jr_s = np.concatenate([jr_s_pos[::-1], -jr_s_pos])
    jr_k = np.concatenate([jr_k_pos[::-1], jr_k_pos])
    ax1.plot(
        jr_s, jr_k, color=CORAL, linewidth=1.8, linestyle='-',
        label='Gram–Charlier positivity (Jondeau–Rockinger)', zorder=5
    )

    sym_colors = {'SPX': NAVY, 'SPXW': '#2563EB', 'SPY': TEAL, 'TSLA': AMBER, 'KO': PURPLE}
    for sym in ('KO', 'TSLA', 'SPY', 'SPXW', 'SPX'):
        pts = [
            (s, k)
            for sy, s, k, _, in_h in rows
            if sy == sym and in_h
        ]
        if pts:
            xs, ys = zip(*pts)
            ax1.scatter(xs, ys, s=6.0, alpha=0.34, color=sym_colors[sym], edgecolors='none', zorder=3)

    non_h_pts = [(s, k) for _, s, k, _, in_h in rows if not in_h]
    if non_h_pts:
        nhx, nhy = zip(*non_h_pts)
        ax1.scatter(
            nhx, nhy, s=28.0, marker='D', facecolors='none', edgecolors=CORAL,
            linewidths=1.15, zorder=6,
            label=f'Non-Hamburger BKM ({n_non_hamb_all} raw rows; projected for pricing)'
        )

    ax1.scatter([0.0], [0.0], s=85, marker='*', color='black', zorder=7)
    ax1.annotate(
        'Gaussian (BS)', xy=(0.05, 0.25), xytext=(0.92, 6.4),
        fontsize=8.8, fontweight='bold', color='#0F172A',
        arrowprops={'arrowstyle': '->', 'color': '#0F172A', 'lw': 1.1, 'connectionstyle': 'arc3,rad=0.18'}, zorder=8
    )
    ax1.text(
        -1.22, 12.2, 'M2GM-Jump & M2GM-Reg cover 100%\nof cone (exact moments, 0 static arb)',
        fontsize=8.2, fontweight='bold', color=NAVY,
        bbox={'boxstyle': 'round,pad=0.32', 'fc': '#EFF6FF', 'ec': NAVY, 'lw': 0.9}, zorder=8
    )
    ticker_handles = [
        plt.Line2D([0], [0], marker='o', color='w', markerfacecolor=sym_colors[s],
                   markersize=6.0, label=s)
        for s in ('SPX', 'SPXW', 'SPY', 'TSLA', 'KO')
    ]
    leg_curves = ax1.legend(loc='upper right', frameon=True, framealpha=0.96, fontsize=7.9)
    ax1.add_artist(leg_curves)
    ax1.legend(
        handles=ticker_handles, loc='upper center', bbox_to_anchor=(0.50, -0.19),
        ncol=5, columnspacing=0.9, handletextpad=0.25, frameon=False, fontsize=8.6
    )
    ax1.text(-3.95, 1.8, 'Unrealizable\nregion', fontsize=8.6, color=SLATE, style='italic')
    ax1.set_xlim(-4.15, 2.15)
    ax1.set_ylim(-3.6, 29.0)
    ax1.tick_params(labelsize=8.8)
    ax1.set_xlabel(r'Standardized skewness $\gamma_1 = m_3 / v^{3/2}$', fontsize=9.6)
    ax1.set_ylabel(r'Excess kurtosis $\kappa_4 / v^2 = m_4/v^2 - 3$', fontsize=9.6)
    ax1.set_title(f'A. Hamburger 4-Moment Cone & {n_cone_chains:,} Real Option Chains', fontsize=10.2, fontweight='bold')
    ax1.grid(True, linestyle=':', alpha=0.35)

    syms = ['SPX', 'SPXW', 'SPY', 'TSLA', 'KO']
    cone_sym = rm['hamburger_cone_empirical']['by_symbol']
    by_sym_part = cone_part['by_sym']
    pct_in = [100.0 * by_sym_part[s]['sv'] / by_sym_part[s]['total'] for s in syms]
    pct_cone_out = [100.0 * by_sym_part[s]['cone_out'] / by_sym_part[s]['total'] for s in syms]
    pct_nh = [100.0 * by_sym_part[s]['non_hamb'] / by_sym_part[s]['total'] for s in syms]
    left_nh = [a + b for a, b in zip(pct_in, pct_cone_out)]
    y_pos = np.arange(len(syms))

    ax2.barh(y_pos, pct_in, color=TEAL, alpha=0.88, label=f'SV+Shift feasible ({pct_in_all:.1f}%)')
    ax2.barh(
        y_pos, pct_cone_out, left=pct_in, color=NAVY, alpha=0.88,
        label=f'Inside Hamburger, outside SV+Shift (dark blue, {pct_cone_out_all:.1f}%; in-bar %)'
    )
    ax2.barh(
        y_pos, pct_nh, left=left_nh, color=CORAL, alpha=0.95,
        label=f'Non-Hamburger ({n_non_hamb_all} rows, {pct_non_hamb_all:.2f}%; proj.)'
    )
    for idx, (s, pco) in enumerate(zip(syms, pct_cone_out)):
        med_s = cone_sym[s]['median_skew']
        med_k = cone_sym[s]['median_ekurt']
        nh_c = by_sym_part[s]['non_hamb']
        s_str = f'\u2212{abs(med_s):.2f}' if med_s < 0 else f'{med_s:.2f}'
        nh_tag = f', {nh_c} non-H' if nh_c > 0 else ''
        ax2.text(
            50.0, idx, f'{pco:.1f}% (skew {s_str}, excess kurt {med_k:.1f}{nh_tag})',
            va='center', ha='center', fontsize=7.8, fontweight='bold', color='white'
        )
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(syms, fontweight='bold', fontsize=9.4)
    ax2.tick_params(axis='x', labelsize=8.8)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 100)
    ax2.set_xlabel('Share of 2022 H2 chains (%)', fontsize=9.6)
    ax2.set_title(
        f'B. Branch-Feasibility Partition ({pct_in_all:.1f}% / {pct_cone_out_all:.1f}% / {pct_non_hamb_all:.2f}%)',
        fontsize=9.8, fontweight='bold'
    )
    ax2.legend(
        loc='upper center', bbox_to_anchor=(0.50, -0.19), ncol=1,
        frameon=False, fontsize=8.0
    )
    ax2.grid(True, axis='x', linestyle=':', alpha=0.35)

    fig.tight_layout()
    fig1_path = parts['fig1_hero_cone.png']
    fig.savefig(fig1_path, dpi=300, bbox_inches='tight', format='png')
    plt.close(fig)
    created.append('fig1_hero_cone.png')

    # Figure 2: Sampled ATM Call Prices Near m3 = 0 & Proved Positive-Skew Bound
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 3.85))
    v_f2 = 0.04
    ek_f2 = 10.0
    k4_f2 = ek_f2 * v_f2 * v_f2
    s_pos = np.geomspace(1e-6, 1.5, 160)
    s_neg = -np.geomspace(1e-6, 1.5, 160)[::-1]
    s_all = np.concatenate([s_neg, s_pos])

    c_reg_vals = [
        mix_call_scalar(1.0, m2gm_reg_components(v_f2, float(sv) * (v_f2 ** 1.5), k4_f2)[0])
        for sv in s_all
    ]
    c_eq_vals = [
        mix_call_scalar(1.0, m2gm_eq_components(v_f2, float(sv) * (v_f2 ** 1.5), k4_f2))
        for sv in s_all
    ]

    c_bs_f2 = bs_call_scalar(1.0, v_f2)
    c_reg_neg_lim = c_reg_vals[len(s_neg) - 1]
    c_reg_pos_lim = c_reg_vals[len(s_neg)]
    c_eq_pos_lim = c_eq_vals[len(s_neg)]
    step_pct_f2 = 100.0 * abs(c_reg_neg_lim - c_reg_pos_lim) / c_reg_pos_lim
    ax1.axhline(c_bs_f2, color=SLATE, linestyle='--', linewidth=1.2, label=f'Black–Scholes ({c_bs_f2:.4f})')
    ax1.plot(s_neg, c_eq_vals[: len(s_neg)], color=CORAL, linewidth=1.8, label='M2GM-Jump (sampled)')
    ax1.plot(s_pos, c_eq_vals[len(s_neg) :], color=CORAL, linewidth=1.8)
    ax1.plot(s_neg, c_reg_vals[: len(s_neg)], color=NAVY, linewidth=2.1, label='M2GM-Reg (sampled)')
    ax1.plot(s_pos, c_reg_vals[len(s_neg) :], color=NAVY, linewidth=2.1)
    ax1.axvline(0.0, color='#94A3B8', linewidth=0.9, linestyle=':')
    ax1.scatter([1e-6], [c_eq_pos_lim], s=26, color=CORAL, zorder=6)
    ax1.annotate(
        f'M2GM-Jump sample\n({c_eq_pos_lim:.5f} at $\\gamma_1 = +10^{{-6}}$)',
        xy=(1e-6, c_eq_pos_lim), xytext=(0.24, 0.77),
        fontsize=8.3, color=CORAL, fontweight='bold',
        arrowprops={'arrowstyle': '->', 'color': CORAL, 'lw': 1.0, 'connectionstyle': 'arc3,rad=0.14'}
    )
    ax1.annotate(
        f'M2GM-Reg near $m_3 = 0$:\n$\\gamma_1 = -10^{{-6}}$: {c_reg_neg_lim:.5f}\n$\\gamma_1 = +10^{{-6}}$: {c_reg_pos_lim:.5f} ({step_pct_f2:.1f}% step)',
        xy=(-0.02, c_reg_neg_lim + 0.01), xytext=(-1.44, 0.34),
        fontsize=8.0, color=NAVY,
        arrowprops={'arrowstyle': '->', 'color': NAVY, 'lw': 1.0}
    )
    ax1.set_xlim(-1.5, 1.5)
    ax1.set_ylim(0.0, 1.08)
    ax1.tick_params(labelsize=8.8)
    ax1.set_xlabel(r'Standardized skewness $\gamma_1 = m_3/v^{3/2}$ ($v=0.04$, $\kappa_4/v^2=10$)', fontsize=9.4)
    ax1.set_ylabel(r'ATM forward call price $C(1, 1)$', fontsize=9.4)
    ax1.set_title(r'A. Sampled ATM Call Prices Near $m_3 = 0$', fontsize=10.0, fontweight='bold')
    ax1.legend(loc='upper left', frameon=True, framealpha=0.95, fontsize=8.3)
    ax1.grid(True, linestyle=':', alpha=0.35)

    m3_grid = np.geomspace(1e-7, 2e-2, 120)
    mu2_reg = []
    mu2_bound = []
    mu2_eq = []
    for m3_val in m3_grid:
        mv = float(m3_val)
        _, diag = m2gm_reg_components(v_f2, mv, k4_f2)
        mu2_reg.append(float(diag['mu2']))
        mu2_bound.append(mv * (3.0 / v_f2 + 1.0 / math.sqrt(k4_f2)))
        mu2_eq.append(float(m2gm_eq_components(v_f2, mv, k4_f2)[1][1]))

    ax2.loglog(m3_grid, mu2_eq, color=CORAL, linewidth=1.8, label=r'M2GM-Jump $\mu_2$ (sampled)')
    ax2.loglog(m3_grid, mu2_bound, color=TEAL, linestyle='--', linewidth=1.6, label=r'Proved upper bound $m_3(3/v + 1/\sqrt{k_4})$')
    ax2.loglog(m3_grid, mu2_reg, color=NAVY, linewidth=2.1, label=r'M2GM-Reg $\mu_2$ (sampled; bounded by $O(m_3)$)')
    ax2.set_ylim(1e-7, 1e6)
    ax2.tick_params(labelsize=8.8)
    ax2.set_xlabel(r'Positive third central moment $m_3 > 0$', fontsize=9.4)
    ax2.set_ylabel(r'Upper-tail shift $\mu_2$', fontsize=9.4)
    ax2.set_title('B. Proved Linear Positive-Skew Shift Bound', fontsize=10.0, fontweight='bold')
    ax2.legend(loc='lower right', frameon=True, framealpha=0.96, fontsize=8.0)
    ax2.grid(True, which='both', linestyle=':', alpha=0.35)

    fig.tight_layout()
    fig2_path = parts['fig2_singularity_cure.png']
    fig.savefig(fig2_path, dpi=300, bbox_inches='tight', format='png')
    plt.close(fig)
    created.append('fig2_singularity_cure.png')

    # Figure 3: Real SPX Smile/Arbitrage & 127-Day Cross-Strike / OOT Gains
    spx = _load_strict_json(data_dir / 'example_spx_smile.json')
    kf_all = [float(x) for x in spx['kf']]
    mkt_all = [float(x) for x in spx['mkt_call_norm']]
    t_yr = float(spx['t_yr'])
    v_bkm, m3_bkm, k4_bkm = float(spx['v_bkm']), float(spx['m3_bkm']), float(spx['k4_bkm'])
    v_atm = float(spx['v_atm'])

    pairs = [(k, c) for k, c in zip(kf_all, mkt_all) if 0.72 <= k <= 1.22]
    kf_m = [k for k, _ in pairs]
    mkt_m = [c for _, c in pairs]
    reg_comps = m2gm_reg_components(v_bkm, m3_bkm, k4_bkm)[0]
    iv_mkt = _inv_bs_iv(kf_m, mkt_m, t_yr)
    iv_bs = _inv_bs_iv(kf_m, [bs_call_scalar(k, v_atm) for k in kf_m], t_yr)
    iv_reg = _inv_bs_iv(kf_m, [mix_call_scalar(k, reg_comps) for k in kf_m], t_yr)
    iv_jmn = _inv_bs_iv(kf_m, [corrado_su_jmn_scalar(k, v_bkm, m3_bkm, k4_bkm) for k in kf_m], t_yr)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 3.95))
    ax1.scatter(kf_m, iv_mkt, s=12, color='#0F172A', alpha=0.72, label=f"SPX full chain ({spx['dte']} DTE)", zorder=5)
    ax1.plot(kf_m, iv_bs, color=SLATE, linestyle='--', linewidth=1.4, label='BS-ATM (flat)')
    ax1.plot(kf_m, iv_jmn, color=CORAL, linestyle=':', linewidth=1.8, label='Corrado–Su JMN (neg. pdf)')
    ax1.plot(kf_m, iv_reg, color=NAVY, linewidth=2.1, label='M2GM-Reg (0-cal, 0 arb)')
    ax1.set_xlim(0.70, 1.20)
    ax1.set_ylim(17.5, 56.0)
    ax1.tick_params(labelsize=8.8)
    ax1.set_xlabel(r'Moneyness $k = K / F$', fontsize=9.4)
    ax1.set_ylabel('Implied volatility (%)', fontsize=9.4)
    ax1.set_title(f"A. Illustrative SPX Smile ({spx['date']}, {spx['dte']} DTE)", fontsize=10.0, fontweight='bold')
    ax1.legend(loc='lower left', frameon=True, framealpha=0.98, fontsize=7.6, handlelength=1.8, borderpad=0.35, labelspacing=0.35)
    ax1.grid(True, linestyle=':', alpha=0.35)

    cats = ['ALL', 'Eur.', 'SPX', 'SPXW', 'SPY', 'TSLA', 'KO']
    p1 = rm['protocol1_cross_strike']
    p3 = rm['protocol3_next_day_oot']

    def _get_slice(proto: dict, cat: str) -> dict:
        if cat == 'ALL':
            return proto['ALL']
        if cat == 'Eur.':
            return proto['by_market_group']['European Index']
        return proto['by_symbol'][cat]

    p1_reg = [_get_slice(p1, c)['models']['M2GM-Reg']['vs_bs_atm_pct'] for c in cats]
    p1_sv = [_get_slice(p1, c)['models']['M2GM-SVShift']['vs_bs_atm_pct'] for c in cats]
    p3_reg = [_get_slice(p3, c)['models']['M2GM-Reg']['vs_bs_atm_pct'] for c in cats]
    n_days_rm = rm['metadata']['n_trading_days']
    p1_jmn_m = p1['ALL']['models']['Corrado-Su-JMN']['arb_violations'] / 1e6
    p3_jmn_m = p3['ALL']['models']['Corrado-Su-JMN']['arb_violations'] / 1e6

    x_idx = np.arange(len(cats))
    w_bar = 0.26
    ax2.bar(x_idx - w_bar, p1_sv, width=w_bar, color=SLATE, alpha=0.75, label='P1 M2GM-SVShift')
    ax2.bar(x_idx, p1_reg, width=w_bar, color=TEAL, label='P1 M2GM-Reg (0-cal)')
    ax2.bar(x_idx + w_bar, p3_reg, width=w_bar, color=NAVY, label='P3 M2GM-Reg (next-day OOT)')
    ax2.axhline(0.0, color='black', linewidth=0.8)
    for i, (v1, v3) in enumerate(zip(p1_reg, p3_reg)):
        if v3 < v1:
            ax2.text(
                i + 0.58 * w_bar, v3 + 1.2, f'{v3:.1f}%',
                ha='left', va='bottom', fontsize=7.5, color=NAVY, fontweight='bold'
            )
        else:
            ax2.text(
                i + w_bar, v3 + 1.4, f'{v3:.1f}%',
                ha='center', va='bottom', fontsize=7.6, color=NAVY, fontweight='bold'
            )
    ax2.set_xticks(x_idx)
    ax2.set_xticklabels(cats, fontweight='bold', fontsize=9.0)
    ax2.tick_params(axis='y', labelsize=8.8)
    ax2.set_xlim(-0.55, 6.95)
    ax2.set_ylim(-6.0, 69.0)
    ax2.set_ylabel('RMSE reduction vs BS-ATM (%)', fontsize=9.4)
    ax2.set_title(
        f'B. {n_days_rm}-Day Real Options Gains (0 Arb; JMN: {p1_jmn_m:.2f}M P1, {p3_jmn_m:.2f}M P3)',
        fontsize=9.5,
        fontweight='bold',
    )
    ax2.legend(loc='upper right', frameon=True, framealpha=0.95, fontsize=7.6)
    ax2.grid(True, axis='y', linestyle=':', alpha=0.35)

    fig.tight_layout()
    fig3_path = parts['fig3_real_market_smile.png']
    fig.savefig(fig3_path, dpi=300, bbox_inches='tight', format='png')
    plt.close(fig)
    created.append('fig3_real_market_smile.png')

    # Figure 4: Pillar 1 vs Pillar 2 Dominance Across 10 Synthetic Benchmark Groups
    fams = [
        ('svMeasure', 'svMeasure (Pillar 1)'),
        ('jumpMeasure', 'jumpMeasure (Pillar 1)'),
        ('multiScaleMeasure', 'multiScaleMeasure (Pillar 1)'),
        ('Heston', 'Heston SV (OOC)'),
        ('Bates', 'Bates SV+Jump (OOC)'),
        ('Variance-Gamma', 'Variance-Gamma (OOC)'),
        ('Kou', 'Kou Mixed Skew (OOC)'),
        ('Kou-PosSkew', 'Kou Pos-Skew (OOC)'),
        ('Rough-Bergomi', 'Rough Bergomi (OOC)'),
        ('SABR', 'SABR (OOC)'),
    ]
    labels = [lbl for _, lbl in fams]
    reg_maxr = [sb['by_family'][k]['models']['M2GM-Reg']['max_sup_ratio'] for k, _ in fams]
    sv_maxr = [sb['by_family'][k]['models']['M2GM-SVShift']['max_sup_ratio'] for k, _ in fams]
    reg_red = [sb['by_family'][k]['models']['M2GM-Reg']['rmse_reduction_vs_bs_pct'] for k, _ in fams]
    jmn_red_raw = [sb['by_family'][k]['models']['Corrado-Su-JMN-Repaired']['rmse_reduction_vs_bs_pct'] for k, _ in fams]
    jmn_red = [max(-115.0, v) for v in jmn_red_raw]

    ooc_fams = ('Heston', 'Bates', 'Variance-Gamma', 'Kou', 'Kou-PosSkew', 'Rough-Bergomi', 'SABR')
    ooc_maxr_wins = sum(
        int(sb['by_family'][f]['n_instances'])
        for f in ooc_fams
        if float(sb['by_family'][f]['models']['M2GM-Reg']['max_sup_ratio']) < 1.0
    )
    ooc_total = sum(sb['by_family'][f]['n_instances'] for f in ooc_fams)
    ms_n = int(sb['by_family']['multiScaleMeasure']['n_instances'])
    ms_replay_fig = _replay_multiscale_125_grid()
    ms_maxr_losses = int(ms_replay_fig['maxr_losses'])
    total_contracts_sb = int(sb['metadata']['total_contracts_10'])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.25))
    y_f = np.arange(len(labels))
    bar_colors = [NAVY if r < 1.0 else AMBER for r in reg_maxr]
    ax1.barh(y_f - 0.17, reg_maxr, height=0.34, color=bar_colors, label='M2GM-Reg 61-strike ratio', zorder=4)
    ax1.barh(y_f + 0.17, [min(v, 1.55) for v in sv_maxr], height=0.34, color=TEAL, alpha=0.72, label='M2GM-SVShift (cap 1.55)', zorder=4)
    ax1.plot(
        [0.75, 0.75], [-0.45, 2.45], color=TEAL, linestyle='--', linewidth=1.7,
        label='Pillar 1 envelope (0.75 all-strike; 3 boxes)', zorder=5
    )
    ax1.axhline(2.5, color='#CBD5E1', linewidth=0.9, linestyle='-', zorder=2)
    ax1.axvline(1.00, color=CORAL, linestyle=':', linewidth=1.4, label='BS parity (1.00)', zorder=2)
    for i, (r, r_sv) in enumerate(zip(reg_maxr, sv_maxr)):
        lbl_col = NAVY if r < 1.0 else '#92400E'
        if i == 0 or (0.80 <= r < 0.94):
            ax1.text(
                r - 0.025, i - 0.17, f'{r:.3f}',
                va='center', ha='right', fontsize=8.0, fontweight='bold', color='white',
                zorder=6
            )
        else:
            x_txt = r + 0.025
            if 0.94 <= r < 1.0:
                x_txt = 1.035
            ax1.text(
                x_txt, i - 0.17, f'{r:.3f}',
                va='center', ha='left', fontsize=8.0, fontweight='bold', color=lbl_col,
                bbox={'facecolor': 'white', 'edgecolor': 'none', 'pad': 0.6, 'alpha': 0.95},
                zorder=6
            )
        if r_sv > 1.55:
            ax1.text(1.52, i + 0.17, f'// {r_sv:.3f}', va='center', ha='right', fontsize=7.8, fontweight='bold', color='white', zorder=6)
    ax1.set_yticks(y_f)
    ax1.set_yticklabels(labels, fontsize=8.8)
    ax1.tick_params(axis='x', labelsize=8.8)
    ax1.invert_yaxis()
    ax1.set_xlim(0.0, 1.72)
    ax1.set_xlabel('Worst-case 61-strike grid max-error ratio vs Black–Scholes', fontsize=9.2)
    ax1.set_title(f'A. 61-Strike Grid Ratio ({ooc_maxr_wins}/{ooc_total} OOC < 1.0; MS {ms_maxr_losses}/{ms_n} max \u2265 1.0)', fontsize=9.6, fontweight='bold')
    ax1.legend(loc='upper center', bbox_to_anchor=(0.48, -0.15), ncol=2, frameon=False, fontsize=8.0)
    ax1.grid(True, axis='x', linestyle=':', alpha=0.35)

    ax2.barh(y_f - 0.17, reg_red, height=0.34, color=NAVY, label='M2GM-Reg RMSE cut (%)', zorder=4)
    ax2.barh(y_f + 0.17, jmn_red, height=0.34, color=CORAL, alpha=0.72, label='JMN-Repaired (clipped; true value shown)', zorder=4)
    ax2.axhline(2.5, color='#CBD5E1', linewidth=0.9, linestyle='-', zorder=2)
    ax2.axvline(0.0, color='black', linewidth=0.8)
    for i, (v, vj_raw) in enumerate(zip(reg_red, jmn_red_raw)):
        ax2.text(v + 2.5, i - 0.17, f'+{v:.1f}%', va='center', ha='left', fontsize=8.0, color=NAVY, fontweight='bold')
        if vj_raw < -115.0:
            ax2.text(-112.0, i + 0.17, f'// \u2212{abs(vj_raw):.1f}%', va='center', ha='left', fontsize=7.6, color='white', fontweight='bold', zorder=6)
    ax2.set_yticks(y_f)
    ax2.set_yticklabels(['' for _ in labels])
    ax2.tick_params(axis='x', labelsize=8.8)
    ax2.invert_yaxis()
    ax2.set_xlim(-125.0, 134.0)
    ax2.set_xlabel('Pooled RMSE reduction vs Black–Scholes (%)', fontsize=9.4)
    ax2.set_title(f'B. 10-Group Synthetic Suite ({total_contracts_sb:,} Contracts)', fontsize=9.8, fontweight='bold')
    ax2.legend(loc='upper center', bbox_to_anchor=(0.50, -0.15), ncol=2, frameon=False, fontsize=8.2)
    ax2.grid(True, axis='x', linestyle=':', alpha=0.35)

    fig.tight_layout()
    fig.subplots_adjust(bottom=0.22)
    fig4_path = parts['fig4_dominance_landscape.png']
    fig.savefig(fig4_path, dpi=300, bbox_inches='tight', format='png')
    plt.close(fig)
    created.append('fig4_dominance_landscape.png')

    return created


def verify_raw_zip(zip_path: Path) -> dict[str, object]:
    """Optional check of HistoricalData.net options_sample_2022H2.zip."""
    import zipfile

    zip_path = _path_arg(zip_path, 'zip_path')
    _need(zipfile.is_zipfile(zip_path), 'zip_file', str(zip_path))
    digest = sha256_file(zip_path)
    with zipfile.ZipFile(zip_path, 'r') as zf:
        csv_members = [n for n in zf.namelist() if n.endswith('.csv')]
    return {
        'zip_path': str(zip_path),
        'sha256': digest,
        'sha256_match': digest == EXPECTED_RAW_ZIP_SHA256,
        'n_csv_files': len(csv_members),
        'csv_count_match': len(csv_members) == EXPECTED_RAW_ZIP_CSV_COUNT,
    }


def parse_args(argv: list[str] | None = None) -> SimpleNamespace:
    """Parse CLI arguments with single-letter aliases on every option.

    DOMAIN: argv is None or a list/tuple of str; unknown options raise
    DomainError (main exits 2) instead of argparse's SystemExit.
    """
    _need(argv is None or (type(argv) in (list, tuple)
                           and all(type(a) is str for a in argv)),
          'argv_type', type(argv).__name__)
    raw = sys.argv[1:] if argv is None else list(argv)
    if not raw:
        return SimpleNamespace(outdir=None, zip_path=None, verify=False)
    import argparse

    ap = argparse.ArgumentParser(
        add_help=False,
        description='Verify M2GM-Reg mathematics, 68-case 60-digit parity, deposited empirical data, and build figures.'
    )
    ap.add_argument(
        '-h', '--help', action='store_true',
        help='Show this help message and exit.'
    )
    ap.add_argument(
        '-o', '--outdir', type=Path, default=None,
        help='Directory to render publication PNG figures and receipt JSON.'
    )
    ap.add_argument(
        '-z', '--zip-path', type=Path, default=None,
        help='Optional path to HistoricalData.net options_sample_2022H2.zip for SHA-256 verification.'
    )
    ap.add_argument(
        '-v', '--verify', action='store_true',
        help='Print detailed verification summary to stdout.'
    )
    def _refuse(message: str) -> None:
        raise DomainError('argv_parse', message)

    ap.error = _refuse
    # Help is handled only after the whole argv parsed: an unknown option
    # anywhere (even before -h) is refused instead of exiting 0.
    args = ap.parse_args(raw)
    if args.help:
        ap.print_help()
        raise SystemExit(0)
    del args.help
    return args


def main(argv: list[str] | None = None) -> int:
    _ctx()
    args = parse_args(argv)
    data_dir = Path(__file__).resolve().parent / 'data'

    e = Emitter()

    hashes_ok = True
    for fname, expected in EXPECTED_DATA_SHA256.items():
        fpath = data_dir / fname
        actual = sha256_file(fpath)
        ok = actual == expected
        # A tampered deposit fails cleanly (IntegrityError, exit 1) before
        # any Emitter check could assert on it.
        _need(ok, 'data_sha', fname, exc=IntegrityError)
        e.check(f'sha256_{fname}', ok)
        hashes_ok = hashes_ok and ok

    rm = _load_strict_json(data_dir / 'real_market_results.json')
    sb = _load_strict_json(data_dir / 'synthetic_benchmark_results.json')
    spx_ex = _load_strict_json(data_dir / 'example_spx_smile.json')
    sabr_diag_raw = _load_strict_json(data_dir / 'sabr_boundary_diagnostics.json')
    fb_diag_raw = _load_strict_json(data_dir / 'real_market_fallback_diagnostics.json')
    cone_part = analyze_cone_chains(data_dir / 'real_market_cone_chains.csv')

    edge = run_edge_case_verification()
    parity = run_68_case_mpmath_parity()
    exact_bdy = run_exact_input_boundary_parity()
    sabr_diag = verify_sabr_boundary_diagnostics(sabr_diag_raw, sb)
    fb_diag = verify_real_market_fallback_diagnostics(fb_diag_raw, rm)

    e.check('edge_moment_v_tol', edge['max_v_err'] < 1e-13)
    e.check('edge_moment_m3_tol', edge['max_m3_err'] < 1e-13)
    e.check('edge_moment_k4_tol', edge['max_k4_err'] < 1e-13)
    e.check('edge_mgf_unit_tol', edge['max_mgf_err'] < 1e-13)
    e.check('edge_gaussian_collapse', edge['max_gauss_err'] < 1e-13)
    e.check('edge_exact_sv_recovery', edge['max_sv_err'] < 1e-12)
    e.check('edge_exact_jump_recovery', edge['max_jump_err'] < 1e-12)
    e.check('edge_zero_arb', edge['total_arb'] == 0)
    e.check('edge_neg_exp_bound', edge['neg_bound_violations'] == 0)
    e.check('edge_pos_shift_bound', edge['pos_bound_violations'] == 0)
    e.check('cutoff_bisect_parity', edge['cutoff_max_bisect_diff'] < 1e-14)
    e.check('cutoff_neg_5e16_no_jump', abs(edge['cutoff_neg_5e16_call'] - 0.07965567455405798) < 1e-13)
    e.check('cutoff_pos_5e16_thm50', 0.0 < edge['cutoff_pos_5e16_mu2'] <= edge['cutoff_pos_5e16_ub'])
    e.check('reg_sym_tiny_k4_1e18', bool(edge['sym_tiny_ok']))
    e.check('reg_gauss_tiny_v_1e16', bool(edge['gauss_tiny_ok']))
    e.check('reg_jump_rare_1e100', bool(edge['jump_rare_ok']))
    e.check('reg_rare_neg_1e100', bool(edge['reg_rare_neg_ok']))
    e.check('reg_rare_pos_1e100', bool(edge['reg_rare_pos_ok']))
    e.check('reg_eq_skew_1p1e8', bool(edge['eq_skew_preserve_ok']))
    e.check('reg_cubic_extreme_scales', bool(edge['cubic_extreme_scale_ok']))
    e.check('reg_extreme_rare_atom', bool(edge['extreme_rare_atom_ok']))
    e.check('reg_tiny_v_atm_precision', bool(edge['tiny_v_atm_ok']))
    e.check('reg_arb_nan_guard', bool(edge['arb_nan_guard_ok']))
    e.check('reg_svshift_exact_boundary', bool(edge['svshift_exact_boundary_ok']))
    e.check('reg_cubic_tiny_representable_root', bool(edge['cubic_tiny_representable_ok']))
    e.check('reg_svshift_sym_exact_boundary', bool(edge['svshift_sym_exact_boundary_ok']))
    e.check('reg_bs_tiny_v_off_atm', bool(edge['bs_tiny_v_off_atm_ok']))
    e.check('reg_mgf_large_v_split_invariance', bool(edge['mgf_large_v_split_ok']))
    e.check('reg_cubic_pre_ratio_subnormal', bool(edge['cubic_pre_ratio_subnormal_ok']))
    e.check('reg_boundary_two_atom_exact', bool(edge['boundary_two_atom_ok']))
    e.check('reg_strict_interior_near_boundary', bool(edge['strict_interior_near_boundary_ok']))
    e.check('reg_tiny_k4_moment_diagnostic', bool(edge['tiny_k4_moment_diag_ok']))
    e.check('reg_tiny_scale_rel_accuracy', bool(edge['tiny_scale_rel_ok']))
    e.check('reg_gauss_tail_monotonicity', bool(edge['gauss_tail_monotonicity_ok']))
    e.check('reg_jump_drift_indep_mgf', edge['jump_drift_max_err'] < 1e-14)
    e.check('probe_pos_near_zero', abs(edge['probe_reg_pos'] - edge['probe_reg_zero']) < 1e-4)
    e.check('probe_eq_large_sample', edge['probe_eq_pos'] > 0.999)

    e.check('parity_68_count', parity['n_parity_cases'] == 68)
    e.check('parity_exact_bdy_6', parity['n_exact_boundary'] == 6 and parity['n_exact_boundary_verified'] == 6)
    e.check(
        'parity_near_bdy_6',
        parity['n_near_boundary'] == 6
        and parity['n_near_boundary_outside'] == 3
        and parity['n_near_boundary_inside'] == 3,
    )
    e.check(
        'parity_dispatch_partition',
        parity['n_mp_internal_dispatch'] == 13
        and parity['n_boundary_two_atom_dispatch'] == 9
        and parity['n_float64_component_constructions'] == 46,
    )
    e.check('parity_68_moment_v', parity['max_rel_v'] < 1e-15)
    e.check('parity_68_moment_m3', parity['max_rel_m3'] < 1e-15)
    e.check('parity_68_moment_k4', parity['max_rel_k4'] < 1e-15)
    e.check('parity_68_mgf', parity['max_mgf'] < 1e-15)
    e.check('parity_68_call_diff', parity['max_call_diff'] < 1e-15)
    e.check('parity_68_zero_arb', parity['arb_total'] == 0)
    e.check('parity_68_bounds', parity['neg_bound_violations'] == 0 and parity['pos_bound_violations'] == 0)
    e.check('exact_input_boundary_parity_ok', bool(exact_bdy['ok']))
    e.check('sabr_boundary_diagnostics_ok', bool(sabr_diag['ok']))
    e.check('real_market_fallback_diagnostics_ok', bool(fb_diag['ok']))

    p1_all = rm['protocol1_cross_strike']['ALL']
    p1_eur = rm['protocol1_cross_strike']['by_market_group']['European Index']
    p1_amr = rm['protocol1_cross_strike']['by_market_group']['American Equity/ETF']
    p2a_all = rm['protocol2_wing_extrapolation']['ALL']
    p2a_eur = rm['protocol2_wing_extrapolation']['by_market_group']['European Index']
    p3_all = rm['protocol3_next_day_oot']['ALL']
    p3_eur = rm['protocol3_next_day_oot']['by_market_group']['European Index']
    p3_amr = rm['protocol3_next_day_oot']['by_market_group']['American Equity/ETF']
    p4_all = rm['protocol4_delta_hedging']['ALL']
    p4_eur = rm['protocol4_delta_hedging']['by_market_group']['European Index']
    p4_amr = rm['protocol4_delta_hedging']['by_market_group']['American Equity/ETF']
    cone = rm['hamburger_cone_empirical']

    n_cone = int(cone_part['total'])
    n_sv = int(cone_part['n_sv'])
    n_cone_out = int(cone_part['n_cone_out'])
    n_non_hamb = int(cone_part['n_non_hamb'])
    by_sym_part = cone_part['by_sym']
    e.check('cone_3cat_partition', n_sv + n_cone_out + n_non_hamb == n_cone == int(cone['total_chains']))
    e.check('p1_calls_partition', p1_eur['n_calls'] + p1_amr['n_calls'] == p1_all['n_calls'])
    e.check('p3_calls_partition', p3_eur['n_calls'] + p3_amr['n_calls'] == p3_all['n_calls'])
    e.check('p2a_zero_overlap', rm['protocol2_wing_extrapolation']['overlap_chains'] == 0)
    e.check('p1_reg_zero_arb', p1_all['models']['M2GM-Reg']['arb_violations'] == 0)
    e.check('p3_reg_zero_arb', p3_all['models']['M2GM-Reg']['arb_violations'] == 0)
    p3_days = rm['daily_series']['protocol3']
    p3_days_improved = sum(1 for row in p3_days if row['rel_reg_pct'] > 0.0)
    e.check('p3_all_days_improved', p3_days_improved == len(p3_days))

    sb_6 = sb['pooled_6_out_of_class_models']
    sb_10 = sb['pooled_all_10_with_pos_skew']
    ooc7_fams = ('Heston', 'Bates', 'Variance-Gamma', 'Kou', 'Kou-PosSkew', 'Rough-Bergomi', 'SABR')
    ooc6_fams = ('Heston', 'Bates', 'Variance-Gamma', 'Kou', 'Rough-Bergomi', 'SABR')
    ooc_wins = sum(
        round(sb['by_family'][f]['n_instances'] * sb['by_family'][f]['models']['M2GM-Reg']['win_rate_vs_bs_pct'] / 100.0)
        for f in ooc7_fams
    )
    ooc_total = sum(sb['by_family'][f]['n_instances'] for f in ooc7_fams)
    ooc6_total = sum(sb['by_family'][f]['n_instances'] for f in ooc6_fams)

    def _pooled_cut_pct(fams: tuple[str, ...]) -> float:
        ss_reg = sum(
            sb['by_family'][f]['n_contracts'] * (sb['by_family'][f]['models']['M2GM-Reg']['rmse'] ** 2)
            for f in fams
        )
        ss_bs = sum(
            sb['by_family'][f]['n_contracts'] * (sb['by_family'][f]['models']['Black-Scholes']['rmse'] ** 2)
            for f in fams
        )
        return 100.0 * (1.0 - math.sqrt(ss_reg / ss_bs))

    ooc7_pooled_pct = _pooled_cut_pct(ooc7_fams)
    ooc6_pooled_pct = _pooled_cut_pct(ooc6_fams)
    e.check(
        'sb_ooc6_matches_json',
        abs(ooc6_pooled_pct - sb_6['models']['M2GM-Reg']['rmse_reduction_vs_bs_pct']) < 1e-9,
    )
    e.check('sb_ooc_100pct_wins', ooc_wins == ooc_total == 608)
    e.check('sb_zero_arb', sb_10['models']['M2GM-Reg']['arb_violations'] == 0)

    e.emit('edge_cases_count', int(edge['n_edge_cases']))
    e.emit('parity_cases_count', int(parity['n_parity_cases']))
    e.emit('parity_mp_dispatch_count', int(parity['n_mp_internal_dispatch']))
    e.emit('parity_bdy_dispatch_count', int(parity['n_boundary_two_atom_dispatch']))
    e.emit('parity_float_path_count', int(parity['n_float64_component_constructions']))
    e.emit('parity_exact_bdy_count', int(parity['n_exact_boundary']))
    e.emit('parity_near_bdy_count', int(parity['n_near_boundary']))
    e.emit('probe_reg_pos', f"{edge['probe_reg_pos']:.5f}")
    e.emit('probe_reg_neg', f"{edge['probe_reg_neg']:.5f}")
    e.emit('probe_step_pct', f"{100.0 * (edge['probe_reg_neg'] - edge['probe_reg_pos']) / edge['probe_reg_pos']:.1f}")
    e.emit('probe_eq_pos', f"{edge['probe_eq_pos']:.5f}")
    e.emit('probe_bs', f"{edge['probe_bs']:.5f}")

    e.emit('rm_days', int(rm['metadata']['n_trading_days']))
    e.emit('rm_opra_stubs', int(rm['metadata']['opra_stub_quotes_removed']))
    e.emit('rm_opra_stubs_ask99999', int(fb_diag['opra_stubs_ask_eq_99999']))
    e.emit('rm_full_chains_audited', int(fb_diag['full_chains']))
    e.emit('rm_full_fallbacks', int(fb_diag['full_fallbacks']))
    e.emit('p1_fallbacks', int(fb_diag['p1_fallbacks']))
    e.emit('p2a_fallbacks', int(fb_diag['p2a_fallbacks']))
    e.emit('p3_chains', int(fb_diag['p3_chains']))
    e.emit('p3_either_fallbacks', int(fb_diag['p3_either_fallbacks']))
    e.emit('p3_cal_bracket_failures', int(fb_diag['p3_cal_bracket_failures']))
    e.emit(
        'p3_cal_max_resid_ub',
        f"{math.ceil(float(fb_diag['p3_cal_max_resid_all']) * 1e12) / 100.0:.2f}",
    )
    e.emit('p1_cal_bracket_failures', int(fb_diag['p1_cal_bracket_failures']))
    e.emit(
        'p1_cal_max_resid_ub',
        f"{math.ceil(float(fb_diag['p1_cal_max_resid_all']) * 1e12) / 100.0:.2f}",
    )
    e.emit('rm_cone_chains', n_cone)
    e.emit('rm_n_sv', n_sv)
    e.emit('rm_pct_in_sv', f'{100.0 * n_sv / n_cone:.1f}')
    e.emit('rm_n_cone_out_sv', n_cone_out)
    e.emit('rm_pct_cone_out_sv', f'{100.0 * n_cone_out / n_cone:.1f}')
    e.emit('rm_n_non_hamb', n_non_hamb)
    e.emit('rm_pct_non_hamb', f'{100.0 * n_non_hamb / n_cone:.2f}')
    e.emit('rm_non_hamb_tsla', int(by_sym_part['TSLA']['non_hamb']))
    e.emit('rm_non_hamb_spy', int(by_sym_part['SPY']['non_hamb']))
    e.emit('rm_non_hamb_ko', int(by_sym_part['KO']['non_hamb']))
    e.emit('rm_spx_in_sv', f"{cone['by_symbol']['SPX']['pct_in_svshift_subcone']:.1f}")
    e.emit('rm_spx_med_skew', f"{cone['by_symbol']['SPX']['median_skew']:.2f}")
    e.emit('rm_spx_med_ekurt', f"{cone['by_symbol']['SPX']['median_ekurt']:.2f}")
    e.emit('spx_example_quotes', int(len(spx_ex['kf'])))
    e.emit('spx_example_dte', int(spx_ex['dte']))

    e.emit('p1_calls', int(p1_all['n_calls']))
    e.emit('p1_folds', int(p1_all['n_folds']))
    e.emit('p1_eur_calls', int(p1_eur['n_calls']))
    e.emit('p1_amr_calls', int(p1_amr['n_calls']))
    e.emit('p1_reg_all_pct', f"{p1_all['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
    e.emit('p1_reg_all_ols_pct', f"{p1_all['models']['M2GM-Reg']['vs_bs_ols_pct']:.1f}")
    e.emit('p1_reg_all_win', f"{p1_all['models']['M2GM-Reg']['win_rate_vs_atm_pct']:.1f}")
    e.emit('p1_reg_eur_pct', f"{p1_eur['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
    e.emit('p1_reg_eur_win', f"{p1_eur['models']['M2GM-Reg']['win_rate_vs_atm_pct']:.1f}")
    e.emit('p1_reg_amr_pct', f"{p1_amr['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
    e.emit('p1_reg_amr_win', f"{p1_amr['models']['M2GM-Reg']['win_rate_vs_atm_pct']:.1f}")
    e.emit('p1_sv_all_pct', f"{p1_all['models']['M2GM-SVShift']['vs_bs_atm_pct']:.1f}")
    e.emit('p1_atmcal_all_pct', f"{p1_all['models']['M2GM-Reg-ATMCal']['vs_bs_atm_pct']:.1f}")
    e.emit('p1_atmcal_eur_pct', f"{p1_eur['models']['M2GM-Reg-ATMCal']['vs_bs_atm_pct']:.1f}")
    e.emit('p1_dm_t', f"{p1_all['statistical_tests']['M2GM-Reg']['vs_BS-ATM']['dm_stat']:.2f}")
    e.emit('p1_jmn_arb', int(p1_all['models']['Corrado-Su-JMN']['arb_violations']))
    e.emit('p1_br_arb', int(p1_all['models']['Corrado-Su']['arb_violations']))
    e.emit('p1_iv_bs', f"{p1_all['models']['BS-ATM']['common_iv_rmse_volpts']:.2f}")
    e.emit('p1_iv_reg', f"{p1_all['models']['M2GM-Reg']['common_iv_rmse_volpts']:.2f}")
    e.emit('p1_eur_iv_bs', f"{p1_eur['models']['BS-ATM']['common_iv_rmse_volpts']:.2f}")
    e.emit('p1_eur_iv_reg', f"{p1_eur['models']['M2GM-Reg']['common_iv_rmse_volpts']:.2f}")
    e.emit('p1_rr_bs', f"{p1_all['models']['BS-ATM']['rr25_mae_volpts']:.2f}")
    e.emit('p1_rr_reg', f"{p1_all['models']['M2GM-Reg']['rr25_mae_volpts']:.2f}")
    eur_mon = rm['protocol1_cross_strike']['by_moneyness']['European Index']
    e.emit('p1_eur_atm_pct', f"{eur_mon['ATM (-0.05, 0.05)']['reg_vs_atm_pct']:.1f}")
    e.emit('p1_eur_deepput_pct', f"{eur_mon['Deep OTM Put (<= -0.20)']['reg_vs_atm_pct']:.1f}")
    e.emit('p1_eur_otmcall_pct', f"{eur_mon['OTM Call [0.05, 0.20)']['reg_vs_atm_pct']:.1f}")

    p1_sym_folds_sum = 0
    for sym in ('SPX', 'SPXW', 'SPY', 'TSLA', 'KO'):
        sd = rm['protocol1_cross_strike']['by_symbol'][sym]
        sl = sym.lower()
        p1_sym_folds_sum += int(sd['n_folds'])
        e.emit(f'p1_{sl}_calls', int(sd['n_calls']))
        e.emit(f'p1_{sl}_folds', int(sd['n_folds']))
        e.emit(f'p1_{sl}_atm', f"{sd['models']['BS-ATM']['rmse']:.5f}")
        e.emit(f'p1_{sl}_sv', f"{sd['models']['M2GM-SVShift']['rmse']:.5f}")
        e.emit(f'p1_{sl}_reg', f"{sd['models']['M2GM-Reg']['rmse']:.5f}")
        e.emit(f'p1_{sl}_jmnr', f"{sd['models']['Corrado-Su-JMN-Repaired']['rmse']:.5f}")
        e.emit(f'p1_{sl}_pct', f"{sd['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
        e.emit(f'p1_{sl}_win', f"{sd['models']['M2GM-Reg']['win_rate_vs_atm_pct']:.1f}")
        e.emit(f'p1_{sl}_jmn_arb', int(sd['models']['Corrado-Su-JMN']['arb_violations']))
    e.check('p1_folds_sum', p1_sym_folds_sum == int(p1_all['n_folds']))

    e.emit('p1_all_atm', f"{p1_all['models']['BS-ATM']['rmse']:.5f}")
    e.emit('p1_all_sv', f"{p1_all['models']['M2GM-SVShift']['rmse']:.5f}")
    e.emit('p1_all_reg', f"{p1_all['models']['M2GM-Reg']['rmse']:.5f}")
    e.emit('p1_all_jmnr', f"{p1_all['models']['Corrado-Su-JMN-Repaired']['rmse']:.5f}")
    e.emit('p1_eur_atm', f"{p1_eur['models']['BS-ATM']['rmse']:.5f}")
    e.emit('p1_eur_sv', f"{p1_eur['models']['M2GM-SVShift']['rmse']:.5f}")
    e.emit('p1_eur_reg', f"{p1_eur['models']['M2GM-Reg']['rmse']:.5f}")
    e.emit('p1_eur_jmnr', f"{p1_eur['models']['Corrado-Su-JMN-Repaired']['rmse']:.5f}")
    e.emit('p1_eur_jmn_arb', int(p1_eur['models']['Corrado-Su-JMN']['arb_violations']))
    e.emit('p1_amr_atm', f"{p1_amr['models']['BS-ATM']['rmse']:.5f}")
    e.emit('p1_amr_sv', f"{p1_amr['models']['M2GM-SVShift']['rmse']:.5f}")
    e.emit('p1_amr_reg', f"{p1_amr['models']['M2GM-Reg']['rmse']:.5f}")
    e.emit('p1_amr_jmnr', f"{p1_amr['models']['Corrado-Su-JMN-Repaired']['rmse']:.5f}")
    e.emit('p1_amr_jmn_arb', int(p1_amr['models']['Corrado-Su-JMN']['arb_violations']))

    e.emit('p2a_calls', int(p2a_all['n_wing_calls']))
    e.emit('p2a_chains', int(p2a_all['n_chains']))
    e.emit('p2a_all_pct', f"{p2a_all['reg_vs_bs_atm_pct']:.1f}")
    e.emit('p2a_all_win', f"{p2a_all['win_reg_vs_atm_pct']:.1f}")
    e.emit('p2a_eur_pct', f"{p2a_eur['reg_vs_bs_atm_pct']:.1f}")
    e.emit('p2a_eur_win', f"{p2a_eur['win_reg_vs_atm_pct']:.1f}")
    e.emit('p2a_jmn_arb', int(p2a_all['arb_corrado_su_jmn']))

    e.emit('p3_calls', int(p3_all['n_calls']))
    e.emit('p3_eur_calls', int(p3_eur['n_calls']))
    e.emit('p3_amr_calls', int(p3_amr['n_calls']))
    e.emit('p3_days_total', int(len(p3_days)))
    e.emit('p3_days_improved', int(p3_days_improved))
    e.emit('p3_all_pct', f"{p3_all['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_all_ratio_pct', f"{p3_all['models']['M2GM-Reg-Ratio']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_all_naive_pct', f"{p3_all['models']['M2GM-Reg-NaiveVATM']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_all_jmnr_pct', f"{p3_all['models']['Corrado-Su-JMN-Repaired']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_jmn_arb', int(p3_all['models']['Corrado-Su-JMN']['arb_violations']))
    e.emit('p3_eur_pct', f"{p3_eur['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_eur_ratio_pct', f"{p3_eur['models']['M2GM-Reg-Ratio']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_eur_naive_pct', f"{p3_eur['models']['M2GM-Reg-NaiveVATM']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_eur_bs_rmse', f"{p3_eur['models']['BS-ATM']['rmse']:.6f}")
    e.emit('p3_eur_reg_rmse', f"{p3_eur['models']['M2GM-Reg']['rmse']:.6f}")
    e.emit('p3_eur_ratio_rmse', f"{p3_eur['models']['M2GM-Reg-Ratio']['rmse']:.6f}")
    e.emit('p3_eur_naive_rmse', f"{p3_eur['models']['M2GM-Reg-NaiveVATM']['rmse']:.6f}")
    e.emit('p3_eur_win', f"{p3_eur['models']['M2GM-Reg']['win_rate_vs_atm_pct']:.1f}")
    e.emit('p3_amr_pct', f"{p3_amr['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_spx_pct', f"{rm['protocol3_next_day_oot']['by_symbol']['SPX']['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
    e.emit('p3_spxw_pct', f"{rm['protocol3_next_day_oot']['by_symbol']['SPXW']['models']['M2GM-Reg']['vs_bs_atm_pct']:.1f}")
    e.emit('sabr_attempts', int(sabr_diag['n_attempts']))
    e.emit('sabr_rejected', int(sabr_diag['n_rejected']))
    e.emit('sabr_draws_with_floor', int(sabr_diag['n_accepted_with_floored_paths']))
    e.emit('sabr_floored_paths', int(sabr_diag['total_floored_paths_accepted']))
    e.emit('sabr_total_paths', int(sabr_diag['total_paths_accepted']))
    e.emit('sabr_floored_pct', f"{float(sabr_diag['pct_floored_paths_accepted']):.4f}")
    e.emit('sabr_max_floored_per_draw', int(sabr_diag['max_floored_paths_per_accepted_draw']))

    e.emit('p4_contracts', int(p4_all['n_contracts']))
    e.emit('p4_all_atm_bp', f"{p4_all['models']['BS-ATM']['rmse_otm_bps']:.2f}")
    e.emit('p4_all_ss_bp', f"{p4_all['models']['M2GM-Reg-StickyStrike']['rmse_otm_bps']:.2f}")
    e.emit('p4_all_own_bp', f"{p4_all['models']['BS-OwnIV']['rmse_otm_bps']:.2f}")
    e.emit('p4_all_ss_pct', f"{p4_all['models']['M2GM-Reg-StickyStrike']['vs_bs_atm_pct']:.2f}")
    e.emit('p4_all_si_pct', f"{p4_all['models']['M2GM-Reg-ScaleInv']['vs_bs_atm_pct']:.2f}")
    e.emit('p4_eur_ss_pct', f"{p4_eur['models']['M2GM-Reg-StickyStrike']['vs_bs_atm_pct']:.2f}")
    e.emit('p4_spx_ss_pct', f"{rm['protocol4_delta_hedging']['by_symbol']['SPX']['models']['M2GM-Reg-StickyStrike']['vs_bs_atm_pct']:.2f}")
    e.emit('p4_amr_ss_pct', f"{p4_amr['models']['M2GM-Reg-StickyStrike']['vs_bs_atm_pct']:.2f}")

    ooc7_maxr_raw = max(
        float(sb['by_family'][f]['models']['M2GM-Reg']['max_sup_ratio'])
        for f in ooc7_fams
    )
    ooc7_maxr_ub = math.ceil(ooc7_maxr_raw * 1000.0) / 1000.0
    ms_d = sb['by_family']['multiScaleMeasure']
    ms_reg_maxr_raw = float(ms_d['models']['M2GM-Reg']['max_sup_ratio'])
    ms_reg_maxr_ub = math.ceil(ms_reg_maxr_raw * 1000.0) / 1000.0

    sb_strike_counts = {
        int(sb['by_family'][f]['n_contracts']) // int(sb['by_family'][f]['n_instances'])
        for f in sb['by_family']
    }
    e.check('sb_uniform_strike_grid', len(sb_strike_counts) == 1)
    sb_strikes_val = int(next(iter(sb_strike_counts)))
    e.emit('sb_strikes', sb_strikes_val)
    e.emit('sb_instances', int(sb['metadata']['total_instances_10']))
    e.emit('sb_contracts', int(sb['metadata']['total_contracts_10']))
    e.emit('sb_ooc_wins', int(ooc_wins))
    e.emit('sb_ooc_total', int(ooc_total))
    e.emit('sb_ooc6_total', int(ooc6_total))
    e.emit('sb_ooc7_pooled_pct', f'{ooc7_pooled_pct:.1f}')
    e.emit('sb_ooc6_pooled_pct', f'{ooc6_pooled_pct:.1f}')
    e.emit('sb_ooc_maxr', f'{ooc7_maxr_ub:.3f}')
    e.emit('sb_ms_reg_maxr_ub', f'{ms_reg_maxr_ub:.3f}')
    e.emit('sb_all10_pct', f"{sb_10['models']['M2GM-Reg']['rmse_reduction_vs_bs_pct']:.1f}")
    e.emit('sb_all10_jmnr_pct', f"{sb_10['models']['Corrado-Su-JMN-Repaired']['rmse_reduction_vs_bs_pct']:.1f}")
    e.emit('sb_all10_jmn_arb', int(sb_10['models']['Corrado-Su-JMN']['arb_violations']))
    ms_n = int(ms_d['n_instances'])
    ms_win_pct = float(ms_d['models']['M2GM-Reg']['win_rate_vs_bs_pct'])
    ms_replay = _replay_multiscale_125_grid()
    e.check(
        'sb_ms_125_norm_counts_verified',
        int(ms_replay['n_instances']) == ms_n == 125
        and int(ms_replay['maxr_wins']) == 108
        and int(ms_replay['maxr_losses']) == 17
        and int(ms_replay['rmse_wins']) == 110
        and int(ms_replay['rmse_losses']) == 15
        and abs(float(ms_replay['rmse_win_pct']) - ms_win_pct) < 1e-9
        and abs(float(ms_replay['max_sup_ratio']) - float(ms_d['models']['M2GM-Reg']['max_sup_ratio'])) < 1e-12
        and abs(float(ms_replay['median_sup_ratio']) - float(ms_d['models']['M2GM-Reg']['median_sup_ratio'])) < 1e-12,
    )
    e.emit('sb_ms_reg_win_pct', f'{ms_win_pct:.1f}')
    e.emit('sb_ms_reg_rmse_wins', int(ms_replay['rmse_wins']))
    e.emit('sb_ms_reg_rmse_losses', int(ms_replay['rmse_losses']))
    e.emit('sb_ms_reg_maxr_wins', int(ms_replay['maxr_wins']))
    e.emit('sb_ms_reg_maxr_losses', int(ms_replay['maxr_losses']))
    e.emit('sb_ms_reg_maxr_win_pct', f"{float(ms_replay['maxr_win_pct']):.1f}")

    fam_keys = [
        ('svMeasure', 'sv'),
        ('jumpMeasure', 'jmp'),
        ('multiScaleMeasure', 'ms'),
        ('Heston', 'heston'),
        ('Bates', 'bates'),
        ('Variance-Gamma', 'vg'),
        ('Kou', 'kou'),
        ('Kou-PosSkew', 'koupos'),
        ('Rough-Bergomi', 'rberg'),
        ('SABR', 'sabr'),
    ]
    for fkey, short in fam_keys:
        fd = sb['by_family'][fkey]
        e.emit(f'sb_{short}_n', int(fd['n_instances']))
        e.emit(f'sb_{short}_reg_pct', f"{fd['models']['M2GM-Reg']['rmse_reduction_vs_bs_pct']:.1f}")
        e.emit(f'sb_{short}_reg_maxr', f"{fd['models']['M2GM-Reg']['max_sup_ratio']:.3f}")
        e.emit(f'sb_{short}_sv_pct', f"{fd['models']['M2GM-SVShift']['rmse_reduction_vs_bs_pct']:.1f}")
        if short == 'ms':
            e.emit(f'sb_{short}_sv_maxr', f"{fd['models']['M2GM-SVShift']['max_sup_ratio']:.3f}")
        e.emit(f'sb_{short}_jmp_pct', f"{fd['models']['M2GM-Jump']['rmse_reduction_vs_bs_pct']:.1f}")
        e.emit(f'sb_{short}_jmnr_pct', f"{fd['models']['Corrado-Su-JMN-Repaired']['rmse_reduction_vs_bs_pct']:.1f}")
        e.emit(f'sb_{short}_jmn_arb', int(fd['models']['Corrado-Su-JMN']['arb_violations']))

    if args.outdir is None and args.zip_path is None and not args.verify:
        e.save()

    summary: dict[str, object] = {
        'ok': (
            hashes_ok
            and edge['total_arb'] == 0
            and edge['neg_bound_violations'] == 0
            and edge['pos_bound_violations'] == 0
            and bool(edge['sym_tiny_ok'])
            and bool(edge['gauss_tiny_ok'])
            and bool(edge['jump_rare_ok'])
            and bool(edge['reg_rare_neg_ok'])
            and bool(edge['reg_rare_pos_ok'])
            and bool(edge['eq_skew_preserve_ok'])
            and bool(edge['cubic_extreme_scale_ok'])
            and bool(edge['extreme_rare_atom_ok'])
            and bool(edge['tiny_v_atm_ok'])
            and bool(edge['arb_nan_guard_ok'])
            and bool(edge['svshift_exact_boundary_ok'])
            and bool(edge['cubic_tiny_representable_ok'])
            and bool(edge['svshift_sym_exact_boundary_ok'])
            and bool(edge['bs_tiny_v_off_atm_ok'])
            and bool(edge['mgf_large_v_split_ok'])
            and bool(edge['cubic_pre_ratio_subnormal_ok'])
            and bool(edge['boundary_two_atom_ok'])
            and bool(edge['strict_interior_near_boundary_ok'])
            and bool(edge['tiny_k4_moment_diag_ok'])
            and bool(edge['tiny_scale_rel_ok'])
            and bool(edge['gauss_tail_monotonicity_ok'])
            and int(ms_replay['maxr_losses']) == 17
            and int(ms_replay['rmse_losses']) == 15
            and edge['jump_drift_max_err'] < 1e-14
            and parity['arb_total'] == 0
            and parity['max_call_diff'] < 1e-15
            and parity['neg_bound_violations'] == 0
            and parity['pos_bound_violations'] == 0
            and parity['n_exact_boundary'] == 6
            and parity['n_exact_boundary_verified'] == 6
            and parity['n_near_boundary'] == 6
            and parity['n_near_boundary_outside'] == 3
            and parity['n_near_boundary_inside'] == 3
            and parity['n_mp_internal_dispatch'] == 13
            and bool(exact_bdy['ok'])
            and bool(sabr_diag['ok'])
            and bool(fb_diag['ok'])
        ),
        'edge_verification': edge,
        'parity_68_mpmath': parity,
        'exact_input_boundary_parity': exact_bdy,
        'sabr_boundary_diagnostics': sabr_diag,
        'real_market_fallback_diagnostics': fb_diag,
        'cone_partition': {
            'total': n_cone,
            'svshift': n_sv,
            'cone_outside_svshift': n_cone_out,
            'non_hamburger': n_non_hamb,
        },
        'p1_calls': int(p1_all['n_calls']),
        'p3_days_improved': int(p3_days_improved),
        'sb_ooc_wins': int(ooc_wins),
        'sb_ooc7_pooled_pct': ooc7_pooled_pct,
        'sb_ooc6_pooled_pct': ooc6_pooled_pct,
        'figures': [],
    }

    if args.zip_path is not None:
        zinfo = verify_raw_zip(args.zip_path)
        summary['raw_zip'] = zinfo
        if not zinfo['sha256_match'] or not zinfo['csv_count_match']:
            print('ERROR: raw zip SHA-256 or CSV count mismatch', file=sys.stderr)
            return 2

    if args.outdir is not None:
        _need(_absent_or_file(args.outdir / 'compute_receipt.json'),
              'outdir_target', val=str(args.outdir / 'compute_receipt.json'))
        figs = generate_figures(data_dir, args.outdir, rm, sb, cone_part)
        summary['figures'] = figs
        receipt_path = args.outdir / 'compute_receipt.json'
        receipt_path.write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')

    if args.verify:
        print(json.dumps(summary, indent=2))

    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except DomainError as exc:
        print(f'compute.py: {exc}', file=sys.stderr)
        raise SystemExit(
            1 if isinstance(exc, IntegrityError) else 2) from None
