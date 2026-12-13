/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.M2GMRealizability
public import FourMomentOptionPricing.MarketMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

set_option maxHeartbeats 1000000

namespace FourMomentOptionPricing

/-! # Universal M2GM Hamburger-Cone Main Theorems

This module establishes all core mathematical guarantees for the universal,
model-blind, algebraic Moment-Matched 2-Component Martingale Gaussian Mixture
operators `m2gmJumpCall` and `m2gmCall` (invoking `depressedCubicRoot` on nonzero-skew
inputs `m3 ≠ 0`, where `a > 0, c > 0`, positive-root existence is proved via the
intermediate value theorem, `Classical.choose` selects the unique positive witness, and
the Cardano radical formula is formally proved in Lean where the cubic discriminant is
nonnegative, while zero-skew inputs `m3 = 0` are handled by separate branches) across
the ENTIRE Hamburger moment cone
`{(v, m3, m4) : 0 < v ∧ m3 ^ 2 / v + v ^ 2 ≤ m4}`:

1. Exact Black-Scholes correspondence at Gaussian moments `(m3 = 0, m4 = 3 v^2)`:
   `m2gmJumpCall_gaussian`, `m2gmCall_gaussian`.
2. Universal risk-neutral martingale laws on the entire Hamburger cone:
   `m2gmJumpMeasure_isMartingaleLaw`, `m2gmMeasure_isMartingaleLaw` (from `M2GMRealizability`).
3. Global static no-arbitrage (`IsArbitrageFreeCall`) on the entire Hamburger cone:
   `m2gmJumpCall_arbitrageFree`, `m2gmCall_arbitrageFree`.
4. Universal exact 4-moment realizability (`logVar = v ∧ logM3 = m3 ∧ logM4 = m4`)
   with zero fallback to Black-Scholes:
   `m2gmJumpMeasure_moments`, `m2gmMeasure_moments` (from `M2GMRealizability`).
5. Exact recovery (0 pricing error identically) on the compared stochastic-volatility
   domain `svMeasure v η` (`v > 0, 0 < η < 1`) by `m2gmCall`:
   `m2gmMeasure_exact_svMeasure`, `m2gmCall_exact_svMeasure`, `m2gmCall_supPricingError_svMeasure`.
6. Exact recovery (0 pricing error identically) on the compared crash-jump domain
   `jumpMeasure v0 p J` (`v0 > 0, 0 < p < 1/2, J < 0`) by `m2gmJumpCall`:
   `m2gmJumpMeasure_exact_jumpMeasure`, `m2gmJumpCall_exact_jumpMeasure`,
   `m2gmJumpCall_supPricingError_jumpMeasure`.
7. Global no-arbitrage, martingale law, and Gaussian correspondence for any convex
   blend `λ * m2gmCall + (1 - λ) * m2gmJumpCall` (`λ ∈ [0, 1]`):
   `m2gmBlendMeasure_isMartingaleLaw`, `m2gmBlendCall_eq_callPrice`,
   `m2gmCall_convex_mixture_arbitrageFree`, `m2gmBlendCall_gaussian`.
-/

/-! ## 1. Exact Black-Scholes Correspondence at Gaussian Moments -/

lemma m2gmJumpMeasure_gaussian {v : ℝ} (hv : 0 < v) :
    m2gmJumpMeasure v 0 (3 * v ^ 2) = bsMeasure ⟨v, hv.le⟩ := by
  unfold m2gmJumpMeasure
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, sub_self]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal v hv.le)

lemma m2gmMeasure_gaussian {v : ℝ} (hv : 0 < v) :
    m2gmMeasure v 0 (3 * v ^ 2) = bsMeasure ⟨v, hv.le⟩ := by
  unfold m2gmMeasure
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, sub_self, lt_self_iff_false, false_and]
  exact m2gmJumpMeasure_gaussian hv

/-- Exact Black-Scholes correspondence for `m2gmJumpCall` at `(m3 = 0, m4 = 3 v^2)`. -/
theorem m2gmJumpCall_gaussian (S K : ℝ) {v : ℝ} (hv : 0 < v) :
    m2gmJumpCall S K v 0 (3 * v ^ 2) = bsCall S K ⟨v, hv.le⟩ := by
  unfold m2gmJumpCall bsCall
  rw [m2gmJumpMeasure_gaussian hv]

/-- Exact Black-Scholes correspondence for `m2gmCall` at `(m3 = 0, m4 = 3 v^2)`. -/
theorem m2gmCall_gaussian (S K : ℝ) {v : ℝ} (hv : 0 < v) :
    m2gmCall S K v 0 (3 * v ^ 2) = bsCall S K ⟨v, hv.le⟩ := by
  unfold m2gmCall bsCall
  rw [m2gmMeasure_gaussian hv]

/-- Exact equal-weight symmetric mixture identity for `m2gmMeasure` when `m3 = 0` and
`0 < k4 ≤ 3 * v^2`: on the positive-variance financial domain `v > 0` both component variances
`v ± √(k4 / 3)` are nonnegative, while the theorem omits `v > 0` and also holds algebraically
for negative `v` because both sides apply identical `Real.toNNReal` variance clipping. -/
theorem m2gmMeasure_symSV {v k4 : ℝ} (hk4_pos : 0 < k4) (hk4_le : k4 ≤ 3 * v ^ 2) :
    m2gmMeasure v 0 (3 * v ^ 2 + k4) =
      mix2Martingale (1 / 2) 0 0 (v - Real.sqrt (k4 / 3)) (v + Real.sqrt (k4 / 3)) := by
  unfold m2gmMeasure
  dsimp only
  have hk4_eq : 3 * v ^ 2 + k4 - 3 * v ^ 2 = k4 := by ring
  rw [hk4_eq, if_neg (by norm_num), if_pos ⟨hk4_pos, hk4_le⟩]
  exact symLeptoMeasure_half_eq v k4

/-! ## 2 & 3. Global Static No-Arbitrage Across the Entire Hamburger Cone -/

/-- Global static no-arbitrage for `m2gmJumpCall` on the entire Hamburger moment cone. -/
theorem m2gmJumpCall_arbitrageFree {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    IsArbitrageFreeCall (fun S K => m2gmJumpCall S K v m3 m4) :=
  callPrice_arbitrageFree (m2gmJumpMeasure_isMartingaleLaw hv hH)

/-- Global static no-arbitrage for `m2gmCall` on the entire Hamburger moment cone. -/
theorem m2gmCall_arbitrageFree {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    IsArbitrageFreeCall (fun S K => m2gmCall S K v m3 m4) :=
  callPrice_arbitrageFree (m2gmMeasure_isMartingaleLaw hv hH)

/-! ## Helper for Zero Supremum Pricing Error -/

lemma supPricingError_eq_zero_of_eq {C : ℝ → ℝ → ℝ} {μ : Measure ℝ}
    (h : ∀ K : ℝ, 0 < K → C 1 K = callPrice μ 1 K) :
    supPricingError C μ = 0 := by
  unfold supPricingError
  have hset : {e : ℝ | ∃ K : ℝ, 0 < K ∧ e = |C 1 K - callPrice μ 1 K|} = {0} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨K, hK, rfl⟩
      rw [h K hK, sub_self, abs_zero]
    · rintro rfl
      exact ⟨1, zero_lt_one, by rw [h 1 zero_lt_one, sub_self, abs_zero]⟩
  rw [hset, csSup_singleton]

/-! ## 5. Exact Recovery on the Compared Stochastic-Volatility Domain (`svMeasure`, `v > 0, 0 < η < 1`) -/

/-- `m2gmMeasure` recovers `svMeasure v η` identically for every `v > 0, η ∈ (0, 1)`. -/
theorem m2gmMeasure_exact_svMeasure {v η : ℝ} (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) :
    m2gmMeasure (logVar (svMeasure v η)) (logM3 (svMeasure v η)) (logM4 (svMeasure v η)) =
      svMeasure v η := by
  obtain ⟨_, hV, hm3, hm4⟩ := svMeasure_moments hv.le (by linarith) hη1.le
  rw [hV, hm3, hm4]
  set a : ℝ := v * η
  set V : ℝ := v + a ^ 2 / 4
  set m3 : ℝ := -(3 / 2 : ℝ) * a ^ 2
  set m4 : ℝ := 3 * V ^ 2 + 3 * a ^ 2 - a ^ 4 / 8
  set k4 : ℝ := m4 - 3 * V ^ 2
  have ha : 0 < a := mul_pos hv hη0
  have ha_lt_v : a < v := by
    have : v * η < v * 1 := mul_lt_mul_of_pos_left hη1 hv
    simpa [a] using this
  have hm3_ne : m3 ≠ 0 := by
    have : 0 < a ^ 2 := by positivity
    simp only [m3]; linarith
  have hk4_eq : k4 = 3 * a ^ 2 - a ^ 4 / 8 := by simp only [k4, m4]; ring
  have hu : depressedCubicRoot 6 (3 * k4) (m3 ^ 2) = a ^ 2 / 4 := by
    apply depressedCubicRoot_eq_of_root (by norm_num) (sq_pos_of_ne_zero hm3_ne) (by positivity)
    unfold depressedCubic
    rw [hk4_eq]
    simp only [m3]
    ring
  have hsqrt : Real.sqrt (a ^ 2 / 4) = a / 2 := by
    rw [show a ^ 2 / 4 = (a / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hh : m3 / (3 * (a / 2)) = -a := by
    simp only [m3]
    field_simp [ha.ne']
  have hfeas : a ^ 2 / 4 + |-a| ≤ V := by
    rw [abs_neg, abs_of_pos ha]
    simp only [V]
    linarith
  unfold m2gmMeasure
  dsimp only
  change (if m3 ≠ 0 then
    let u := depressedCubicRoot 6 (3 * k4) (m3 ^ 2)
    let h := m3 / (3 * Real.sqrt u)
    if u + |h| ≤ V then skewSVMeasure V k4 m3 else m2gmJumpMeasure V m3 m4
  else if 0 < k4 ∧ k4 ≤ 3 * V ^ 2 then symLeptoMeasure V k4 (1 / 2)
  else m2gmJumpMeasure V m3 m4) = svMeasure v η
  rw [if_pos hm3_ne]
  dsimp only
  rw [hu, hsqrt, hh, if_pos hfeas]
  unfold skewSVMeasure
  dsimp only
  rw [hu, hsqrt, hh]
  have hv1_eq : V - a ^ 2 / 4 - -a = v * (1 + η) := by simp only [V, a]; ring
  have hv2_eq : V - a ^ 2 / 4 + -a = v * (1 - η) := by simp only [V, a]; ring
  rw [hv1_eq, hv2_eq]
  have hv1_nonneg : 0 ≤ v * (1 + η) := mul_nonneg hv.le (by linarith)
  have hv2_nonneg : 0 ≤ v * (1 - η) := mul_nonneg hv.le (by linarith)
  have hdrift : mix2Drift (1 / 2) (-(a / 2)) (a / 2) (v * (1 + η)) (v * (1 - η)) = -v / 2 := by
    unfold mix2Drift
    rw [Real.coe_toNNReal _ hv1_nonneg, Real.coe_toNNReal _ hv2_nonneg]
    have e1 : -(a / 2) + v * (1 + η) / 2 = v / 2 := by simp only [a]; ring
    have e2 : a / 2 + v * (1 - η) / 2 = v / 2 := by simp only [a]; ring
    rw [e1, e2]
    have hsum : (1 - (1 / 2 : ℝ)) * Real.exp (v / 2) + (1 / 2 : ℝ) * Real.exp (v / 2) =
        Real.exp (v / 2) := by ring
    rw [hsum, Real.log_exp]
    ring
  unfold mix2Martingale svMeasure bsMeasure
  dsimp only
  rw [hdrift]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hm1 : -v / 2 + -(a / 2) = -((v * (1 + η)).toNNReal : ℝ) / 2 := by
    rw [Real.coe_toNNReal _ hv1_nonneg]; simp only [a]; ring
  have hm2 : -v / 2 + a / 2 = -((v * (1 - η)).toNNReal : ℝ) / 2 := by
    rw [Real.coe_toNNReal _ hv2_nonneg]; simp only [a]; ring
  rw [h12, hm1, hm2, add_comm]

/-- Exact zero-error pricing of every `svMeasure v η` (`v > 0, η ∈ (0, 1)`) by `m2gmCall`. -/
theorem m2gmCall_exact_svMeasure (S K : ℝ) {v η : ℝ} (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) :
    m2gmCall S K (logVar (svMeasure v η)) (logM3 (svMeasure v η)) (logM4 (svMeasure v η)) =
      callPrice (svMeasure v η) S K := by
  unfold m2gmCall
  rw [m2gmMeasure_exact_svMeasure hv hη0 hη1]

/-- Identically zero worst-case pricing error of `m2gmCall` across the compared SV domain
(`v > 0, 0 < η < 1`). -/
theorem m2gmCall_supPricingError_svMeasure {v η : ℝ} (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) :
    supPricingError
      (fun S K => m2gmCall S K (logVar (svMeasure v η))
        (logM3 (svMeasure v η)) (logM4 (svMeasure v η)))
      (svMeasure v η) = 0 :=
  supPricingError_eq_zero_of_eq fun K _ => m2gmCall_exact_svMeasure 1 K hv hη0 hη1

/-! ## 6. Exact Recovery on the Compared Crash-Jump Domain (`jumpMeasure`, `v0 > 0, 0 < p < 1/2, J < 0`) -/

/-- `m2gmJumpMeasure` recovers `jumpMeasure v0 p J` identically for every
`v0 > 0, p ∈ (0, 1/2), J < 0`. -/
theorem m2gmJumpMeasure_exact_jumpMeasure {v0 p J : ℝ}
    (hv0 : 0 < v0) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hJ : J < 0) :
    m2gmJumpMeasure (logVar (jumpMeasure v0 p J)) (logM3 (jumpMeasure v0 p J))
      (logM4 (jumpMeasure v0 p J)) = jumpMeasure v0 p J := by
  obtain ⟨_, hV, hm3, hm4⟩ := jumpMeasure_moments hv0.le hp0.le (by linarith)
  rw [hV, hm3, hm4]
  set L : ℝ := -J
  set q : ℝ := p * (1 - p)
  set V : ℝ := v0 + q * L ^ 2
  set m3 : ℝ := -q * (1 - 2 * p) * L ^ 3
  set m4 : ℝ := 3 * V ^ 2 + q * (1 - 6 * q) * L ^ 4
  set k4 : ℝ := m4 - 3 * V ^ 2
  have hL : 0 < L := by simp only [L]; linarith
  have hq : 0 < q := mul_pos hp0 (by linarith)
  have h1m2p : 0 < 1 - 2 * p := by linarith
  have hm3_neg : m3 < 0 := by
    have : 0 < q * (1 - 2 * p) * L ^ 3 := by positivity
    simp only [m3]; linarith
  have hm3_ne : m3 ≠ 0 := hm3_neg.ne
  have hk4_eq : k4 = q * (1 - 6 * q) * L ^ 4 := by simp only [k4, m4]; ring
  have hu : depressedCubicRoot 2 k4 (m3 ^ 2) = q * L ^ 2 := by
    apply depressedCubicRoot_eq_of_root (by norm_num) (sq_pos_of_ne_zero hm3_ne) (by positivity)
    unfold depressedCubic
    rw [hk4_eq]
    simp only [m3, q]
    ring
  have hv0_eq : V - q * L ^ 2 = v0 := by simp only [V]; ring
  have hq_rec : (q * L ^ 2) ^ 3 / (4 * (q * L ^ 2) ^ 3 + m3 ^ 2) = q := by
    have hden : 4 * (q * L ^ 2) ^ 3 + m3 ^ 2 = q ^ 2 * L ^ 6 := by
      simp only [m3, q]; ring
    rw [hden]
    field_simp [hq.ne', hL.ne']
  have hp_rec : (1 - Real.sqrt (1 - 4 * q)) / 2 = p := by
    have hsq : 1 - 4 * q = (1 - 2 * p) ^ 2 := by simp only [q]; ring
    rw [hsq, Real.sqrt_sq h1m2p.le]
    ring
  have hd_rec : (if m3 < 0 then (-1 : ℝ) else 1) * Real.sqrt (q * L ^ 2 / q) = J := by
    rw [if_pos hm3_neg, mul_div_cancel_left₀ (L ^ 2) hq.ne', Real.sqrt_sq hL.le]
    simp only [L]; ring
  unfold m2gmJumpMeasure
  dsimp only
  change (if m3 ≠ 0 then skewJumpMeasure V k4 m3
    else if k4 = 0 then bsMeasure V.toNNReal
    else if 0 < k4 then symLeptoMeasure V k4 (3 * V ^ 2 / (3 * V ^ 2 + 2 * k4))
    else symPlatyMeasure V k4) = jumpMeasure v0 p J
  rw [if_pos hm3_ne]
  unfold skewJumpMeasure
  dsimp only
  rw [hu, hv0_eq, hq_rec, hp_rec, hd_rec]
  have hdrift : mix2Drift p (-p * J) ((1 - p) * J) v0 v0 = p * J + jumpDrift v0 p J := by
    unfold mix2Drift jumpDrift
    rw [Real.coe_toNNReal v0 hv0.le]
    have harg :
        (1 - p) * Real.exp (-p * J + v0 / 2) + p * Real.exp ((1 - p) * J + v0 / 2) =
          Real.exp (-p * J + v0 / 2) * ((1 - p) + p * Real.exp J) := by
      have hexp : Real.exp ((1 - p) * J + v0 / 2) =
          Real.exp (-p * J + v0 / 2) * Real.exp J := by
        rw [show (1 - p) * J + v0 / 2 = (-p * J + v0 / 2) + J by ring, Real.exp_add]
      rw [hexp]
      ring
    have hpos : 0 < (1 - p) + p * Real.exp J := by
      have : 0 ≤ p * Real.exp J := mul_nonneg hp0.le (Real.exp_pos J).le
      linarith
    rw [harg, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    ring
  unfold mix2Martingale jumpMeasure
  dsimp only
  rw [hdrift]
  have hm1 : p * J + jumpDrift v0 p J + -p * J = jumpDrift v0 p J := by ring
  have hm2 : p * J + jumpDrift v0 p J + (1 - p) * J = jumpDrift v0 p J + J := by ring
  rw [hm1, hm2]

/-- Exact zero-error pricing of every `jumpMeasure v0 p J` (`v0 > 0, p ∈ (0, 1/2), J < 0`)
by `m2gmJumpCall`. -/
theorem m2gmJumpCall_exact_jumpMeasure (S K : ℝ) {v0 p J : ℝ}
    (hv0 : 0 < v0) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hJ : J < 0) :
    m2gmJumpCall S K (logVar (jumpMeasure v0 p J)) (logM3 (jumpMeasure v0 p J))
      (logM4 (jumpMeasure v0 p J)) = callPrice (jumpMeasure v0 p J) S K := by
  unfold m2gmJumpCall
  rw [m2gmJumpMeasure_exact_jumpMeasure hv0 hp0 hp1 hJ]

/-- Identically zero worst-case pricing error of `m2gmJumpCall` across the compared crash-jump
domain (`v0 > 0, 0 < p < 1/2, J < 0`). -/
theorem m2gmJumpCall_supPricingError_jumpMeasure {v0 p J : ℝ}
    (hv0 : 0 < v0) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hJ : J < 0) :
    supPricingError
      (fun S K => m2gmJumpCall S K (logVar (jumpMeasure v0 p J))
        (logM3 (jumpMeasure v0 p J)) (logM4 (jumpMeasure v0 p J)))
      (jumpMeasure v0 p J) = 0 :=
  supPricingError_eq_zero_of_eq fun K _ => m2gmJumpCall_exact_jumpMeasure 1 K hv0 hp0 hp1 hJ

/-! ## 7. Convex Blend of `m2gmCall` and `m2gmJumpCall` -/

/-- Any convex combination `λ * m2gmMeasure + (1 - λ) * m2gmJumpMeasure` (`λ ∈ [0, 1]`)
is an exact martingale law on the entire Hamburger moment cone. -/
theorem m2gmBlendMeasure_isMartingaleLaw {lam v m3 m4 : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hv : 0 < v) (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    IsMartingaleLaw (m2gmBlendMeasure lam v m3 m4) :=
  mix_isMartingaleLaw hlam0 (by linarith) (by ring)
    (m2gmMeasure_isMartingaleLaw hv hH)
    (m2gmJumpMeasure_isMartingaleLaw hv hH)

/-- The convex call blend equals the risk-neutral call price under `m2gmBlendMeasure`. -/
theorem m2gmBlendCall_eq_callPrice {lam S K v m3 m4 : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hv : 0 < v) (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    m2gmBlendCall lam S K v m3 m4 = callPrice (m2gmBlendMeasure lam v m3 m4) S K := by
  unfold m2gmBlendCall m2gmBlendMeasure m2gmCall m2gmJumpCall callPrice
  rw [integral_add_smul hlam0 (by linarith)
    (integrable_payoff (m2gmMeasure_isMartingaleLaw hv hH) S K)
    (integrable_payoff (m2gmJumpMeasure_isMartingaleLaw hv hH) S K)]

/-- Any convex blend `λ * m2gmCall + (1 - λ) * m2gmJumpCall` (`λ ∈ [0, 1]`) is globally
statically arbitrage-free on the entire Hamburger moment cone. -/
theorem m2gmCall_convex_mixture_arbitrageFree {lam v m3 m4 : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hv : 0 < v) (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    IsArbitrageFreeCall
      (fun S K => lam * m2gmCall S K v m3 m4 + (1 - lam) * m2gmJumpCall S K v m3 m4) := by
  have heq :
      (fun S K => lam * m2gmCall S K v m3 m4 + (1 - lam) * m2gmJumpCall S K v m3 m4) =
      (fun S K => callPrice (m2gmBlendMeasure lam v m3 m4) S K) := by
    funext S K
    exact m2gmBlendCall_eq_callPrice hlam0 hlam1 hv hH
  rw [heq]
  exact callPrice_arbitrageFree (m2gmBlendMeasure_isMartingaleLaw hlam0 hlam1 hv hH)

/-- Any affine/convex blend of `m2gmCall` and `m2gmJumpCall` recovers exact Black-Scholes
at Gaussian moments `(m3 = 0, m4 = 3 v^2)`. -/
theorem m2gmBlendCall_gaussian {lam : ℝ} (S K : ℝ) {v : ℝ} (hv : 0 < v) :
    lam * m2gmCall S K v 0 (3 * v ^ 2) + (1 - lam) * m2gmJumpCall S K v 0 (3 * v ^ 2) =
      bsCall S K ⟨v, hv.le⟩ := by
  rw [m2gmCall_gaussian S K hv, m2gmJumpCall_gaussian S K hv]
  ring

/-! ## 8. Globally Regularized Coupled-Cubic Universal M2GM (`m2gmRegMeasure` / `m2gmRegCall`) -/

lemma m2gmRegMeasure_gaussian {v : ℝ} (hv : 0 < v) :
    m2gmRegMeasure v 0 (3 * v ^ 2) = bsMeasure ⟨v, hv.le⟩ := by
  unfold m2gmRegMeasure
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, sub_self]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal v hv.le)

/-- Exact Black-Scholes correspondence for `m2gmRegCall` at `(m3 = 0, m4 = 3 v^2)`. -/
theorem m2gmRegCall_gaussian (S K : ℝ) {v : ℝ} (hv : 0 < v) :
    m2gmRegCall S K v 0 (3 * v ^ 2) = bsCall S K ⟨v, hv.le⟩ := by
  unfold m2gmRegCall bsCall
  rw [m2gmRegMeasure_gaussian hv]

/-- Exact risk-neutral martingale law for `m2gmRegMeasure` across the entire Hamburger cone. -/
theorem m2gmRegMeasure_isMartingaleLaw {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    IsMartingaleLaw (m2gmRegMeasure v m3 m4) := by
  unfold m2gmRegMeasure
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  by_cases hm3 : m3 ≠ 0
  · rw [if_pos hm3]
    have hH' : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hH hv.le
      have hcancel : v * (m3 ^ 2 / v + v ^ 2) = m3 ^ 2 + v ^ 3 := by
        field_simp [hv.ne']
      rw [hcancel] at hmul
      simp only [k4]; nlinarith
    exact skewRegMeasure_isMartingaleLaw hv hm3 hH'
  · rw [if_neg hm3]
    by_cases hk0 : k4 = 0
    · rw [if_pos hk0]
      exact bsMeasure_isMartingaleLaw _
    · rw [if_neg hk0]
      by_cases hkpos : 0 < k4
      · rw [if_pos hkpos]
        have hr_pos : 0 < Real.sqrt (3 * k4) / v :=
          div_pos (Real.sqrt_pos.mpr (by linarith)) hv
        obtain ⟨_, _, _, _, _, _, _, hp_pos, hp_lt, _⟩ := regS2_props hr_pos
        exact symLeptoMeasure_isMartingaleLaw hp_pos.le (by linarith)
      · rw [if_neg hkpos]
        exact symPlatyMeasure_isMartingaleLaw v k4

/-- Global static no-arbitrage for `m2gmRegCall` on the entire Hamburger moment cone. -/
theorem m2gmRegCall_arbitrageFree {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    IsArbitrageFreeCall (fun S K => m2gmRegCall S K v m3 m4) :=
  callPrice_arbitrageFree (m2gmRegMeasure_isMartingaleLaw hv hH)

/-- Universal exact 4-moment realizability for `m2gmRegMeasure` across the entire Hamburger cone
(zero fallback to Black-Scholes). -/
theorem m2gmRegMeasure_moments {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    logVar (m2gmRegMeasure v m3 m4) = v ∧
    logM3 (m2gmRegMeasure v m3 m4) = m3 ∧
    logM4 (m2gmRegMeasure v m3 m4) = m4 := by
  unfold m2gmRegMeasure
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  have hm4_eq : 3 * v ^ 2 + k4 = m4 := by simp only [k4]; ring
  by_cases hm3 : m3 ≠ 0
  · rw [if_pos hm3]
    have hH' : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hH hv.le
      have hcancel : v * (m3 ^ 2 / v + v ^ 2) = m3 ^ 2 + v ^ 3 := by
        field_simp [hv.ne']
      rw [hcancel] at hmul
      simp only [k4]; nlinarith
    obtain ⟨h1, h2, h3⟩ := skewRegMeasure_moments hv hm3 hH'
    exact ⟨h1, h2, h3.trans hm4_eq⟩
  · rw [if_neg hm3]
    have hm3_zero : m3 = 0 := not_ne_iff.mp hm3
    by_cases hk0 : k4 = 0
    · rw [if_pos hk0]
      obtain ⟨h1, h2, h3⟩ := bsMeasure_moments hv.le
      refine ⟨h1, h2.trans hm3_zero.symm, ?_⟩
      rw [h3]; linarith [hm4_eq, hk0]
    · rw [if_neg hk0]
      by_cases hkpos : 0 < k4
      · rw [if_pos hkpos]
        set r := Real.sqrt (3 * k4) / v
        have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (by linarith)) hv
        obtain ⟨hs2_pos, hs1_pos, hs1s2, _, hr_lt_s2, _, _, hp_pos, hp_lt, h1mp⟩ :=
          regS2_props hr_pos
        set s2 := regS2 r
        set s1 := 1 / s2
        set p := s1 / (s1 + s2)
        have hD : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
        have hr_sq : r ^ 2 = 3 * k4 / v ^ 2 := by
          simp only [r]
          rw [div_pow, Real.sq_sqrt (by linarith)]
        have hs2_sq_v2 : 3 * k4 < s2 ^ 2 * v ^ 2 := by
          have hr2_lt : r ^ 2 < s2 ^ 2 := by nlinarith
          have hmul := mul_lt_mul_of_pos_right hr2_lt (sq_pos_of_pos hv)
          rw [hr_sq, div_mul_cancel₀ _ (sq_pos_of_pos hv).ne'] at hmul
          exact hmul
        have hfeas : p * k4 ≤ 3 * (1 - p) * v ^ 2 := by
          rw [h1mp]
          simp only [p]
          have hdiff :
              3 * (s2 / (s1 + s2)) * v ^ 2 - s1 / (s1 + s2) * k4 =
                (3 * s2 ^ 2 * v ^ 2 - k4) / (s2 * (s1 + s2)) := by
            have h1 : s1 = 1 / s2 := rfl
            rw [h1]
            field_simp [hs2_pos.ne', hD.ne']
          have hnum_pos : 0 < 3 * s2 ^ 2 * v ^ 2 - k4 := by linarith
          have hden_pos : 0 < s2 * (s1 + s2) := mul_pos hs2_pos hD
          have : 0 < (3 * s2 ^ 2 * v ^ 2 - k4) / (s2 * (s1 + s2)) :=
            div_pos hnum_pos hden_pos
          linarith
        obtain ⟨h1, h2, h3⟩ := symLeptoMeasure_moments hv hkpos hp_pos (by linarith) hfeas
        exact ⟨h1, h2.trans hm3_zero.symm, h3.trans hm4_eq⟩
      · rw [if_neg hkpos]
        have hk_neg : k4 < 0 := lt_of_le_of_ne (le_of_not_gt hkpos) hk0
        have hH_platy : -2 * v ^ 2 ≤ k4 := by
          rw [hm3_zero] at hH
          simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add] at hH
          simp only [k4]; linarith
        obtain ⟨h1, h2, h3⟩ := symPlatyMeasure_moments hv hk_neg hH_platy
        exact ⟨h1, h2.trans hm3_zero.symm, h3.trans hm4_eq⟩

/-- Exact non-explosive component-2 martingale exponent bound for negative skew (`m3 < 0`):
`μ₂ + v₂ / 2 ≤ v / 2` everywhere in the negative-skew Hamburger cone, ruling out
variance-exponent blowup in heavy-tail equity/SV regimes. -/
theorem m2gmReg_negSkew_exp_bound {v m3 m4 : ℝ} (hv : 0 < v) (hm3 : m3 < 0)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    let k4 := m4 - 3 * v ^ 2
    regMu2 v k4 m3 + regV2 v k4 m3 / 2 ≤ v / 2 := by
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  have hm3_ne : m3 ≠ 0 := hm3.ne
  have hm3_abs : 0 < |m3| := abs_pos.mpr hm3_ne
  have hH' : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hH hv.le
    have hcancel : v * (m3 ^ 2 / v + v ^ 2) = m3 ^ 2 + v ^ 3 := by
      field_simp [hv.ne']
    rw [hcancel] at hmul
    simp only [k4]; nlinarith
  obtain ⟨_, _, ⟨hu_pos, _, huStar_le_3u, _⟩, hr_pos, _, _⟩ :=
    skewRegMeasure_params hv hm3_ne hH'
  obtain ⟨hs2_pos, _, _, _, _, _, _, _, _, _⟩ := regS2_props hr_pos
  set uStar := depressedCubicRoot 2 k4 (m3 ^ 2)
  set lam := regLam v k4 m3
  set u := regU v k4 m3
  set r := regR v k4 m3
  set s2 := regS2 r
  set y := (1 - lam) * (|m3| / Real.sqrt u) / 3
  have hsqrt_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlam_ge : 1 - 2 * uStar / |m3| ≤ lam := by
    simp only [lam, regLam, if_pos hm3]
    exact le_trans (le_max_right 0 _) (le_max_right _ _)
  have h1mlam : 1 - lam ≤ 2 * uStar / |m3| := by linarith
  have hy_le : y ≤ 2 * Real.sqrt u := by
    have h1 : y ≤ (2 * uStar / |m3|) * (|m3| / Real.sqrt u) / 3 := by
      simp only [y]
      have hfac : 0 ≤ |m3| / Real.sqrt u := div_nonneg hm3_abs.le hsqrt_u.le
      have := mul_le_mul_of_nonneg_right h1mlam hfac
      linarith
    have h2 : (2 * uStar / |m3|) * (|m3| / Real.sqrt u) / 3 = 2 * uStar / (3 * Real.sqrt u) := by
      field_simp [hm3_abs.ne', hsqrt_u.ne']
    have h3 : 2 * uStar / (3 * Real.sqrt u) ≤ 2 * (3 * u) / (3 * Real.sqrt u) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h4 : 2 * (3 * u) / (3 * Real.sqrt u) = 2 * Real.sqrt u := by
      rw [div_eq_iff (by positivity : (3 : ℝ) * Real.sqrt u ≠ 0)]
      linear_combination 6 * (Real.sq_sqrt hu_pos.le).symm
    linarith
  have hmu2_eq : regMu2 v k4 m3 = -s2 * Real.sqrt u := by
    unfold regMu2
    dsimp only
    rw [if_pos hm3]
    simp only [s2, r, u]; ring
  have hv2_eq : regV2 v k4 m3 = v - u + s2 * y := rfl
  rw [hmu2_eq, hv2_eq]
  have hterm : s2 * (y - 2 * Real.sqrt u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs2_pos.le (by linarith)
  linarith

/-- Linear-in-`m3` upward shift bound (`0 < μ₂ ≤ m3 * (3 / v + 1 / √k4)`) for every
positive-skew leptokurtic Hamburger-cone state (`v > 0, m3 > 0, k4 = m4 - 3 * v^2 > 0,
m3^2 / v + v^2 ≤ m4`), yielding linear decay `μ₂ = O(m3) → 0+` as `m3 → 0+` at fixed
`v > 0, k4 > 0` and formally resolving the classical EQMOM `m3 → 0+` singularity
(`d ≈ k4 / m3 → +∞`) at fixed `v > 0, k4 > 0`. -/
theorem m2gmReg_posSkew_shift_bound {v m3 m4 : ℝ} (hv : 0 < v) (hm3 : 0 < m3)
    (hk4 : 0 < m4 - 3 * v ^ 2) (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    let k4 := m4 - 3 * v ^ 2
    0 < regMu2 v k4 m3 ∧ regMu2 v k4 m3 ≤ m3 * (3 / v + 1 / Real.sqrt k4) := by
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  have hm3_ne : m3 ≠ 0 := hm3.ne'
  have hH' : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hH hv.le
    have hcancel : v * (m3 ^ 2 / v + v ^ 2) = m3 ^ 2 + v ^ 3 := by
      field_simp [hv.ne']
    rw [hcancel] at hmul
    simp only [k4]; nlinarith
  obtain ⟨⟨huStar_pos, huStar_le_v, _⟩, ⟨_, hlam_le, _⟩,
      ⟨hu_pos, _, huStar_le_3u, hu_eq⟩, hr_pos, _, _⟩ :=
    skewRegMeasure_params hv hm3_ne hH'
  obtain ⟨hs2_pos, _, _, _, _, hs2_le, _, _, _, _⟩ := regS2_props hr_pos
  set uStar := depressedCubicRoot 2 k4 (m3 ^ 2)
  set lam := regLam v k4 m3
  set u := regU v k4 m3
  set r := regR v k4 m3
  set s2 := regS2 r
  have hsqrt_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsqrt_k4 : 0 < Real.sqrt k4 := Real.sqrt_pos.mpr hk4
  have hmu2_eq : regMu2 v k4 m3 = s2 * Real.sqrt u := by
    unfold regMu2
    dsimp only
    rw [if_neg (not_lt.mpr hm3.le)]
    simp only [s2, r, u]; ring
  rw [hmu2_eq]
  refine ⟨mul_pos hs2_pos hsqrt_u, ?_⟩
  have hstep1 : s2 * Real.sqrt u ≤ r * Real.sqrt u + Real.sqrt u := by
    nlinarith [mul_le_mul_of_nonneg_right hs2_le hsqrt_u.le]
  have hru_sqrt : r * Real.sqrt u = lam * m3 / u := by
    have hr_def : r = lam * (|m3| / Real.sqrt u) / u := rfl
    rw [hr_def, abs_of_pos hm3]
    field_simp [hsqrt_u.ne', hu_pos.ne']
  have hlam_eq : lam = uStar / (3 * v - 2 * uStar) := by
    simp only [lam, regLam, if_neg (not_lt.mpr hm3.le)]
    rfl
  have hlam_le_3uv : lam ≤ 3 * u / v := by
    rw [hlam_eq]
    have h1 : uStar / (3 * v - 2 * uStar) ≤ uStar / v :=
      div_le_div_of_nonneg_left huStar_pos.le hv (by linarith)
    have h2 : uStar / v ≤ 3 * u / v := div_le_div_of_nonneg_right huStar_le_3u hv.le
    exact h1.trans h2
  have hterm1 : lam * m3 / u ≤ 3 * m3 / v := by
    have hmul := mul_le_mul_of_nonneg_right hlam_le_3uv (div_nonneg hm3.le hu_pos.le)
    have hsimp1 : lam * (m3 / u) = lam * m3 / u := by ring
    have hsimp2 : 3 * u / v * (m3 / u) = 3 * m3 / v := by
      field_simp [hu_pos.ne', hv.ne']
    linarith
  have hterm2 : Real.sqrt u ≤ m3 / Real.sqrt k4 := by
    have hpoly_hi : 1 + 4 * lam - 2 * lam ^ 2 ≤ 3 := by
      have : 3 - (1 + 4 * lam - 2 * lam ^ 2) = 2 * (1 - lam) ^ 2 := by ring
      nlinarith [sq_nonneg (1 - lam)]
    have hu3_pos : 0 < 6 * u ^ 3 := by positivity
    have hk4u_le : k4 * u ≤ m3 ^ 2 := by nlinarith
    have hsq : (Real.sqrt u * Real.sqrt k4) ^ 2 ≤ m3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hu_pos.le, Real.sq_sqrt hk4.le]
      linarith
    have hprod_le : Real.sqrt u * Real.sqrt k4 ≤ m3 := by
      have hnn : 0 ≤ Real.sqrt u * Real.sqrt k4 := mul_nonneg hsqrt_u.le hsqrt_k4.le
      nlinarith
    exact (le_div_iff₀ hsqrt_k4).mpr hprod_le
  have hrhs_eq : 3 * m3 / v + m3 / Real.sqrt k4 = m3 * (3 / v + 1 / Real.sqrt k4) := by ring
  linarith

/-- Supporting regularity theorem (strict-interior positive weights and variances): at every
strict-interior Hamburger-cone point `v > 0`, `m3^2 / v + v^2 < m4`, the regularized
two-Gaussian mixture `m2gmRegMeasure v m3 m4` equals `mix2Martingale p μ₁ μ₂ v₁ v₂` with
strictly positive weights (`0 < p < 1`) and strictly positive component variances
(`0 < v₁ ∧ 0 < v₂`) across all four branches (at Gaussian moments `m3 = 0, m4 = 3 * v^2`,
the two components coincide with `p = 1/2, μ₁ = μ₂ = 0, v₁ = v₂ = v`). -/
theorem m2gmRegMeasure_strictInterior_pos {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 < m4) :
    ∃ p μ₁ μ₂ v₁ v₂ : ℝ,
      0 < p ∧ p < 1 ∧ 0 < v₁ ∧ 0 < v₂ ∧
      m2gmRegMeasure v m3 m4 = mix2Martingale p μ₁ μ₂ v₁ v₂ := by
  unfold m2gmRegMeasure
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  by_cases hm3 : m3 ≠ 0
  · rw [if_pos hm3]
    unfold skewRegMeasure
    dsimp only
    have hH' : m3 ^ 2 < v * (k4 + 2 * v ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left hH hv
      have hcancel : v * (m3 ^ 2 / v + v ^ 2) = m3 ^ 2 + v ^ 3 := by
        field_simp [hv.ne']
      rw [hcancel] at hmul
      simp only [k4]; nlinarith
    obtain ⟨hp_pos, hp_lt, hv1_pos, hv2_pos⟩ :=
      skewRegMeasure_strictInterior_pos hv hm3 hH'
    exact ⟨_, _, _, _, _, hp_pos, hp_lt, hv1_pos, hv2_pos, rfl⟩
  · rw [if_neg hm3]
    have hm3_zero : m3 = 0 := not_ne_iff.mp hm3
    by_cases hk0 : k4 = 0
    · rw [if_pos hk0]
      refine ⟨1 / 2, 0, 0, v, v, by norm_num, by norm_num, hv, hv, ?_⟩
      symm
      unfold bsMeasure mix2Martingale mix2Drift
      dsimp only
      have htoNN : (Real.toNNReal v : ℝ) = v := Real.coe_toNNReal v hv.le
      have harg :
          (1 - (1 / 2 : ℝ)) * Real.exp (0 + (Real.toNNReal v : ℝ) / 2) +
            (1 / 2) * Real.exp (0 + (Real.toNNReal v : ℝ) / 2) =
              Real.exp (v / 2) := by
        rw [htoNN]; ring
      rw [harg, Real.log_exp]
      have hmean : -(v / 2) + 0 = -(Real.toNNReal v : ℝ) / 2 := by
        rw [htoNN]; ring
      rw [hmean, ← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      have hone : (1 - (1 / 2 : ℝ)) + 1 / 2 = 1 := by norm_num
      rw [hone, ENNReal.ofReal_one, one_smul]
    · rw [if_neg hk0]
      by_cases hkpos : 0 < k4
      · rw [if_pos hkpos]
        unfold symLeptoMeasure
        dsimp only
        set r := Real.sqrt (3 * k4) / v
        have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (by linarith)) hv
        obtain ⟨hs2_pos, hs1_pos, _, _, hr_lt_s2, _, _, hp_pos, hp_lt, h1mp⟩ :=
          regS2_props hr_pos
        set s2 := regS2 r
        set s1 := 1 / s2
        set p := s1 / (s1 + s2)
        have hD : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
        have hr_sq : r ^ 2 = 3 * k4 / v ^ 2 := by
          simp only [r]
          rw [div_pow, Real.sq_sqrt (by linarith)]
        have hs2_sq_v2 : 3 * k4 < s2 ^ 2 * v ^ 2 := by
          have hr2_lt : r ^ 2 < s2 ^ 2 := by nlinarith
          have hmul := mul_lt_mul_of_pos_right hr2_lt (sq_pos_of_pos hv)
          rw [hr_sq, div_mul_cancel₀ _ (sq_pos_of_pos hv).ne'] at hmul
          exact hmul
        have hfeas_strict : p * k4 < 3 * (1 - p) * v ^ 2 := by
          rw [h1mp]
          simp only [p]
          have hdiff :
              3 * (s2 / (s1 + s2)) * v ^ 2 - s1 / (s1 + s2) * k4 =
                (3 * s2 ^ 2 * v ^ 2 - k4) / (s2 * (s1 + s2)) := by
            have h1 : s1 = 1 / s2 := rfl
            rw [h1]
            field_simp [hs2_pos.ne', hD.ne']
          have hnum_pos : 0 < 3 * s2 ^ 2 * v ^ 2 - k4 := by linarith
          have hden_pos : 0 < s2 * (s1 + s2) := mul_pos hs2_pos hD
          have : 0 < (3 * s2 ^ 2 * v ^ 2 - k4) / (s2 * (s1 + s2)) :=
            div_pos hnum_pos hden_pos
          linarith
        set Δ := Real.sqrt (k4 / (3 * p * (1 - p)))
        have h1mp_pos : 0 < 1 - p := by linarith
        have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (div_pos hkpos (by positivity))
        have hpΔ_lt : p * Δ < v := by
          have hsq : (p * Δ) ^ 2 < v ^ 2 := by
            rw [mul_pow]
            simp only [Δ]
            rw [Real.sq_sqrt (div_nonneg hkpos.le (by positivity))]
            have hsimp : p ^ 2 * (k4 / (3 * p * (1 - p))) = p * k4 / (3 * (1 - p)) := by
              field_simp [hp_pos.ne', h1mp_pos.ne']
            rw [hsimp, div_lt_iff₀ (by positivity : 0 < 3 * (1 - p))]
            linarith
          nlinarith [mul_nonneg hp_pos.le hΔ_pos.le]
        have hv2_pos : 0 < v + (1 - p) * Δ := by nlinarith
        exact ⟨p, 0, 0, v - p * Δ, v + (1 - p) * Δ, hp_pos, by linarith, by linarith, hv2_pos, rfl⟩
      · rw [if_neg hkpos]
        unfold symPlatyMeasure
        dsimp only
        have hk_neg : k4 < 0 := lt_of_le_of_ne (le_of_not_gt hkpos) hk0
        have hH_strict : -2 * v ^ 2 < k4 := by
          rw [hm3_zero] at hH
          simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add] at hH
          simp only [k4]; linarith
        have hlt : -k4 / 2 < v ^ 2 := by linarith
        have hu_lt : Real.sqrt (-k4 / 2) < v := by
          have hsq : (Real.sqrt (-k4 / 2)) ^ 2 < v ^ 2 := by
            rw [Real.sq_sqrt (by linarith)]; exact hlt
          nlinarith [Real.sqrt_nonneg (-k4 / 2)]
        exact ⟨1 / 2, -Real.sqrt (Real.sqrt (-k4 / 2)), Real.sqrt (Real.sqrt (-k4 / 2)),
          v - Real.sqrt (-k4 / 2), v - Real.sqrt (-k4 / 2),
          by norm_num, by norm_num, by linarith, by linarith, rfl⟩

end FourMomentOptionPricing
