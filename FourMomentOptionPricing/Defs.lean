/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Trusted Definitions for `FourMomentOptionPricing`

Single source of truth for all risk-neutral market laws, static no-arbitrage axioms,
moment-band envelope operators, parameter spaces, compatibility predicates, and universal
2-component martingale Gaussian mixture (`M2GM`) definitions shared verbatim with
`Challenge.lean`. Generated and checked by AI systems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace FourMomentOptionPricing

/-! ## Section 1. Core Risk-Neutral Laws, Moments, and Static No-Arbitrage -/

/-- Risk-neutral Black-Scholes log-return measure `N(-v/2, v)` with `E[exp X] = 1`. -/
noncomputable def bsMeasure (v : NNReal) : Measure ℝ :=
  gaussianReal (-(v : ℝ) / 2) v

/-- Risk-neutral European call price in forward measure (`r = 0` WLOG by discounting). -/
noncomputable def callPrice (μ : Measure ℝ) (S K : ℝ) : ℝ :=
  ∫ x, max (S * Real.exp x - K) 0 ∂μ

/-- Exact continuous-time Black-Scholes European call price at total variance `v = σ² T`. -/
noncomputable def bsCall (S K : ℝ) (v : NNReal) : ℝ :=
  callPrice (bsMeasure v) S K

/-- Risk-neutral log-return mean, variance, third central moment, and fourth central moment. -/
noncomputable def logMean (μ : Measure ℝ) : ℝ :=
  ∫ x, x ∂μ

noncomputable def logVar (μ : Measure ℝ) : ℝ :=
  ∫ x, (x - logMean μ) ^ 2 ∂μ

noncomputable def logM3 (μ : Measure ℝ) : ℝ :=
  ∫ x, (x - logMean μ) ^ 3 ∂μ

noncomputable def logM4 (μ : Measure ℝ) : ℝ :=
  ∫ x, (x - logMean μ) ^ 4 ∂μ

/-- Four weak one-maturity call-surface no-arbitrage axioms for `(S, K) ↦ C S K`:
payoff bounds `max (S - K) 0 ≤ C S K ≤ S`, positive homogeneity, strike monotonicity, and
strike convexity. Note that the weak upper bound `C S K ≤ S` permits the degenerate boundary
surface `C(S, K) = S` (unlike explicit probability-measure expectations such as `callPrice μ`
for an `IsMartingaleLaw μ`, which additionally satisfy distributional foundations and decay as
`K → ∞`). -/
def IsArbitrageFreeCall (C : ℝ → ℝ → ℝ) : Prop :=
  (∀ S K : ℝ, 0 < S → 0 < K → max (S - K) 0 ≤ C S K ∧ C S K ≤ S) ∧
  (∀ lam S K : ℝ, 0 < lam → 0 < S → 0 < K → C (lam * S) (lam * K) = lam * C S K) ∧
  (∀ S K₁ K₂ : ℝ, 0 < S → 0 < K₁ → K₁ ≤ K₂ → C S K₂ ≤ C S K₁) ∧
  (∀ S : ℝ, 0 < S → ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun K => C S K))

/-- Worst-case call-surface pricing error (supremum over all positive strikes at spot `S = 1`). -/
noncomputable def supPricingError (C : ℝ → ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  sSup {e : ℝ | ∃ K : ℝ, 0 < K ∧ e = |C 1 K - callPrice μ 1 K|}

/-- Family 1: 2-regime stochastic-volatility martingale mixture (`η ∈ (0, 1)`). -/
noncomputable def svMeasure (v η : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • bsMeasure (Real.toNNReal (v * (1 - η))) +
  ENNReal.ofReal (1 / 2) • bsMeasure (Real.toNNReal (v * (1 + η)))

/-- Exact martingale drift compensation for a 1-jump Merton-type Gaussian mixture. -/
noncomputable def jumpDrift (v0 p J : ℝ) : ℝ :=
  -(v0 / 2) - Real.log ((1 - p) + p * Real.exp J)

/-- Family 2: Asymmetric crash-jump martingale mixture (`J < 0`, `p ∈ (0, 1)`). -/
noncomputable def jumpMeasure (v0 p J : ℝ) : Measure ℝ :=
  let c := jumpDrift v0 p J
  ENNReal.ofReal (1 - p) • gaussianReal c (Real.toNNReal v0) +
  ENNReal.ofReal p • gaussianReal (c + J) (Real.toNNReal v0)

/-- Exact martingale drift compensation for the 3-regime multi-scale SV + crash-jump mixture. -/
noncomputable def multiScaleDrift (v η J : ℝ) : ℝ :=
  -Real.log (
    (1 / 2 : ℝ) * Real.exp (v / 2) +
    (1 / 4 : ℝ) * Real.exp (J + v * (1 + η) / 2) +
    (1 / 4 : ℝ) * Real.exp (-(J / 2) + v * (1 - η / 2) / 2))

/-- Family 3: 3-regime multi-scale stochastic-volatility + asymmetric crash-jump martingale law. -/
noncomputable def multiScaleMeasure (v η J : ℝ) : Measure ℝ :=
  let c := multiScaleDrift v η J
  ENNReal.ofReal (1 / 2) • gaussianReal c (Real.toNNReal v) +
  ENNReal.ofReal (1 / 4) • gaussianReal (c + J) (Real.toNNReal (v * (1 + η))) +
  ENNReal.ofReal (1 / 4) • gaussianReal (c - J / 2) (Real.toNNReal (v * (1 - η / 2)))

/-- Non-Gaussian benchmark market class of terminal log-return laws for one-period
risk-neutral martingale pricing spanning the three closed parameter boxes (`svMeasure`,
`jumpMeasure`, and `multiScaleMeasure`). -/
def InMarketClass (μ : Measure ℝ) : Prop :=
  (∃ v η : ℝ, (1 / 25 : ℝ) ≤ v ∧ v ≤ 1 ∧ (1 / 5 : ℝ) ≤ η ∧ η ≤ 4 / 5 ∧
    μ = svMeasure v η) ∨
  (∃ v0 p J : ℝ, (1 / 25 : ℝ) ≤ v0 ∧ v0 ≤ 1 ∧ (1 / 20 : ℝ) ≤ p ∧ p ≤ 1 / 5 ∧
    (-1 / 2 : ℝ) ≤ J ∧ J ≤ -1 / 10 ∧ μ = jumpMeasure v0 p J) ∨
  (∃ v η J : ℝ, (1 / 25 : ℝ) ≤ v ∧ v ≤ 1 ∧ (1 / 5 : ℝ) ≤ η ∧ η ≤ 4 / 5 ∧
    (-1 / 2 : ℝ) ≤ J ∧ J ≤ -1 / 10 ∧ μ = multiScaleMeasure v η J)

/-- Risk-neutral martingale log-return law: probability measure with `E[e^X] = 1`. -/
structure IsMartingaleLaw (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  integrable_exp : Integrable (fun x => Real.exp x) μ
  integral_exp : ∫ x, Real.exp x ∂μ = 1

/-! ## Section 2. Moment-Band Envelope & Cross-Family Compatibility Definitions -/

namespace MomentBands

variable {ι : Type*} (C : ι → ℝ → ℝ → ℝ) (r : ι → ℝ)

def lowerPrices (k : ℝ) : Set ℝ :=
  insert (max (1 - k) 0) (Set.range (fun i => C i 1 k - r i))

noncomputable def lowerPrice (k : ℝ) : ℝ := sSup (lowerPrices C r k)

noncomputable def surface (C : ι → ℝ → ℝ → ℝ) (r : ι → ℝ) (S K : ℝ) :=
  S * lowerPrice C r (K / S)

end MomentBands

abbrev VarianceParam := Set.Icc (1 / 25 : ℝ) 1
abbrev SpreadParam := Set.Icc (1 / 5 : ℝ) (4 / 5)
abbrev WeightParam := Set.Icc (1 / 20 : ℝ) (1 / 5)
abbrev JumpParam := Set.Icc (-1 / 2 : ℝ) (-1 / 10)

structure VolatilityParams where
  v : VarianceParam
  η : SpreadParam

structure JumpParams where
  v : VarianceParam
  p : WeightParam
  J : JumpParam

structure MultiParams where
  v : VarianceParam
  η : SpreadParam
  J : JumpParam

noncomputable def VolatilityParams.law (a : VolatilityParams) := svMeasure a.v a.η
noncomputable def JumpParams.law (a : JumpParams) := jumpMeasure a.v a.p a.J
noncomputable def MultiParams.law (a : MultiParams) := multiScaleMeasure a.v a.η a.J

noncomputable def signature (μ : Measure ℝ) : ℝ × ℝ × ℝ :=
  (logVar μ, logM3 μ, logM4 μ - 3 * (logVar μ) ^ 2)

noncomputable def radius (μ : Measure ℝ) : ℝ :=
  3 / 4 * supPricingError (fun S K => bsCall S K (logVar μ).toNNReal) μ

def compatible (μ ν : Measure ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → |callPrice μ 1 K - callPrice ν 1 K| ≤ radius μ + radius ν

/-! ## Section 3. Universal Algebraic 2-Gaussian Martingale Mixture (M2GM) Definitions -/

def depressedCubic (a b c u : ℝ) : ℝ :=
  a * u ^ 3 + b * u - c

lemma depressedCubic_exists_pos {a : ℝ} (ha : 0 < a) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ u : ℝ, 0 < u ∧ depressedCubic a b c u = 0 := by
  let R : ℝ := 1 + (|b| + c) / a
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (|b| + c) / a := div_nonneg (add_nonneg (abs_nonneg b) hc.le) ha.le
    dsimp only [R]; linarith
  have hR0 : 0 ≤ R := by linarith
  have h0 : depressedCubic a b c 0 < 0 := by
    unfold depressedCubic; ring_nf; linarith
  have haR : a * R = a + |b| + c := by
    dsimp only [R]; field_simp [ha.ne']; ring
  have hRsq : R ≤ R ^ 2 := by nlinarith
  have hquad : a + c ≤ a * R ^ 2 + b := by
    have hab : -|b| ≤ b := neg_abs_le b
    have h1 : a * R ≤ a * R ^ 2 := mul_le_mul_of_nonneg_left hRsq ha.le
    linarith
  have hRpos : 0 < depressedCubic a b c R := by
    have hfact : depressedCubic a b c R = R * (a * R ^ 2 + b) - c := by
      unfold depressedCubic; ring
    rw [hfact]
    have hmul : 1 * (a + c) ≤ R * (a * R ^ 2 + b) :=
      mul_le_mul hR1 hquad (by linarith) hR0
    linarith
  have hcont : ContinuousOn (depressedCubic a b c) (Icc 0 R) := by
    unfold depressedCubic; fun_prop
  have hmem : (0 : ℝ) ∈ Icc (depressedCubic a b c 0) (depressedCubic a b c R) :=
    ⟨h0.le, hRpos.le⟩
  obtain ⟨u, huIcc, huRoot⟩ := intermediate_value_Icc hR0 hcont hmem
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le huIcc.1 with rfl | hpos
    · linarith
    · exact hpos
  exact ⟨u, hu_pos, huRoot⟩

noncomputable def depressedCubicRoot (a b c : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 < c then
    Classical.choose (depressedCubic_exists_pos h.1 b h.2)
  else 0

noncomputable def realCbrt (x : ℝ) : ℝ :=
  if x < 0 then -((-x) ^ ((1 : ℝ) / 3)) else x ^ ((1 : ℝ) / 3)

noncomputable def mix2Drift (p μ₁ μ₂ v₁ v₂ : ℝ) : ℝ :=
  -Real.log ((1 - p) * Real.exp (μ₁ + (Real.toNNReal v₁ : ℝ) / 2) +
    p * Real.exp (μ₂ + (Real.toNNReal v₂ : ℝ) / 2))

noncomputable def mix2Martingale (p μ₁ μ₂ v₁ v₂ : ℝ) : Measure ℝ :=
  let c := mix2Drift p μ₁ μ₂ v₁ v₂
  ENNReal.ofReal (1 - p) • gaussianReal (c + μ₁) (Real.toNNReal v₁) +
  ENNReal.ofReal p • gaussianReal (c + μ₂) (Real.toNNReal v₂)

noncomputable def symLeptoMeasure (v k4 p : ℝ) : Measure ℝ :=
  let Δ := Real.sqrt (k4 / (3 * p * (1 - p)))
  mix2Martingale p 0 0 (v - p * Δ) (v + (1 - p) * Δ)

noncomputable def symPlatyMeasure (v k4 : ℝ) : Measure ℝ :=
  let u := Real.sqrt (-k4 / 2)
  let s := Real.sqrt u
  mix2Martingale (1 / 2) (-s) s (v - u) (v - u)

noncomputable def skewJumpMeasure (v k4 m3 : ℝ) : Measure ℝ :=
  let u := depressedCubicRoot 2 k4 (m3 ^ 2)
  let v0 := v - u
  let q := u ^ 3 / (4 * u ^ 3 + m3 ^ 2)
  let p := (1 - Real.sqrt (1 - 4 * q)) / 2
  let sgn : ℝ := if m3 < 0 then -1 else 1
  let d := sgn * Real.sqrt (u / q)
  mix2Martingale p (-p * d) ((1 - p) * d) v0 v0

noncomputable def skewSVMeasure (v k4 m3 : ℝ) : Measure ℝ :=
  let u := depressedCubicRoot 6 (3 * k4) (m3 ^ 2)
  let s := Real.sqrt u
  let h := m3 / (3 * s)
  mix2Martingale (1 / 2) (-s) s (v - u - h) (v - u + h)

noncomputable def m2gmJumpMeasure (v m3 m4 : ℝ) : Measure ℝ :=
  let k4 := m4 - 3 * v ^ 2
  if m3 ≠ 0 then skewJumpMeasure v k4 m3
  else if k4 = 0 then bsMeasure (Real.toNNReal v)
  else if 0 < k4 then symLeptoMeasure v k4 (3 * v ^ 2 / (3 * v ^ 2 + 2 * k4))
  else symPlatyMeasure v k4

noncomputable def m2gmJumpCall (S K v m3 m4 : ℝ) : ℝ :=
  callPrice (m2gmJumpMeasure v m3 m4) S K

noncomputable def m2gmMeasure (v m3 m4 : ℝ) : Measure ℝ :=
  let k4 := m4 - 3 * v ^ 2
  if m3 ≠ 0 then
    let u := depressedCubicRoot 6 (3 * k4) (m3 ^ 2)
    let h := m3 / (3 * Real.sqrt u)
    if u + |h| ≤ v then skewSVMeasure v k4 m3 else m2gmJumpMeasure v m3 m4
  else if 0 < k4 ∧ k4 ≤ 3 * v ^ 2 then symLeptoMeasure v k4 (1 / 2)
  else m2gmJumpMeasure v m3 m4

noncomputable def m2gmCall (S K v m3 m4 : ℝ) : ℝ :=
  callPrice (m2gmMeasure v m3 m4) S K

noncomputable def m2gmBlendMeasure (lam v m3 m4 : ℝ) : Measure ℝ :=
  ENNReal.ofReal lam • m2gmMeasure v m3 m4 +
  ENNReal.ofReal (1 - lam) • m2gmJumpMeasure v m3 m4

noncomputable def m2gmBlendCall (lam S K v m3 m4 : ℝ) : ℝ :=
  lam * m2gmCall S K v m3 m4 + (1 - lam) * m2gmJumpCall S K v m3 m4

noncomputable def regLam (v k4 m3 : ℝ) : ℝ :=
  let uStar := depressedCubicRoot 2 k4 (m3 ^ 2)
  let lamMin := uStar / (3 * v - 2 * uStar)
  if m3 < 0 then max lamMin (max 0 (1 - 2 * uStar / |m3|)) else lamMin

noncomputable def regU (v k4 m3 : ℝ) : ℝ :=
  let lam := regLam v k4 m3
  depressedCubicRoot 6 (3 * k4) ((1 + 4 * lam - 2 * lam ^ 2) * m3 ^ 2)

noncomputable def regR (v k4 m3 : ℝ) : ℝ :=
  let lam := regLam v k4 m3
  let u := regU v k4 m3
  lam * (|m3| / Real.sqrt u) / u

noncomputable def regS2 (r : ℝ) : ℝ :=
  (Real.sqrt (r ^ 2 + 4) + r) / 2

noncomputable def regMu2 (v k4 m3 : ℝ) : ℝ :=
  let u := regU v k4 m3
  let r := regR v k4 m3
  let sgn : ℝ := if m3 < 0 then -1 else 1
  regS2 r * (sgn * Real.sqrt u)

noncomputable def regV2 (v k4 m3 : ℝ) : ℝ :=
  let lam := regLam v k4 m3
  let u := regU v k4 m3
  let r := regR v k4 m3
  let y := (1 - lam) * (|m3| / Real.sqrt u) / 3
  v - u + regS2 r * y

noncomputable def skewRegMeasure (v k4 m3 : ℝ) : Measure ℝ :=
  let lam := regLam v k4 m3
  let u := regU v k4 m3
  let r := regR v k4 m3
  let s2 := regS2 r
  let s1 := 1 / s2
  let p := s1 / (s1 + s2)
  let sgn : ℝ := if m3 < 0 then -1 else 1
  let x := sgn * Real.sqrt u
  let y := (1 - lam) * (|m3| / Real.sqrt u) / 3
  mix2Martingale p (-s1 * x) (regMu2 v k4 m3) (v - u - s1 * y) (regV2 v k4 m3)

noncomputable def m2gmRegMeasure (v m3 m4 : ℝ) : Measure ℝ :=
  let k4 := m4 - 3 * v ^ 2
  if m3 ≠ 0 then skewRegMeasure v k4 m3
  else if k4 = 0 then bsMeasure (Real.toNNReal v)
  else if 0 < k4 then
    let r := Real.sqrt (3 * k4) / v
    let s2 := regS2 r
    let s1 := 1 / s2
    let p := s1 / (s1 + s2)
    symLeptoMeasure v k4 p
  else symPlatyMeasure v k4

noncomputable def m2gmRegCall (S K v m3 m4 : ℝ) : ℝ :=
  callPrice (m2gmRegMeasure v m3 m4) S K

/-! ## Section 4. Basic Sanity Lemmas on Core Market Primitives -/

/-- Sanity check 1: `bsMeasure v` satisfies the exact risk-neutral martingale law `E[exp X] = 1`. -/
lemma bsMeasure_mgf_one (v : NNReal) :
    mgf id (bsMeasure v) 1 = 1 := by
  unfold bsMeasure
  rw [mgf_id_gaussianReal]
  dsimp only
  have h : -(v : ℝ) / 2 * 1 + (v : ℝ) * 1 ^ 2 / 2 = 0 := by ring
  rw [h, Real.exp_zero]

/-- Sanity check 2: `callPrice` is positive-homogeneous in `(S, K)` for every measure `μ`. -/
lemma callPrice_homog (μ : Measure ℝ) {lam S K : ℝ} (hlam : 0 < lam) :
    callPrice μ (lam * S) (lam * K) = lam * callPrice μ S K := by
  unfold callPrice
  rw [← integral_const_mul]
  congr 1
  ext x
  have h0 : lam * (0 : ℝ) = 0 := mul_zero lam
  have hsub : lam * (S * Real.exp x - K) = lam * S * Real.exp x - lam * K := by ring
  rw [mul_max_of_nonneg _ _ hlam.le, h0, hsub]

/-- Sanity check 3: `bsCall` is positive-homogeneous in `(S, K)`. -/
lemma bsCall_homog (v : NNReal) {lam S K : ℝ} (hlam : 0 < lam) :
    bsCall (lam * S) (lam * K) v = lam * bsCall S K v :=
  callPrice_homog (bsMeasure v) hlam

end FourMomentOptionPricing
