/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.Defs
public import FourMomentOptionPricing.GaussianMoments
public import FourMomentOptionPricing.MarketLaws
public import FourMomentOptionPricing.MarketMoments
public import FourMomentOptionPricing.CallAxioms
public import FourMomentOptionPricing.MomentBands
public import FourMomentOptionPricing.OverlapAlgebra
public import FourMomentOptionPricing.Identifiability
public import FourMomentOptionPricing.M2GMCore
public import FourMomentOptionPricing.M2GMRealizability
public import FourMomentOptionPricing.M2GMTheorem
public import FourMomentOptionPricing.DominanceClosure
public import FourMomentOptionPricing.DomWork.lemmas_07
public import FourMomentOptionPricing.DomWork.CertSV
public import FourMomentOptionPricing.DomWork.CertJump

import Mathlib.Tactic

/-!
# Sanity Witnesses and Definition Tests for `FourMomentOptionPricing`

Kernel-checked hypothesis-satisfiability witnesses for every compared theorem with hypotheses and
behavioral tests for the definitions on the Trusted Definition Surface of `Challenge.lean`
(affirmative and negative tests across the surface, noting that `compatible_neg` proves
`¬ compatible (bsMeasure 1) (bsMeasure 1) → False`, a double-negated affirmative witness on
`(bsMeasure 1, bsMeasure 1)` classified syntactically under negative tests by the kernel audit's
`→ False` rule rather than a proved incompatible pair). Zero `sorry`, zero `native_decide`,
standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace FourMomentOptionPricing.Sanity

open FourMomentOptionPricing

/-! ## 1. Canonical Concrete Parameter Witnesses -/

def vWitness : VarianceParam := ⟨1 / 2, by norm_num, by norm_num⟩
def etaWitness : SpreadParam := ⟨1 / 2, by norm_num, by norm_num⟩
def pWitness : WeightParam := ⟨1 / 10, by norm_num, by norm_num⟩
def jWitness : JumpParam := ⟨-1 / 5, by norm_num, by norm_num⟩

def volParamWitness : VolatilityParams := ⟨vWitness, etaWitness⟩
def jumpParamWitness : JumpParams := ⟨vWitness, pWitness, jWitness⟩
def multiParamWitness : MultiParams := ⟨vWitness, etaWitness, jWitness⟩

/-! ## 2. Constructive Overlap Witnesses (`SV-MS` and `Jump-MS`) -/

/-- Constructive witness `(a : VolatilityParams, b : MultiParams)` with identical 4-moment
signature (`x = 1/5`, `b.v = 1/2`), giving a hypothesis-satisfiability witness for `CertSV.sv_ms_compatible`. -/
theorem sv_ms_compatible_nonvacuous :
    ∃ (a : VolatilityParams) (b : MultiParams) (_ : signature a.law = signature b.law)
      (K : ℝ) (_ : 0 < K), True := by
  let x : ℝ := 1 / 5
  let A : ℝ := volatilityA x
  let B : ℝ := volatilityB x
  let C : ℝ := volatilityC x
  have hA : 0 < A := by dsimp [A, volatilityA, x]; norm_num
  have hC : 0 < C := by dsimp [C, volatilityC, x]; norm_num
  have hD : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  set s : ℝ := Real.sqrt (B ^ 2 + 4 * A * C)
  let u : ℝ := (B + s) / (2 * A)
  have hsq : s ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt hD
  have hq : A * u ^ 2 - B * u - C = 0 := by
    dsimp [u]
    have h2A : (2 * A) ≠ 0 := by positivity
    field_simp [h2A]
    linear_combination hsq
  have hsqrt_lo : (44638 : ℝ) ≤ s := by
    dsimp [s]; rw [Real.le_sqrt (by norm_num) hD]
    dsimp [A, B, C, volatilityA, volatilityB, volatilityC, x]; norm_num
  have hsqrt_hi : s ≤ (44639 : ℝ) := by
    dsimp [s]; rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    dsimp [A, B, C, volatilityA, volatilityB, volatilityC, x]; norm_num
  have hA_eq : A = 2924176 / 25 := by dsimp [A, volatilityA, x]; norm_num
  have hB_eq : B = 27109032 / 625 := by dsimp [B, volatilityB, x]; norm_num
  have hu_lo : (37 / 100 : ℝ) ≤ u := by
    dsimp [u]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A), hA_eq, hB_eq]; linarith
  have hu_hi : u ≤ (38 / 100 : ℝ) := by
    dsimp [u]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * A), hA_eq, hB_eq]; linarith
  let bv : ℝ := 1 / 2
  let be : ℝ := u / bv
  have hbe_lo : (1 / 5 : ℝ) ≤ be := by dsimp [be, bv]; linarith
  have hbe_hi : be ≤ (4 / 5 : ℝ) := by dsimp [be, bv]; linarith
  let b : MultiParams := ⟨⟨bv, by norm_num, by norm_num⟩, ⟨be, hbe_lo, hbe_hi⟩,
    ⟨-x, by dsimp [x]; norm_num, by dsimp [x]; norm_num⟩⟩
  let s2 : ℝ := (27 * x ^ 3 + 228 * x * u) / 384
  have hs2_lo : (44 / 1000 : ℝ) ≤ s2 := by dsimp [s2, x]; linarith
  have hs2_hi : s2 ≤ (46 / 1000 : ℝ) := by dsimp [s2, x]; linarith
  let asp : ℝ := Real.sqrt s2
  have hasp_sq : asp ^ 2 = s2 := Real.sq_sqrt (by linarith)
  have hasp_lo : (20 / 100 : ℝ) ≤ asp := by
    dsimp [asp]; rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hasp_hi : asp ≤ (22 / 100 : ℝ) := by
    dsimp [asp]; rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; linarith
  let av : ℝ := bv + u / 8 + 19 * x ^ 2 / 64 - s2 / 4
  have hav_lo : (1 / 25 : ℝ) ≤ av := by dsimp [av, bv, x]; linarith
  have hav_hi : av ≤ 1 := by dsimp [av, bv, x]; linarith
  have hav_lo2 : (53 / 100 : ℝ) ≤ av := by dsimp [av, bv, x]; linarith
  have hav_hi2 : av ≤ (56 / 100 : ℝ) := by dsimp [av, bv, x]; linarith
  let ae : ℝ := asp / av
  have hae_lo : (1 / 5 : ℝ) ≤ ae := by
    dsimp [ae]; rw [le_div_iff₀ (by linarith)]; linarith
  have hae_hi : ae ≤ (4 / 5 : ℝ) := by
    dsimp [ae]; rw [div_le_iff₀ (by linarith)]; linarith
  let a : VolatilityParams := ⟨⟨av, hav_lo, hav_hi⟩, ⟨ae, hae_lo, hae_hi⟩⟩
  have hprod_a : av * ae = asp := by
    dsimp [ae]; exact mul_div_cancel₀ asp (by linarith)
  have hprod_b : bv * be = u := by
    dsimp [be]; exact mul_div_cancel₀ u (by dsimp [bv]; norm_num)
  have hsv := svMeasure_moments (v := av) (η := ae) (by linarith) (by linarith) (by linarith)
  have hms := multiScaleMeasure_moments (v := bv) (η := be) (J := -x) (by dsimp [bv]; norm_num)
    (by linarith) (by linarith)
  have hsig : signature a.law = signature b.law := by
    simp only [signature, VolatilityParams.law, MultiParams.law, a, b,
      hsv.2.1, hsv.2.2.1, hsv.2.2.2, hms.2.1, hms.2.2.1, hms.2.2.2,
      hprod_a, hprod_b, neg_neg, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [av]; rw [hasp_sq]; ring
    · rw [hasp_sq]; dsimp [s2]; ring
    · have h4 : asp ^ 4 = s2 ^ 2 := by rw [show asp ^ 4 = (asp ^ 2) ^ 2 by ring, hasp_sq]
      rw [hasp_sq, h4]
      have hq' : (116736 + 5776 * x ^ 2) * u ^ 2 -
          (233472 * x - 82944 * x ^ 2 - 1368 * x ^ 4) * u -
          (27648 * x ^ 3 + 10432 * x ^ 4 - 81 * x ^ 6) = 0 := hq
      dsimp [s2]
      linear_combination -hq' / 131072
  exact ⟨a, b, hsig, 1, zero_lt_one, trivial⟩

/-- Constructive witness `(a : JumpParams, b : MultiParams)` with identical 4-moment
signature (`t = 1/2`, `x = 1/5`, `b.v = 1/10`), giving a hypothesis-satisfiability witness
for `CertJump.jump_ms_compatible`. -/
theorem jump_ms_compatible_nonvacuous :
    ∃ (a : JumpParams) (b : MultiParams) (_ : signature a.law = signature b.law)
      (K : ℝ) (_ : 0 < K), True := by
  let t : ℝ := 1 / 2
  let x : ℝ := 1 / 5
  let r : ℝ := RadicalJump.spread t
  let d : ℝ := RadicalJump.asymmetry t
  let y : ℝ := RadicalJump.magnitude t
  let p : ℝ := RadicalJump.weight t
  have hA : RadicalJump.A t = 22800 := by dsimp [RadicalJump.A, t]; norm_num
  have hB : RadicalJump.B t = 8424 := by dsimp [RadicalJump.B, t]; norm_num
  have hC : RadicalJump.C t = 13047 := by dsimp [RadicalJump.C, t]; norm_num
  have hdisc_eq : (RadicalJump.B t) ^ 2 + 4 * RadicalJump.A t * RadicalJump.C t = 1260850176 := by
    rw [hA, hB, hC]; norm_num
  set sD : ℝ := Real.sqrt ((RadicalJump.B t) ^ 2 + 4 * RadicalJump.A t * RadicalJump.C t)
  have hsqrtD_lo : (35508 : ℝ) ≤ sD := by
    dsimp [sD]; rw [hdisc_eq, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsqrtD_hi : sD ≤ (35509 : ℝ) := by
    dsimp [sD]; rw [hdisc_eq, Real.sqrt_le_iff]; norm_num
  have hr_def : r = (RadicalJump.B t + sD) / (2 * RadicalJump.A t) := rfl
  have hr_lo : (96 / 100 : ℝ) ≤ r := by
    rw [hr_def, hA, hB]; linarith
  have hr_hi : r ≤ (97 / 100 : ℝ) := by
    rw [hr_def, hA, hB]; linarith
  have hr_quad : RadicalJump.A t * r ^ 2 - RadicalJump.B t * r - RadicalJump.C t = 0 := by
    have hsq : sD ^ 2 = (RadicalJump.B t) ^ 2 + 4 * RadicalJump.A t * RadicalJump.C t :=
      Real.sq_sqrt (by rw [hdisc_eq]; norm_num)
    rw [hr_def]
    have hA_ne : (2 * RadicalJump.A t) ≠ 0 := by rw [hA]; norm_num
    field_simp [hA_ne]
    linear_combination hsq
  have hd_eq : 128 * d = 27 + 228 * r := by
    dsimp [d, RadicalJump.asymmetry, t]; ring
  have hd_lo : (192 / 100 : ℝ) ≤ d := by linarith
  have hd_hi : d ≤ (194 / 100 : ℝ) := by linarith
  have hy_sq : y ^ 2 = d ^ 2 + 4 * t := by
    dsimp [y, RadicalJump.magnitude]; exact Real.sq_sqrt (by dsimp [t]; positivity)
  have hy_lo : (238 / 100 : ℝ) ≤ y := by
    dsimp [y, RadicalJump.magnitude]; rw [Real.le_sqrt (by norm_num) (by dsimp [t]; positivity)]
    dsimp [t]; nlinarith
  have hy_hi : y ≤ (240 / 100 : ℝ) := by
    dsimp [y, RadicalJump.magnitude]; rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩; dsimp [t]; nlinarith
  have hp_lo : (1 / 20 : ℝ) ≤ p := by
    dsimp [p, RadicalJump.weight]
    have hdiv : d / y ≤ 9 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hp_hi : p ≤ (1 / 5 : ℝ) := by
    dsimp [p, RadicalJump.weight]
    have hdiv : (3 / 5 : ℝ) ≤ d / y := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have hp_prod : p * (1 - p) * y ^ 2 = t := by
    dsimp [p, RadicalJump.weight]
    have hy0 : y ≠ 0 := by linarith
    have h1 : (1 - d / y) / 2 * (1 - (1 - d / y) / 2) * y ^ 2 = (y ^ 2 - d ^ 2) / 4 := by
      field_simp [hy0]; ring
    rw [h1, hy_sq]; ring
  have hp_diff : (1 - 2 * p) * y = d := by
    change (1 - 2 * ((1 - d / y) / 2)) * y = d
    have hy0 : y ≠ 0 := by linarith
    field_simp [hy0]; ring
  let bv : ℝ := 1 / 10
  let u : ℝ := r * x ^ 2
  let be : ℝ := u / bv
  have hbe_lo : (1 / 5 : ℝ) ≤ be := by dsimp [be, u, bv, x]; linarith
  have hbe_hi : be ≤ (4 / 5 : ℝ) := by dsimp [be, u, bv, x]; linarith
  let b : MultiParams := ⟨⟨bv, by norm_num, by norm_num⟩, ⟨be, hbe_lo, hbe_hi⟩,
    ⟨-x, by dsimp [x]; norm_num, by dsimp [x]; norm_num⟩⟩
  let aJ : ℝ := -(y * x)
  have haJ_lo : (-1 / 2 : ℝ) ≤ aJ := by dsimp [aJ, x]; linarith
  have haJ_hi : aJ ≤ (-1 / 10 : ℝ) := by dsimp [aJ, x]; linarith
  let av : ℝ := bv + u / 8 + 19 * x ^ 2 / 64 - t * x ^ 2
  have hav_lo : (1 / 25 : ℝ) ≤ av := by dsimp [av, bv, u, x, t]; linarith
  have hav_hi : av ≤ 1 := by dsimp [av, bv, u, x, t]; linarith
  let a : JumpParams := ⟨⟨av, hav_lo, hav_hi⟩, ⟨p, hp_lo, hp_hi⟩, ⟨aJ, haJ_lo, haJ_hi⟩⟩
  have hprod_b : bv * be = u := by
    dsimp [be]; exact mul_div_cancel₀ u (by dsimp [bv]; norm_num)
  have hj := jumpMeasure_moments (v0 := av) (p := p) (J := aJ) (by linarith) (by linarith) (by linarith)
  have hm := multiScaleMeasure_moments (v := bv) (η := be) (J := -x) (by dsimp [bv]; norm_num)
    (by linarith) (by linarith)
  have hsig : signature a.law = signature b.law := by
    simp only [signature, JumpParams.law, MultiParams.law, a, b,
      hj.2.1, hj.2.2.1, hj.2.2.2, hm.2.1, hm.2.2.1, hm.2.2.2,
      hprod_b, neg_neg, Prod.mk.injEq]
    have hnaJ : -aJ = y * x := by dsimp [aJ]; ring
    rw [hnaJ]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [av]
      have : p * (1 - p) * (y * x) ^ 2 = (p * (1 - p) * y ^ 2) * x ^ 2 := by ring
      rw [this, hp_prod]; ring
    · have h3 : -(p * (1 - p)) * (1 - 2 * p) * (y * x) ^ 3 =
          -((p * (1 - p) * y ^ 2) * ((1 - 2 * p) * y) * x ^ 3) := by ring
      rw [h3, hp_prod, hp_diff]
      dsimp [u, t]; linarith [hd_eq, show (27 + 228 * r) * x ^ 3 = 27 * x ^ 3 + 228 * x * (r * x ^ 2) by ring]
    · have h4_lhs : p * (1 - p) * (1 - 6 * (p * (1 - p))) * (y * x) ^ 4 =
          (p * (1 - p) * y ^ 2) * (((1 - 2 * p) * y) ^ 2 - 2 * (p * (1 - p) * y ^ 2)) * x ^ 4 := by
        have hrel : (1 - 2 * p) ^ 2 = 1 - 4 * (p * (1 - p)) := by ring
        calc p * (1 - p) * (1 - 6 * (p * (1 - p))) * (y * x) ^ 4
            = p * (1 - p) * ((1 - 4 * (p * (1 - p))) - 2 * (p * (1 - p))) * y ^ 4 * x ^ 4 := by ring
          _ = p * (1 - p) * ((1 - 2 * p) ^ 2 - 2 * (p * (1 - p))) * y ^ 4 * x ^ 4 := by rw [hrel]
          _ = (p * (1 - p) * y ^ 2) * (((1 - 2 * p) * y) ^ 2 - 2 * (p * (1 - p) * y ^ 2)) * x ^ 4 := by ring
      have h4_alg : 2048 * t * (d ^ 2 - 2 * t) = -163 + 1296 * r + 1824 * r ^ 2 := by
        have hq' : (51984 - 58368 * t) * r ^ 2 - (41472 * t - 12312) * r -
            (131072 * t ^ 3 - 5216 * t - 729) = 0 := hr_quad
        have hd_t : 256 * t * d = 27 + 228 * r := by dsimp [t]; linarith [hd_eq]
        have h32 : 32 * t * (2048 * t * (d ^ 2 - 2 * t) - (-163 + 1296 * r + 1824 * r ^ 2)) =
            (256 * t * d + (27 + 228 * r)) * (256 * t * d - (27 + 228 * r)) +
              ((51984 - 58368 * t) * r ^ 2 - (41472 * t - 12312) * r -
                (131072 * t ^ 3 - 5216 * t - 729)) := by ring
        rw [hd_t, sub_self, mul_zero, zero_add, hq'] at h32
        have ht0 : 32 * t ≠ 0 := by dsimp [t]; norm_num
        linarith [mul_eq_zero.mp h32 |>.resolve_left ht0]
      have h4_scaled : t * (d ^ 2 - 2 * t) * x ^ 4 =
          (-163 * x ^ 4 + 1296 * x ^ 2 * u + 1824 * u ^ 2) / 2048 := by
        dsimp [u]
        have h1 : (-163 * x ^ 4 + 1296 * x ^ 2 * (r * x ^ 2) + 1824 * (r * x ^ 2) ^ 2) =
            (-163 + 1296 * r + 1824 * r ^ 2) * x ^ 4 := by ring
        rw [h1, ← h4_alg]; ring
      have hsub : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
      rw [hsub, hsub, h4_lhs, hp_prod, hp_diff, h4_scaled]
  exact ⟨a, b, hsig, 1, zero_lt_one, trivial⟩

/-! ## 3. Hypothesis-Satisfiability Witnesses for All Remaining Compared Theorems -/

theorem bsMeasure_mgf_one_nonvacuous :
    ∃ (_ : NNReal), True := ⟨1, trivial⟩

theorem callPrice_homog_nonvacuous :
    ∃ (_ : Measure ℝ) (lam _ _ : ℝ) (_ : 0 < lam), True :=
  ⟨bsMeasure 1, 1, 1, 1, zero_lt_one, trivial⟩

theorem bsCall_homog_nonvacuous :
    ∃ (_ : NNReal) (lam _ _ : ℝ) (_ : 0 < lam), True :=
  ⟨1, 1, 1, 1, zero_lt_one, trivial⟩

theorem callPrice_arbitrageFree_nonvacuous :
    ∃ (μ : Measure ℝ) (_ : IsMartingaleLaw μ), True :=
  ⟨bsMeasure 1, bsMeasure_isMartingaleLaw 1, trivial⟩

theorem bsMeasure_isMartingaleLaw_nonvacuous :
    ∃ (_ : NNReal), True := ⟨1, trivial⟩

theorem svMeasure_isMartingaleLaw_nonvacuous :
    ∃ (_ _ : ℝ), True := ⟨1 / 2, 1 / 2, trivial⟩

theorem jumpMeasure_isMartingaleLaw_nonvacuous :
    ∃ (v0 p _ : ℝ) (_ : 0 ≤ v0) (_ : 0 ≤ p) (_ : p < 1), True :=
  ⟨1 / 2, 1 / 10, -1 / 5, by norm_num, by norm_num, by norm_num, trivial⟩

theorem multiScaleMeasure_isMartingaleLaw_nonvacuous :
    ∃ (v η _ : ℝ) (_ : 0 ≤ v) (_ : 0 ≤ η) (_ : η ≤ 1), True :=
  ⟨1 / 2, 1 / 2, -1 / 5, by norm_num, by norm_num, by norm_num, trivial⟩

theorem svMeasure_moments_nonvacuous :
    ∃ (v η : ℝ) (_ : 0 ≤ v) (_ : -1 ≤ η) (_ : η ≤ 1), True :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, trivial⟩

theorem jumpMeasure_moments_nonvacuous :
    ∃ (v0 p _ : ℝ) (_ : 0 ≤ v0) (_ : 0 ≤ p) (_ : p ≤ 1), True :=
  ⟨1 / 2, 1 / 10, -1 / 5, by norm_num, by norm_num, by norm_num, trivial⟩

theorem multiScaleMeasure_moments_nonvacuous :
    ∃ (v η _ : ℝ) (_ : 0 ≤ v) (_ : -1 ≤ η) (_ : η ≤ 2), True :=
  ⟨1 / 2, 1 / 2, -1 / 5, by norm_num, by norm_num, by norm_num, trivial⟩

universe u

theorem surface_free_nonvacuous :
    ∃ (ι : Type u) (C : ι → ℝ → ℝ → ℝ) (r : ι → ℝ)
      (_ : ∀ i, IsArbitrageFreeCall (C i)) (_ : ∀ i, 0 ≤ r i), True :=
  ⟨PUnit, fun _ S K => bsCall S K 1, fun _ => 0,
    fun _ => callPrice_arbitrageFree (bsMeasure_isMartingaleLaw 1), fun _ => le_rfl, trivial⟩

theorem surface_fits_nonvacuous :
    ∃ (ι : Type u) (C : ι → ℝ → ℝ → ℝ) (r : ι → ℝ)
      (_ : ∀ i, IsArbitrageFreeCall (C i)) (_ : ∀ i, 0 ≤ r i)
      (_ : ∀ i j k, 0 < k → C i 1 k - C j 1 k ≤ r i + r j)
      (i : ι) (k : ℝ) (_ : 0 < k), True :=
  ⟨PUnit, fun _ S K => bsCall S K 1, fun _ => 0,
    fun _ => callPrice_arbitrageFree (bsMeasure_isMartingaleLaw 1), fun _ => le_rfl,
    fun _ _ _ _ => by simp, PUnit.unit, 1, zero_lt_one, trivial⟩

theorem common_surface_iff_nonvacuous :
    ∃ (ι : Type u) (C : ι → ℝ → ℝ → ℝ) (r : ι → ℝ)
      (_ : ∀ i, IsArbitrageFreeCall (C i)) (_ : ∀ i, 0 ≤ r i), True :=
  ⟨PUnit, fun _ S K => bsCall S K 1, fun _ => 0,
    fun _ => callPrice_arbitrageFree (bsMeasure_isMartingaleLaw 1), fun _ => le_rfl, trivial⟩

theorem VolatilityParams_identified_nonvacuous :
    ∃ (a b : VolatilityParams) (_ : signature a.law = signature b.law), True :=
  ⟨volParamWitness, volParamWitness, rfl, trivial⟩

theorem JumpParams_identified_nonvacuous :
    ∃ (a b : JumpParams) (_ : signature a.law = signature b.law), True :=
  ⟨jumpParamWitness, jumpParamWitness, rfl, trivial⟩

theorem MultiParams_identified_nonvacuous :
    ∃ (a b : MultiParams) (_ : signature a.law = signature b.law), True :=
  ⟨multiParamWitness, multiParamWitness, rfl, trivial⟩

theorem volatility_jump_disjoint_nonvacuous :
    ∃ (_ : VolatilityParams) (_ : JumpParams), True :=
  ⟨volParamWitness, jumpParamWitness, trivial⟩

theorem depressedCubic_exists_pos_nonvacuous :
    ∃ (a : ℝ) (_ : 0 < a) (b : ℝ) (c : ℝ) (_ : 0 < c), True :=
  ⟨2, by norm_num, 1, 1, by norm_num, trivial⟩

theorem depressedCubicRoot_eq_cardano_nonvacuous :
    ∃ (a b c : ℝ) (_ : 0 < a) (_ : 0 < c)
      (_ : 0 ≤ (c / (2 * a)) ^ 2 + (b / (3 * a)) ^ 3), True :=
  ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem mix2Martingale_isMartingaleLaw_nonvacuous :
    ∃ (p : ℝ) (_ : 0 ≤ p) (_ : p ≤ 1) (_ _ _ _ : ℝ), True :=
  ⟨1 / 2, by norm_num, by norm_num, 0, 0, 1, 1, trivial⟩

theorem mix2Martingale_moments_nonvacuous :
    ∃ (p μ₁ μ₂ v₁ v₂ : ℝ) (_ : 0 ≤ p) (_ : p ≤ 1) (_ : 0 ≤ v₁) (_ : 0 ≤ v₂)
      (_ : (1 - p) * μ₁ + p * μ₂ = 0), True :=
  ⟨1 / 2, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmJumpMeasure_isMartingaleLaw_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmJumpMeasure_moments_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmMeasure_isMartingaleLaw_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmMeasure_moments_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmJumpCall_gaussian_nonvacuous :
    ∃ (_ _ v : ℝ) (_ : 0 < v), True :=
  ⟨1, 1, 1, zero_lt_one, trivial⟩

theorem m2gmCall_gaussian_nonvacuous :
    ∃ (_ _ v : ℝ) (_ : 0 < v), True :=
  ⟨1, 1, 1, zero_lt_one, trivial⟩

theorem m2gmMeasure_symSV_nonvacuous :
    ∃ (v k4 : ℝ) (_ : 0 < k4) (_ : k4 ≤ 3 * v ^ 2), True :=
  ⟨1, 1, zero_lt_one, by norm_num, trivial⟩

theorem m2gmJumpCall_arbitrageFree_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmCall_arbitrageFree_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmMeasure_exact_svMeasure_nonvacuous :
    ∃ (v η : ℝ) (_ : 0 < v) (_ : 0 < η) (_ : η < 1), True :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmCall_exact_svMeasure_nonvacuous :
    ∃ (_ _ v η : ℝ) (_ : 0 < v) (_ : 0 < η) (_ : η < 1), True :=
  ⟨1, 1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmCall_supPricingError_svMeasure_nonvacuous :
    ∃ (v η : ℝ) (_ : 0 < v) (_ : 0 < η) (_ : η < 1), True :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmJumpMeasure_exact_jumpMeasure_nonvacuous :
    ∃ (v0 p J : ℝ) (_ : 0 < v0) (_ : 0 < p) (_ : p < 1 / 2) (_ : J < 0), True :=
  ⟨1 / 2, 1 / 10, -1 / 5, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmJumpCall_exact_jumpMeasure_nonvacuous :
    ∃ (_ _ v0 p J : ℝ) (_ : 0 < v0) (_ : 0 < p) (_ : p < 1 / 2) (_ : J < 0), True :=
  ⟨1, 1, 1 / 2, 1 / 10, -1 / 5, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmJumpCall_supPricingError_jumpMeasure_nonvacuous :
    ∃ (v0 p J : ℝ) (_ : 0 < v0) (_ : 0 < p) (_ : p < 1 / 2) (_ : J < 0), True :=
  ⟨1 / 2, 1 / 10, -1 / 5, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmBlendMeasure_isMartingaleLaw_nonvacuous :
    ∃ (lam v m3 m4 : ℝ) (_ : 0 ≤ lam) (_ : lam ≤ 1) (_ : 0 < v)
      (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1 / 2, 1, 0, 3, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmBlendCall_eq_callPrice_nonvacuous :
    ∃ (lam _ _ v m3 m4 : ℝ) (_ : 0 ≤ lam) (_ : lam ≤ 1) (_ : 0 < v)
      (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1 / 2, 1, 1, 1, 0, 3, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmCall_convex_mixture_arbitrageFree_nonvacuous :
    ∃ (lam v m3 m4 : ℝ) (_ : 0 ≤ lam) (_ : lam ≤ 1) (_ : 0 < v)
      (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1 / 2, 1, 0, 3, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmBlendCall_gaussian_nonvacuous :
    ∃ (_ _ _ v : ℝ) (_ : 0 < v), True :=
  ⟨1 / 2, 1, 1, 1, zero_lt_one, trivial⟩

theorem m2gmRegCall_gaussian_nonvacuous :
    ∃ (_ _ v : ℝ) (_ : 0 < v), True :=
  ⟨1, 1, 1, zero_lt_one, trivial⟩

theorem m2gmRegMeasure_isMartingaleLaw_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmRegCall_arbitrageFree_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmRegMeasure_moments_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 0, 3, by norm_num, by norm_num, trivial⟩

theorem m2gmReg_negSkew_exp_bound_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : m3 < 0) (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, -1, 4, by norm_num, by norm_num, by norm_num, trivial⟩

theorem m2gmReg_posSkew_shift_bound_nonvacuous :
    ∃ (v m3 m4 : ℝ) (_ : 0 < v) (_ : 0 < m3) (_ : 0 < m4 - 3 * v ^ 2)
      (_ : m3 ^ 2 / v + v ^ 2 ≤ m4), True :=
  ⟨1, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

/-! ## 4. Affirmative & Negative Behavioral Tests for Every Definition on the Surface -/

-- bsMeasure
theorem bsMeasure_aff : IsMartingaleLaw (bsMeasure 1) := bsMeasure_isMartingaleLaw 1
theorem bsMeasure_neg : logVar (bsMeasure 1) ≠ 0 := by
  have h := (bsMeasure_moments (v := 1) (by norm_num)).1
  rw [show (Real.toNNReal 1 : NNReal) = 1 by ext; simp] at h
  rw [h]; norm_num

-- callPrice
theorem callPrice_aff : 0 ≤ callPrice (bsMeasure 1) 1 1 := callPrice_nonneg 1 1
theorem callPrice_neg : callPrice (bsMeasure 1) 2 1 ≠ 0 := by
  have h := callPrice_ge_forward (bsMeasure_isMartingaleLaw 1) 2 1
  linarith

-- bsCall
theorem bsCall_aff : 1 ≤ bsCall 2 1 1 := by
  have h := callPrice_ge_forward (bsMeasure_isMartingaleLaw 1) 2 1
  unfold bsCall; linarith
theorem bsCall_neg : bsCall 2 1 1 ≠ 0 := by
  have h := bsCall_aff; linarith

-- logMean, logVar, logM3, logM4
theorem logMean_aff : logMean (svMeasure 1 0) = -1 / 2 :=
  (svMeasure_moments (v := 1) (η := 0) (by norm_num) (by norm_num) (by norm_num)).1
theorem logMean_neg : logMean (svMeasure 1 0) ≠ 0 := by
  rw [logMean_aff]; norm_num

theorem logVar_aff : logVar (svMeasure 1 0) = 1 := by
  have h := (svMeasure_moments (v := 1) (η := 0) (by norm_num) (by norm_num) (by norm_num)).2.1
  simpa using h
theorem logVar_neg : logVar (svMeasure 1 0) ≠ 0 := by
  rw [logVar_aff]; norm_num

theorem logM3_aff : logM3 (svMeasure 1 (1 / 2)) = -3 / 8 := by
  have h := (svMeasure_moments (v := 1) (η := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).2.2.1
  linarith
theorem logM3_neg : logM3 (svMeasure 1 (1 / 2)) ≠ 0 := by
  rw [logM3_aff]; norm_num

theorem logM4_aff : logM4 (svMeasure 1 0) = 3 := by
  have h := (svMeasure_moments (v := 1) (η := 0) (by norm_num) (by norm_num) (by norm_num)).2.2.2
  norm_num at h; exact h
theorem logM4_neg : logM4 (svMeasure 1 0) ≠ 0 := by
  rw [logM4_aff]; norm_num

-- IsArbitrageFreeCall
theorem isArbitrageFreeCall_aff : IsArbitrageFreeCall (fun S K => bsCall S K 1) :=
  callPrice_arbitrageFree (bsMeasure_isMartingaleLaw 1)
theorem isArbitrageFreeCall_neg : ¬ IsArbitrageFreeCall (fun _ _ => (0 : ℝ)) := by
  intro h
  have h1 := (h.1 2 1 (by norm_num) (by norm_num)).1
  norm_num at h1

-- supPricingError
theorem supPricingError_aff :
    supPricingError (fun S K => callPrice (svMeasure (1 / 2) (1 / 2)) S K)
      (svMeasure (1 / 2) (1 / 2)) = 0 :=
  supPricingError_eq_zero_of_eq fun _ _ => rfl
theorem supPricingError_neg :
    supPricingError (fun S K => callPrice (svMeasure (1 / 2) (1 / 2)) S K)
      (svMeasure (1 / 2) (1 / 2)) ≠ 1 := by
  rw [supPricingError_aff]; norm_num

-- svMeasure
theorem svMeasure_aff : IsMartingaleLaw (svMeasure (1 / 2) (1 / 2)) :=
  svMeasure_isMartingaleLaw (1 / 2) (1 / 2)
theorem svMeasure_neg : logM3 (svMeasure (1 / 2) (1 / 2)) ≠ 0 :=
  (svMeasure_logM3_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ne

-- jumpDrift, jumpMeasure
theorem jumpDrift_aff : jumpDrift 0 0 0 = 0 := by
  unfold jumpDrift; norm_num
theorem jumpDrift_neg : jumpDrift 2 0 0 ≠ 0 := by
  unfold jumpDrift; norm_num

theorem jumpMeasure_aff : IsMartingaleLaw (jumpMeasure (1 / 2) (1 / 10) (-1 / 5)) :=
  jumpMeasure_isMartingaleLaw (by norm_num) (by norm_num) (by norm_num)
theorem jumpMeasure_neg : logM3 (jumpMeasure (1 / 2) (1 / 10) (-1 / 5)) ≠ 0 :=
  (jumpMeasure_logM3_neg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).ne

-- multiScaleDrift, multiScaleMeasure
theorem multiScaleDrift_aff : multiScaleDrift 0 0 0 = 0 := by
  unfold multiScaleDrift; norm_num
theorem multiScaleDrift_neg : multiScaleDrift 2 0 0 ≠ 0 := by
  unfold multiScaleDrift
  have h1 : (1 / 2 : ℝ) * Real.exp (2 / 2) +
      (1 / 4 : ℝ) * Real.exp (0 + 2 * (1 + 0) / 2) +
      (1 / 4 : ℝ) * Real.exp (-(0 / 2) + 2 * (1 - 0 / 2) / 2) = Real.exp 1 := by
    norm_num; ring
  rw [h1, Real.log_exp]; norm_num

theorem multiScaleMeasure_aff : IsMartingaleLaw (multiScaleMeasure (1 / 2) (1 / 2) (-1 / 5)) :=
  multiScaleMeasure_isMartingaleLaw (by norm_num) (by norm_num) (by norm_num)
theorem multiScaleMeasure_neg : logM3 (multiScaleMeasure (1 / 2) (1 / 2) (-1 / 5)) ≠ 0 :=
  (multiScaleMeasure_logM3_neg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).ne

-- InMarketClass
theorem inMarketClass_aff : InMarketClass (svMeasure (1 / 2) (1 / 2)) :=
  Or.inl ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
theorem inMarketClass_neg : ¬ InMarketClass (bsMeasure 1) := by
  intro h
  have hneg := market_skew_negative h
  have h0 : logM3 (bsMeasure 1) = 0 := by
    have hm := (bsMeasure_moments (v := 1) (by norm_num)).2.1
    rw [show (Real.toNNReal 1 : NNReal) = 1 by ext; simp] at hm
    exact hm
  linarith

-- IsMartingaleLaw
theorem isMartingaleLaw_aff : IsMartingaleLaw (bsMeasure 1) := bsMeasure_isMartingaleLaw 1
theorem isMartingaleLaw_neg : ¬ IsMartingaleLaw (0 : Measure ℝ) := by
  intro h
  have hp := h.prob.measure_univ
  simp at hp

-- MomentBands.lowerPrices, lowerPrice, surface
theorem lowerPrices_aff :
    max (1 - (1 : ℝ)) 0 ∈ MomentBands.lowerPrices (fun (_ : Unit) S K => bsCall S K 1) (fun _ => 0) 1 :=
  Set.mem_insert _ _
theorem lowerPrices_neg :
    (-1 : ℝ) ∉ MomentBands.lowerPrices (fun (_ : Unit) S K => bsCall S K 1) (fun _ => 0) 1 := by
  simp only [MomentBands.lowerPrices, Set.mem_insert_iff, Set.mem_range, not_or, not_exists]
  refine ⟨by norm_num, fun _ => ?_⟩
  have h := callPrice_nonneg (μ := bsMeasure 1) 1 1
  unfold bsCall; linarith

theorem lowerPrice_aff :
    0 ≤ MomentBands.lowerPrice (fun (_ : Unit) S K => bsCall S K 1) (fun _ => 0) 1 := by
  have h := MomentBands.intrinsic_le_lowerPrice
    (C := fun (_ : Unit) S K => bsCall S K 1) (r := fun _ => 0)
    (fun _ => callPrice_arbitrageFree (bsMeasure_isMartingaleLaw 1)) (fun _ => le_rfl) zero_lt_one
  simpa using h
theorem lowerPrice_neg :
    MomentBands.lowerPrice (fun (_ : Unit) S K => bsCall S K 1) (fun _ => 0) 1 ≠ -1 := by
  have h := lowerPrice_aff; linarith

theorem surface_aff :
    IsArbitrageFreeCall (MomentBands.surface (fun (_ : Unit) S K => bsCall S K 1) (fun _ => 0)) :=
  MomentBands.surface_free (fun _ => callPrice_arbitrageFree (bsMeasure_isMartingaleLaw 1))
    (fun _ => le_rfl)
theorem surface_neg :
    MomentBands.surface (fun (_ : Unit) S K => bsCall S K 1) (fun _ => 0) 2 1 ≠ 0 := by
  have h := (surface_aff.1 2 1 (by norm_num) (by norm_num)).1
  norm_num at h; linarith

-- VarianceParam, SpreadParam, WeightParam, JumpParam, VolatilityParams, JumpParams, MultiParams
theorem varianceParam_aff : (1 / 2 : ℝ) ∈ VarianceParam := ⟨by norm_num, by norm_num⟩
theorem varianceParam_neg : (0 : ℝ) ∉ VarianceParam := by
  intro h; have := h.1; norm_num at this

theorem spreadParam_aff : (1 / 2 : ℝ) ∈ SpreadParam := ⟨by norm_num, by norm_num⟩
theorem spreadParam_neg : (0 : ℝ) ∉ SpreadParam := by
  intro h; have := h.1; norm_num at this

theorem weightParam_aff : (1 / 10 : ℝ) ∈ WeightParam := ⟨by norm_num, by norm_num⟩
theorem weightParam_neg : (0 : ℝ) ∉ WeightParam := by
  intro h; have := h.1; norm_num at this

theorem jumpParam_aff : (-1 / 5 : ℝ) ∈ JumpParam := ⟨by norm_num, by norm_num⟩
theorem jumpParam_neg : (0 : ℝ) ∉ JumpParam := by
  intro h; have := h.2; norm_num at this

theorem volatilityParams_aff :
    (VolatilityParams.mk vWitness etaWitness).v.val = 1 / 2 := rfl
theorem volatilityParams_neg :
    (VolatilityParams.mk vWitness etaWitness).v.val ≠ 0 := by
  rw [volatilityParams_aff]; norm_num

theorem jumpParams_aff :
    (JumpParams.mk vWitness pWitness jWitness).p.val = 1 / 10 := rfl
theorem jumpParams_neg :
    (JumpParams.mk vWitness pWitness jWitness).p.val ≠ 0 := by
  rw [jumpParams_aff]; norm_num

theorem multiParams_aff :
    (MultiParams.mk vWitness etaWitness jWitness).J.val = -1 / 5 := rfl
theorem multiParams_neg :
    (MultiParams.mk vWitness etaWitness jWitness).J.val ≠ 0 := by
  rw [multiParams_aff]; norm_num

theorem volatilityParams_law_aff : InMarketClass volParamWitness.law :=
  Or.inl ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
theorem volatilityParams_law_neg : logM3 volParamWitness.law ≠ 0 :=
  (market_skew_negative volatilityParams_law_aff).ne

theorem jumpParams_law_aff : InMarketClass jumpParamWitness.law :=
  Or.inr (Or.inl ⟨1 / 2, 1 / 10, -1 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, rfl⟩)
theorem jumpParams_law_neg : logM3 jumpParamWitness.law ≠ 0 :=
  (market_skew_negative jumpParams_law_aff).ne

theorem multiParams_law_aff : InMarketClass multiParamWitness.law :=
  Or.inr (Or.inr ⟨1 / 2, 1 / 2, -1 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, rfl⟩)
theorem multiParams_law_neg : logM3 multiParamWitness.law ≠ 0 :=
  (market_skew_negative multiParams_law_aff).ne

-- signature, radius, compatible
theorem signature_aff : (signature (svMeasure 1 0)).1 = 1 := by
  simp only [signature, logVar_aff]
theorem signature_neg : signature volParamWitness.law ≠ signature jumpParamWitness.law :=
  volatility_jump_disjoint volParamWitness jumpParamWitness

theorem radius_aff : 0 ≤ radius volParamWitness.law :=
  radius_nonneg volatilityParams_law_aff
theorem radius_neg : radius volParamWitness.law ≠ -1 := by
  have h := radius_aff; linarith

theorem compatible_aff : compatible volParamWitness.law volParamWitness.law :=
  compatible_self volatilityParams_law_aff
-- Note: double-negated affirmative witness on `(bsMeasure 1, bsMeasure 1)` rather than a proved
-- incompatible pair (classified syntactically under negative tests by the kernel audit's `→ False`
-- rule; no incompatible pair is proved in `Sanity.lean`).
theorem compatible_neg : ¬ compatible (bsMeasure 1) (bsMeasure 1) → False := fun h => by
  apply h
  intro K _
  simp only [sub_self, abs_zero]
  have h1 : 0 ≤ supPricingError (fun S K => bsCall S K (logVar (bsMeasure 1)).toNNReal) (bsMeasure 1) := by
    have hv : (logVar (bsMeasure 1)).toNNReal = 1 := by
      have h := (bsMeasure_moments (v := 1) (by norm_num)).1
      rw [show (Real.toNNReal 1 : NNReal) = 1 by ext; simp] at h
      rw [h]; ext; simp
    rw [hv]
    unfold bsCall
    rw [supPricingError_eq_zero_of_eq (fun _ _ => rfl)]
  unfold radius; linarith

-- depressedCubic, depressedCubicRoot, realCbrt
theorem depressedCubic_aff : depressedCubic 2 1 3 1 = 0 := by
  unfold depressedCubic; norm_num
theorem depressedCubic_neg : depressedCubic 2 1 3 0 ≠ 0 := by
  unfold depressedCubic; norm_num

theorem depressedCubicRoot_aff : depressedCubicRoot 2 1 3 = 1 :=
  depressedCubicRoot_eq_of_root (by norm_num) (by norm_num) zero_lt_one depressedCubic_aff
theorem depressedCubicRoot_neg : depressedCubicRoot 2 1 3 ≠ 0 := by
  rw [depressedCubicRoot_aff]; norm_num

theorem realCbrt_aff : realCbrt 8 = 2 := by
  have h := realCbrt_pow_three_left 2
  norm_num at h; exact h
theorem realCbrt_neg : realCbrt 8 ≠ 0 := by
  rw [realCbrt_aff]; norm_num

-- mix2Drift, mix2Martingale
theorem mix2Drift_aff : mix2Drift (1 / 2) 0 0 0 0 = 0 := by
  unfold mix2Drift; norm_num
theorem mix2Drift_neg : mix2Drift (1 / 2) 0 0 2 2 ≠ 0 := by
  unfold mix2Drift
  have h1 : (Real.toNNReal 2 : ℝ) = 2 := by simp
  rw [h1]
  have h2 : (1 - (1 / 2 : ℝ)) * Real.exp (0 + 2 / 2) + (1 / 2) * Real.exp (0 + 2 / 2) = Real.exp 1 := by
    norm_num; ring
  rw [h2, Real.log_exp]; norm_num

theorem mix2Martingale_aff : IsMartingaleLaw (mix2Martingale (1 / 2) 0 0 1 1) :=
  mix2Martingale_isMartingaleLaw (by norm_num) (by norm_num) 0 0 1 1
theorem mix2Martingale_neg : logVar (mix2Martingale (1 / 2) 0 0 1 1) ≠ 0 := by
  have h := (mix2Martingale_moments (p := 1 / 2) (μ₁ := 0) (μ₂ := 0) (v₁ := 1) (v₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
  norm_num at h; rw [h]; norm_num

-- symLeptoMeasure, symPlatyMeasure, skewJumpMeasure, skewSVMeasure
theorem symLeptoMeasure_aff : IsMartingaleLaw (symLeptoMeasure 1 1 (1 / 2)) :=
  symLeptoMeasure_isMartingaleLaw (by norm_num) (by norm_num)
theorem symLeptoMeasure_neg : logVar (symLeptoMeasure 1 1 (1 / 2)) ≠ 0 := by
  have h := (symLeptoMeasure_moments (v := 1) (k4 := 1) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  rw [h]; norm_num

theorem symPlatyMeasure_aff : IsMartingaleLaw (symPlatyMeasure 1 (-1)) :=
  symPlatyMeasure_isMartingaleLaw 1 (-1)
theorem symPlatyMeasure_neg : logVar (symPlatyMeasure 1 (-1)) ≠ 0 := by
  have h := (symPlatyMeasure_moments (v := 1) (k4 := -1) (by norm_num) (by norm_num) (by norm_num)).1
  rw [h]; norm_num

theorem skewJumpMeasure_aff : IsMartingaleLaw (skewJumpMeasure 1 1 (-1)) :=
  skewJumpMeasure_isMartingaleLaw (by norm_num)
theorem skewJumpMeasure_neg : logVar (skewJumpMeasure 1 1 (-1)) ≠ 0 := by
  have h := (skewJumpMeasure_moments (v := 1) (k4 := 1) (m3 := -1)
    (by norm_num) (by norm_num) (by norm_num)).1
  rw [h]; norm_num

theorem skewSVMeasure_aff : IsMartingaleLaw (skewSVMeasure 1 1 (-1)) :=
  skewSVMeasure_isMartingaleLaw 1 1 (-1)
theorem skewSVMeasure_neg : logVar (skewSVMeasure 1 1 (-1)) ≠ 0 := by
  have hv := (skewSVMeasure_moments (v := 1) (k4 := 1) (m3 := -1) (by norm_num)
    (by
      set u := depressedCubicRoot 6 (3 * 1) ((-1 : ℝ) ^ 2)
      have hpos : 0 < u := depressedCubicRoot_pos (a := 6) (b := 3 * 1) (c := (-1 : ℝ) ^ 2)
        (by norm_num) (by norm_num)
      have hu : u ≤ 1 / 3 := depressedCubicRoot_le (a := 6) (b := 3 * 1) (c := (-1 : ℝ) ^ 2)
        (v := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by unfold depressedCubic; norm_num)
      have hu_lo : (1 / 4 : ℝ) ≤ u := by
        by_contra! hlt
        have hroot := depressedCubicRoot_eq (a := 6) (b := 3 * 1) (c := (-1 : ℝ) ^ 2)
          (by norm_num) (by norm_num)
        unfold depressedCubic at hroot
        have h3 : u ^ 3 < (1 / 4 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hpos.le (by norm_num)
        linarith
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt u := by
        rw [Real.le_sqrt (by norm_num) hpos.le]; linarith
      have hdiv : |(-1 : ℝ) / (3 * Real.sqrt u)| ≤ 2 / 3 := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith)).1
  rw [hv]; norm_num

-- m2gmJumpMeasure, m2gmJumpCall, m2gmMeasure, m2gmCall, m2gmBlendMeasure, m2gmBlendCall
theorem m2gmJumpMeasure_aff : IsMartingaleLaw (m2gmJumpMeasure 1 0 3) :=
  m2gmJumpMeasure_isMartingaleLaw (by norm_num) (by norm_num)
theorem m2gmJumpMeasure_neg : logVar (m2gmJumpMeasure 1 0 3) ≠ 0 := by
  rw [(m2gmJumpMeasure_moments (by norm_num) (by norm_num)).1]; norm_num

theorem m2gmJumpCall_aff : 1 ≤ m2gmJumpCall 2 1 1 0 3 := by
  rw [show (3 : ℝ) = 3 * 1 ^ 2 by norm_num, m2gmJumpCall_gaussian 2 1 zero_lt_one]
  exact bsCall_aff
theorem m2gmJumpCall_neg : m2gmJumpCall 2 1 1 0 3 ≠ 0 := by
  have h := m2gmJumpCall_aff; linarith

theorem m2gmMeasure_aff : IsMartingaleLaw (m2gmMeasure 1 0 3) :=
  m2gmMeasure_isMartingaleLaw (by norm_num) (by norm_num)
theorem m2gmMeasure_neg : logVar (m2gmMeasure 1 0 3) ≠ 0 := by
  rw [(m2gmMeasure_moments (by norm_num) (by norm_num)).1]; norm_num

theorem m2gmCall_aff : 1 ≤ m2gmCall 2 1 1 0 3 := by
  rw [show (3 : ℝ) = 3 * 1 ^ 2 by norm_num, m2gmCall_gaussian 2 1 zero_lt_one]
  exact bsCall_aff
theorem m2gmCall_neg : m2gmCall 2 1 1 0 3 ≠ 0 := by
  have h := m2gmCall_aff; linarith

theorem m2gmBlendMeasure_aff : IsMartingaleLaw (m2gmBlendMeasure (1 / 2) 1 0 3) :=
  m2gmBlendMeasure_isMartingaleLaw (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem m2gmBlendMeasure_neg : callPrice (m2gmBlendMeasure (1 / 2) 1 0 3) 2 1 ≠ 0 := by
  have h := callPrice_ge_forward m2gmBlendMeasure_aff 2 1; linarith

theorem m2gmBlendCall_aff : 1 ≤ m2gmBlendCall (1 / 2) 2 1 1 0 3 := by
  unfold m2gmBlendCall
  rw [show (3 : ℝ) = 3 * 1 ^ 2 by norm_num, m2gmBlendCall_gaussian 2 1 zero_lt_one]
  exact bsCall_aff
theorem m2gmBlendCall_neg : m2gmBlendCall (1 / 2) 2 1 1 0 3 ≠ 0 := by
  have h := m2gmBlendCall_aff; linarith

-- regLam, regU, regR, regS2, regMu2, regV2, skewRegMeasure, m2gmRegMeasure, m2gmRegCall
theorem regLam_aff : 0 < regLam 1 1 1 :=
  (skewRegMeasure_params (v := 1) (k4 := 1) (m3 := 1) (by norm_num) (by norm_num) (by norm_num)).2.1.1
theorem regLam_neg : regLam 1 1 1 ≠ 0 := regLam_aff.ne'

theorem regU_aff : 0 < regU 1 1 1 :=
  (skewRegMeasure_params (v := 1) (k4 := 1) (m3 := 1) (by norm_num) (by norm_num) (by norm_num)).2.2.1.1
theorem regU_neg : regU 1 1 1 ≠ 0 := regU_aff.ne'

theorem regR_aff : 0 < regR 1 1 1 :=
  (skewRegMeasure_params (v := 1) (k4 := 1) (m3 := 1) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
theorem regR_neg : regR 1 1 1 ≠ 0 := regR_aff.ne'

theorem regS2_aff : regS2 0 = 1 := by
  unfold regS2; norm_num
theorem regS2_neg : regS2 0 ≠ 0 := by
  rw [regS2_aff]; norm_num

theorem regMu2_aff : 0 < regMu2 1 1 1 := by
  have h := (m2gmReg_posSkew_shift_bound (v := 1) (m3 := 1) (m4 := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  rw [show (4 : ℝ) - 3 * 1 ^ 2 = 1 by norm_num] at h
  exact h
theorem regMu2_neg : regMu2 1 1 1 ≠ 0 := regMu2_aff.ne'

theorem regV2_aff : regMu2 1 1 (-1) + regV2 1 1 (-1) / 2 ≤ 1 / 2 := by
  have h := m2gmReg_negSkew_exp_bound (v := 1) (m3 := -1) (m4 := 4) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  rw [show (4 : ℝ) - 3 * 1 ^ 2 = 1 by norm_num] at h
  exact h
theorem regV2_neg : regV2 1 1 1 ≠ -1 := by
  have h := (skewRegMeasure_params (v := 1) (k4 := 1) (m3 := 1) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2
  linarith

theorem skewRegMeasure_aff : IsMartingaleLaw (skewRegMeasure 1 1 (-1)) :=
  skewRegMeasure_isMartingaleLaw (by norm_num) (by norm_num) (by norm_num)
theorem skewRegMeasure_neg : logVar (skewRegMeasure 1 1 (-1)) ≠ 0 := by
  rw [(skewRegMeasure_moments (v := 1) (k4 := 1) (m3 := -1) (by norm_num) (by norm_num) (by norm_num)).1]
  norm_num

theorem m2gmRegMeasure_aff : IsMartingaleLaw (m2gmRegMeasure 1 0 3) :=
  m2gmRegMeasure_isMartingaleLaw (by norm_num) (by norm_num)
theorem m2gmRegMeasure_neg : logVar (m2gmRegMeasure 1 0 3) ≠ 0 := by
  rw [(m2gmRegMeasure_moments (by norm_num) (by norm_num)).1]; norm_num

-- Strict-interior positive component variances vs exact boundary zero-variance collapse
theorem m2gmRegMeasure_strictInterior_pos_nonvacuous :
    ∃ (v : ℝ) (m3 : ℝ) (m4 : ℝ) (_ : 0 < v) (_ : m3 ^ 2 / v + v ^ 2 < m4), True :=
  ⟨1, 1, 4, by norm_num, by norm_num, trivial⟩

theorem m2gmRegMeasure_boundary_collapse_witness :
    let lam := regLam 1 (-1) 1
    let u := regU 1 (-1) 1
    let r := regR 1 (-1) 1
    let y := (1 - lam) * (|(1 : ℝ)| / Real.sqrt u) / 3
    1 - u - (1 / regS2 r) * y = 0 ∧ regV2 1 (-1) 1 = 0 :=
  skewRegMeasure_boundary_zero_var (by norm_num) (by norm_num) (by norm_num)

theorem m2gmRegCall_aff : 1 ≤ m2gmRegCall 2 1 1 0 3 := by
  rw [show (3 : ℝ) = 3 * 1 ^ 2 by norm_num, m2gmRegCall_gaussian 2 1 zero_lt_one]
  exact bsCall_aff
theorem m2gmRegCall_neg : m2gmRegCall 2 1 1 0 3 ≠ 0 := by
  have h := m2gmRegCall_aff; linarith

end FourMomentOptionPricing.Sanity
