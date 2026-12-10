/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.Defs
public import FourMomentOptionPricing.CallAxioms
public import FourMomentOptionPricing.GaussianMoments
public import FourMomentOptionPricing.MarketLaws

@[expose] public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

set_option maxHeartbeats 1000000

namespace FourMomentOptionPricing

/-! # Universal M2GM Core: Depressed Cubics and 2-Component Martingale Gaussian Mixtures

This module provides:
1. Existence, uniqueness, positivity, and upper bounds for the depressed cubic
   `a * u ^ 3 + b * u - c = 0` (`a > 0, c > 0`), used by both the equal-variance
   jump-skew M2GM operator (`a = 2, b = k4, c = m3^2`) and the equal-weight
   SV+shift M2GM operator (`a = 6, b = 3 * k4, c = m3^2`).
2. The general 2-component martingale Gaussian mixture `mix2Martingale`, proving
   `IsMartingaleLaw` for all weights `0 ≤ p ≤ 1` (and arbitrary real shifts and
   variances; C24) and closed-form first four central moments in the supplied
   parameters under `0 ≤ p ≤ 1`, nonnegative component variances `v₁, v₂ ≥ 0`,
   and centered component shifts `(1 - p) * μ₁ + p * μ₂ = 0` (C25).
3. Definitions of the universal Hamburger-cone operators `m2gmJumpMeasure` /
   `m2gmJumpCall`, `m2gmMeasure` / `m2gmCall`, and their convex blend
   `m2gmBlendMeasure` / `m2gmBlendCall`.
-/

/-! ## Depressed Cubic `a * u^3 + b * u - c = 0` (`a > 0, c > 0`) -/

lemma depressedCubic_cross (a b c u₁ u₂ : ℝ) :
    u₁ * depressedCubic a b c u₂ - u₂ * depressedCubic a b c u₁ =
      (u₂ - u₁) * (a * u₁ * u₂ * (u₁ + u₂) + c) := by
  unfold depressedCubic
  ring

lemma depressedCubic_pos_unique {a b c u₁ u₂ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (h₁ : depressedCubic a b c u₁ = 0) (h₂ : depressedCubic a b c u₂ = 0) :
    u₁ = u₂ := by
  rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
  · have hpos : 0 < (u₂ - u₁) * (a * u₁ * u₂ * (u₁ + u₂) + c) :=
      mul_pos (sub_pos.mpr hlt) (by positivity)
    have hzero : u₁ * depressedCubic a b c u₂ - u₂ * depressedCubic a b c u₁ = 0 := by
      rw [h₁, h₂]; ring
    linarith [depressedCubic_cross a b c u₁ u₂]
  · exact heq
  · have hpos : 0 < (u₁ - u₂) * (a * u₂ * u₁ * (u₂ + u₁) + c) :=
      mul_pos (sub_pos.mpr hgt) (by positivity)
    have hzero : u₂ * depressedCubic a b c u₁ - u₁ * depressedCubic a b c u₂ = 0 := by
      rw [h₁, h₂]; ring
    linarith [depressedCubic_cross a b c u₂ u₁]

lemma depressedCubic_le_of_nonneg {a b c u v : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v)
    (hroot : depressedCubic a b c u = 0) (hge : 0 ≤ depressedCubic a b c v) :
    u ≤ v := by
  by_contra hlt
  have hlt' : v < u := lt_of_not_ge hlt
  have hpos : 0 < (u - v) * (a * v * u * (v + u) + c) :=
    mul_pos (sub_pos.mpr hlt') (by positivity)
  have hcross := depressedCubic_cross a b c v u
  rw [hroot, mul_zero, zero_sub] at hcross
  have hle : -(u * depressedCubic a b c v) ≤ 0 := by
    have : 0 ≤ u * depressedCubic a b c v := mul_nonneg hu.le hge
    linarith
  linarith

lemma depressedCubicRoot_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < depressedCubicRoot a b c := by
  unfold depressedCubicRoot
  rw [dif_pos ⟨ha, hc⟩]
  exact (Classical.choose_spec (depressedCubic_exists_pos ha b hc)).1

lemma depressedCubicRoot_eq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    depressedCubic a b c (depressedCubicRoot a b c) = 0 := by
  unfold depressedCubicRoot
  rw [dif_pos ⟨ha, hc⟩]
  exact (Classical.choose_spec (depressedCubic_exists_pos ha b hc)).2

lemma depressedCubicRoot_eq_of_root {a b c u : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hu : 0 < u) (hroot : depressedCubic a b c u = 0) :
    depressedCubicRoot a b c = u :=
  depressedCubic_pos_unique ha hc (depressedCubicRoot_pos ha hc) hu
    (depressedCubicRoot_eq ha hc) hroot

lemma depressedCubicRoot_le {a b c v : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hv : 0 < v) (hge : 0 ≤ depressedCubic a b c v) :
    depressedCubicRoot a b c ≤ v :=
  depressedCubic_le_of_nonneg ha hc (depressedCubicRoot_pos ha hc) hv
    (depressedCubicRoot_eq ha hc) hge

lemma realCbrt_pow_three (x : ℝ) : realCbrt x ^ 3 = x := by
  unfold realCbrt
  split_ifs with hx
  · have hpos : 0 ≤ -x := by linarith
    rw [Odd.neg_pow (by decide : Odd 3), ← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num
  · have hpos : 0 ≤ x := le_of_not_gt hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num

lemma pow_three_strictMono : StrictMono (fun x : ℝ => x ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

lemma realCbrt_mul (x y : ℝ) : realCbrt (x * y) = realCbrt x * realCbrt y := by
  apply pow_three_strictMono.injective
  dsimp only
  rw [mul_pow, realCbrt_pow_three, realCbrt_pow_three, realCbrt_pow_three]

lemma realCbrt_neg (x : ℝ) : realCbrt (-x) = -realCbrt x := by
  apply pow_three_strictMono.injective
  dsimp only
  rw [Odd.neg_pow (by decide : Odd 3), realCbrt_pow_three, realCbrt_pow_three]

lemma realCbrt_pow_three_left (x : ℝ) : realCbrt (x ^ 3) = x := by
  apply pow_three_strictMono.injective
  dsimp only
  rw [realCbrt_pow_three]

lemma realCbrt_strictMono : StrictMono realCbrt := by
  intro x y hxy
  by_contra hle
  have hge : realCbrt y ≤ realCbrt x := le_of_not_gt hle
  have h3 := pow_three_strictMono.monotone hge
  rw [realCbrt_pow_three, realCbrt_pow_three] at h3
  linarith

/-- Explicit Cardano radical formula for `depressedCubicRoot a b c` for `a > 0, c > 0`
whenever the cubic discriminant `(c / (2 * a))^2 + (b / (3 * a))^3` is nonnegative
(including all `b ≥ 0`). -/
theorem depressedCubicRoot_eq_cardano {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hΔ : 0 ≤ (c / (2 * a)) ^ 2 + (b / (3 * a)) ^ 3) :
    let A := c / (2 * a)
    let B := b / (3 * a)
    let Δ := A ^ 2 + B ^ 3
    depressedCubicRoot a b c = realCbrt (A + Real.sqrt Δ) + realCbrt (A - Real.sqrt Δ) := by
  dsimp only
  set A := c / (2 * a)
  set B := b / (3 * a)
  set Δ := A ^ 2 + B ^ 3
  set r₁ := realCbrt (A + Real.sqrt Δ)
  set r₂ := realCbrt (A - Real.sqrt Δ)
  set u := r₁ + r₂
  have hA : 0 < A := by simp only [A]; positivity
  have hu_pos : 0 < u := by
    have hlt : -(A - Real.sqrt Δ) < A + Real.sqrt Δ := by linarith
    have hcbrt := realCbrt_strictMono hlt
    rw [realCbrt_neg] at hcbrt
    simp only [u, r₁, r₂]; linarith
  have hprod : r₁ * r₂ = -B := by
    simp only [r₁, r₂]
    rw [← realCbrt_mul]
    have hsq : (A + Real.sqrt Δ) * (A - Real.sqrt Δ) = (-B) ^ 3 := by
      have h1 : (A + Real.sqrt Δ) * (A - Real.sqrt Δ) = A ^ 2 - (Real.sqrt Δ) ^ 2 := by ring
      rw [h1, Real.sq_sqrt hΔ]
      simp only [Δ]; ring
    rw [hsq, realCbrt_pow_three_left]
  have hroot : depressedCubic a b c u = 0 := by
    have hu3 : u ^ 3 = r₁ ^ 3 + r₂ ^ 3 + 3 * (r₁ * r₂) * u := by simp only [u]; ring
    rw [realCbrt_pow_three, realCbrt_pow_three, hprod] at hu3
    unfold depressedCubic
    rw [hu3]
    simp only [A, B]
    field_simp [ha.ne']
    ring
  exact depressedCubicRoot_eq_of_root ha hc hu_pos hroot

/-! ## General 2-Component Martingale Gaussian Mixture -/

lemma mix2Martingale_Z_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ₁ μ₂ v₁ v₂ : ℝ) :
    0 < (1 - p) * Real.exp (μ₁ + (Real.toNNReal v₁ : ℝ) / 2) +
        p * Real.exp (μ₂ + (Real.toNNReal v₂ : ℝ) / 2) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [Real.exp_pos]
  · have h1 : 0 ≤ (1 - p) * Real.exp (μ₁ + (Real.toNNReal v₁ : ℝ) / 2) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have h2 : 0 < p * Real.exp (μ₂ + (Real.toNNReal v₂ : ℝ) / 2) :=
      mul_pos hp_pos (Real.exp_pos _)
    linarith

/-- Any 2-component martingale Gaussian mixture with `p ∈ [0, 1]` is an exact martingale law. -/
theorem mix2Martingale_isMartingaleLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ₁ μ₂ v₁ v₂ : ℝ) :
    IsMartingaleLaw (mix2Martingale p μ₁ μ₂ v₁ v₂) where
  prob := isProbabilityMeasure_add_smul (by linarith) hp0 (by ring)
  integrable_exp := integrable_add_smul (integrable_exp_gaussianReal _ _)
    (integrable_exp_gaussianReal _ _)
  integral_exp := by
    unfold mix2Martingale mix2Drift
    dsimp only
    rw [integral_add_smul (by linarith) hp0 (integrable_exp_gaussianReal _ _)
          (integrable_exp_gaussianReal _ _),
        integral_exp_gaussianReal, integral_exp_gaussianReal]
    set Z : ℝ := (1 - p) * Real.exp (μ₁ + (Real.toNNReal v₁ : ℝ) / 2) +
      p * Real.exp (μ₂ + (Real.toNNReal v₂ : ℝ) / 2)
    have hZ : 0 < Z := mix2Martingale_Z_pos hp0 hp1 μ₁ μ₂ v₁ v₂
    have e1 : -Real.log Z + μ₁ + (Real.toNNReal v₁ : ℝ) / 2 =
        -Real.log Z + (μ₁ + (Real.toNNReal v₁ : ℝ) / 2) := by ring
    have e2 : -Real.log Z + μ₂ + (Real.toNNReal v₂ : ℝ) / 2 =
        -Real.log Z + (μ₂ + (Real.toNNReal v₂ : ℝ) / 2) := by ring
    rw [e1, e2, Real.exp_add (-Real.log Z), Real.exp_add (-Real.log Z),
      Real.exp_neg, Real.exp_log hZ]
    have hfact :
        (1 - p) * (Z⁻¹ * Real.exp (μ₁ + (Real.toNNReal v₁ : ℝ) / 2)) +
        p * (Z⁻¹ * Real.exp (μ₂ + (Real.toNNReal v₂ : ℝ) / 2)) = Z⁻¹ * Z := by
      simp only [Z]; ring
    rw [hfact, inv_mul_cancel₀ hZ.ne']

/-- Exact first four central moments of `mix2Martingale` in the supplied parameters under
`0 ≤ p ≤ 1`, nonnegative component variances `v₁, v₂ ≥ 0`, and centered component shifts
`(1 - p) * μ₁ + p * μ₂ = 0`. -/
theorem mix2Martingale_moments {p μ₁ μ₂ v₁ v₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hcenter : (1 - p) * μ₁ + p * μ₂ = 0) :
    logMean (mix2Martingale p μ₁ μ₂ v₁ v₂) = mix2Drift p μ₁ μ₂ v₁ v₂ ∧
    logVar (mix2Martingale p μ₁ μ₂ v₁ v₂) = (1 - p) * (μ₁ ^ 2 + v₁) + p * (μ₂ ^ 2 + v₂) ∧
    logM3 (mix2Martingale p μ₁ μ₂ v₁ v₂) =
      (1 - p) * (μ₁ ^ 3 + 3 * μ₁ * v₁) + p * (μ₂ ^ 3 + 3 * μ₂ * v₂) ∧
    logM4 (mix2Martingale p μ₁ μ₂ v₁ v₂) =
      (1 - p) * (μ₁ ^ 4 + 6 * μ₁ ^ 2 * v₁ + 3 * v₁ ^ 2) +
      p * (μ₂ ^ 4 + 6 * μ₂ ^ 2 * v₂ + 3 * v₂ ^ 2) := by
  have h1p : 0 ≤ 1 - p := by linarith
  set c := mix2Drift p μ₁ μ₂ v₁ v₂
  have hmean : logMean (mix2Martingale p μ₁ μ₂ v₁ v₂) = c := by
    unfold logMean mix2Martingale
    dsimp only
    rw [integral_mix2 h1p hp0 (integrable_self_gaussianReal _ _) (integrable_self_gaussianReal _ _),
      integral_id_gaussianReal, integral_id_gaussianReal]
    linear_combination hcenter
  have key : ∀ n : ℕ,
      ∫ x, (x - logMean (mix2Martingale p μ₁ μ₂ v₁ v₂)) ^ n ∂(mix2Martingale p μ₁ μ₂ v₁ v₂) =
        (1 - p) * ∫ x, (x - c) ^ n ∂(gaussianReal (c + μ₁) v₁.toNNReal) +
        p * ∫ x, (x - c) ^ n ∂(gaussianReal (c + μ₂) v₂.toNNReal) := by
    intro n
    rw [hmean]
    unfold mix2Martingale
    dsimp only
    rw [integral_mix2 h1p hp0 (integrable_pow_sub_gaussianReal _ _ _ n)
      (integrable_pow_sub_gaussianReal _ _ _ n)]
  refine ⟨hmean, ?_, ?_, ?_⟩
  · unfold logVar
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.1, (integral_sub_pow_gaussianReal _ _ _).2.1,
      Real.coe_toNNReal _ hv₁, Real.coe_toNNReal _ hv₂]
    ring
  · unfold logM3
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.2.1,
      (integral_sub_pow_gaussianReal _ _ _).2.2.1,
      Real.coe_toNNReal _ hv₁, Real.coe_toNNReal _ hv₂]
    ring
  · unfold logM4
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.2.2,
      (integral_sub_pow_gaussianReal _ _ _).2.2.2,
      Real.coe_toNNReal _ hv₁, Real.coe_toNNReal _ hv₂]
    ring

end FourMomentOptionPricing
