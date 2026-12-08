/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.CallAxioms
public import FourMomentOptionPricing.MarketLaws
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Linear Interpolation, Gaussian Convolution Variance Contraction, and Uniform-in-K Call Curvature

Three foundational analytic components (zero `erf`, pure elementary calculus):
1. `lerp_error_1d` and `lerp_error_2d`: 2nd-order linear interpolation remainder `(b-a)^2 / 8 * M`.
2. `variance_contraction`: convolving two martingale laws by `bsMeasure h` (`h ≥ 0`) contracts
   their uniform strike distance `sup_K |C_μ(1, K) - C_ν(1, K)|`, plus exact convolution identities
   for `bsMeasure`, `svMeasure`, `jumpMeasure`, and `multiScaleMeasure`.
3. `gaussian_call_curvature`: exact second derivative bound of `x ↦ w(x) * callPrice(N(log F - s²/2, s²), 1, K)`
   uniformly over ALL strikes `K > 0`, using `stdTail` + Black-Scholes identity `F φ(d₁) = K φ(d₂)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace FourMomentOptionPricing.CallCurvature

/-! ### 1. 1D and 2D Linear Interpolation Remainder -/

private lemma rolle_interval {L H a b : ℝ} {f g : ℝ → ℝ}
    (h : ∀ z ∈ Icc L H, HasDerivAt f (g z) z)
    (hl : L ≤ a) (hab : a < b) (hr : b ≤ H) (ha : f a = 0) (hb : f b = 0) :
    ∃ z ∈ Ioo a b, g z = 0 := by
  have sub := Icc_subset_Icc hl hr
  exact exists_hasDerivAt_eq_zero hab
    (fun z hz => (h z (sub hz)).continuousAt.continuousWithinAt)
    (ha.trans hb.symm) (fun z hz => h z (sub ⟨hz.1.le, hz.2.le⟩))

theorem lerp_error_1d {a b M x : ℝ} {f f' f'' : ℝ → ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Icc a b, HasDerivAt f' (f'' z) z)
    (hM : ∀ z ∈ Ioo a b, |f'' z| ≤ M) :
    let lam := if a = b then (0 : ℝ) else (x - a) / (b - a)
    |f x - ((1 - lam) * f a + lam * f b)| ≤ (b - a) ^ 2 / 8 * M := by
  intro lam
  by_cases heq : a = b
  · subst heq
    have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    simp [lam]
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have hlam : lam = (x - a) / (b - a) := if_neg heq
  rw [hlam]
  by_cases hxa : x = a
  · subst hxa; simp only [sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero, abs_zero]
    positivity
  by_cases hxb : x = b
  · subst hxb; simp only [div_self hba.ne', sub_self, zero_mul, one_mul, zero_add, abs_zero]
    positivity
  have hax : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
  have hxb' : x < b := lt_of_le_of_ne hx.2 hxb
  set L : ℝ → ℝ := fun z => (1 - (z - a) / (b - a)) * f a + ((z - a) / (b - a)) * f b
  set q : ℝ := (f x - L x) / ((x - a) * (x - b))
  set g : ℝ → ℝ := fun z => f z - L z - q * ((z - a) * (z - b))
  set g' : ℝ → ℝ := fun z => f' z - (f b - f a) / (b - a) - q * (2 * z - a - b)
  set g'' : ℝ → ℝ := fun z => f'' z - 2 * q
  have hL_deriv : ∀ z, HasDerivAt L ((f b - f a) / (b - a)) z := by
    intro z
    have h1 : HasDerivAt (fun y => (y - a) / (b - a)) (1 / (b - a)) z :=
      ((hasDerivAt_id z).sub_const a).div_const (b - a)
    have h2 : HasDerivAt (fun y => 1 - (y - a) / (b - a)) (-(1 / (b - a))) z := h1.const_sub 1
    exact ((h2.mul_const (f a)).add (h1.mul_const (f b))).congr_deriv (by ring)
  have hq_deriv : ∀ z, HasDerivAt (fun y => q * ((y - a) * (y - b))) (q * (2 * z - a - b)) z := by
    intro z
    have h1 := ((hasDerivAt_id z).sub_const a).mul ((hasDerivAt_id z).sub_const b)
    exact (h1.const_mul q).congr_deriv (by simp only [id_eq]; ring)
  have hg : ∀ z ∈ Icc a b, HasDerivAt g (g' z) z := fun z hz =>
    ((hf z hz).sub (hL_deriv z)).sub (hq_deriv z)
  have hg' : ∀ z ∈ Icc a b, HasDerivAt g' (g'' z) z := by
    intro z hz
    have h1 : HasDerivAt (fun y => q * (2 * y - a - b)) (2 * q) z := by
      have h := (((hasDerivAt_id z).const_mul 2).sub_const a).sub_const b
      exact (h.const_mul q).congr_deriv (by ring)
    exact ((hf' z hz).sub_const _).sub h1
  have hga : g a = 0 := by simp [g, L]
  have hgb : g b = 0 := by simp [g, L, div_self hba.ne']
  have hden : (x - a) * (x - b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hax.ne') (sub_ne_zero.mpr hxb'.ne)
  have hgx : g x = 0 := by
    simp only [g, q, div_mul_cancel₀ _ hden]; ring
  obtain ⟨z1, ⟨hz1a, hz1x⟩, hgz1⟩ := rolle_interval hg le_rfl hax hx.2 hga hgx
  obtain ⟨z2, ⟨hz2x, hz2b⟩, hgz2⟩ := rolle_interval hg hx.1 hxb' le_rfl hgx hgb
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ0⟩ :=
    rolle_interval hg' hz1a.le (hz1x.trans hz2x) hz2b.le hgz1 hgz2
  have hξ_mem : ξ ∈ Ioo a b := ⟨hz1a.trans hξ1, hξ2.trans hz2b⟩
  have h2q : 2 * q = f'' ξ := by linarith [show f'' ξ - 2 * q = 0 from hξ0]
  have hq_le : |q| ≤ M / 2 := by
    have h1 := hM ξ hξ_mem
    rw [← h2q, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hprod_le : |(x - a) * (x - b)| ≤ (b - a) ^ 2 / 4 := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hax), abs_of_neg (sub_neg.mpr hxb')]
    nlinarith [sq_nonneg (x - (a + b) / 2)]
  have hdiff : f x - L x = q * ((x - a) * (x - b)) := (div_mul_cancel₀ _ hden).symm
  calc |f x - L x| = |q| * |(x - a) * (x - b)| := by rw [hdiff, abs_mul]
    _ ≤ (M / 2) * ((b - a) ^ 2 / 4) := mul_le_mul hq_le hprod_le (abs_nonneg _) (by positivity)
    _ = (b - a) ^ 2 / 8 * M := by ring

theorem lerp_error_2d {t0 t1 x0 x1 Mt Mx t x : ℝ} {f : ℝ → ℝ → ℝ}
    (ht : t0 ≤ t1) (hx : x0 ≤ x1) (htm : t ∈ Icc t0 t1) (hxm : x ∈ Icc x0 x1)
    (hMt : ∃ ft ft' : ℝ → ℝ, ∀ z ∈ Icc t0 t1, HasDerivAt (fun s => f s x) (ft z) z ∧
      HasDerivAt ft (ft' z) z ∧ (z ∈ Ioo t0 t1 → |ft' z| ≤ Mt))
    (hMx0 : ∃ fx fx' : ℝ → ℝ, ∀ z ∈ Icc x0 x1, HasDerivAt (fun y => f t0 y) (fx z) z ∧
      HasDerivAt fx (fx' z) z ∧ (z ∈ Ioo x0 x1 → |fx' z| ≤ Mx))
    (hMx1 : ∃ fx fx' : ℝ → ℝ, ∀ z ∈ Icc x0 x1, HasDerivAt (fun y => f t1 y) (fx z) z ∧
      HasDerivAt fx (fx' z) z ∧ (z ∈ Ioo x0 x1 → |fx' z| ≤ Mx)) :
    let lt := if t0 = t1 then (0 : ℝ) else (t - t0) / (t1 - t0)
    let lx := if x0 = x1 then (0 : ℝ) else (x - x0) / (x1 - x0)
    |f t x - ((1 - lt) * ((1 - lx) * f t0 x0 + lx * f t0 x1) +
              lt * ((1 - lx) * f t1 x0 + lx * f t1 x1))| ≤
      (t1 - t0) ^ 2 / 8 * Mt + (x1 - x0) ^ 2 / 8 * Mx := by
  intro lt lx
  obtain ⟨ft, ft', hft⟩ := hMt
  obtain ⟨fx0, fx0', hfx0⟩ := hMx0
  obtain ⟨fx1, fx1', hfx1⟩ := hMx1
  have eT := lerp_error_1d ht htm (fun z hz => (hft z hz).1) (fun z hz => (hft z hz).2.1)
    (fun z hz => (hft z ⟨hz.1.le, hz.2.le⟩).2.2 hz)
  have eX0 := lerp_error_1d hx hxm (fun z hz => (hfx0 z hz).1) (fun z hz => (hfx0 z hz).2.1)
    (fun z hz => (hfx0 z ⟨hz.1.le, hz.2.le⟩).2.2 hz)
  have eX1 := lerp_error_1d hx hxm (fun z hz => (hfx1 z hz).1) (fun z hz => (hfx1 z hz).2.1)
    (fun z hz => (hfx1 z ⟨hz.1.le, hz.2.le⟩).2.2 hz)
  have hlt0 : 0 ≤ lt := by
    dsimp [lt]; split_ifs with h; · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr htm.1) (sub_nonneg.mpr ht)
  have hlt1 : lt ≤ 1 := by
    dsimp [lt]; split_ifs with h; · exact zero_le_one
    · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne ht h))]; linarith [htm.2]
  have h1lt : 0 ≤ 1 - lt := sub_nonneg.mpr hlt1
  set c0 := (1 - lx) * f t0 x0 + lx * f t0 x1
  set c1 := (1 - lx) * f t1 x0 + lx * f t1 x1
  have hsplit : f t x - ((1 - lt) * c0 + lt * c1) =
      (f t x - ((1 - lt) * f t0 x + lt * f t1 x)) +
      (1 - lt) * (f t0 x - c0) + lt * (f t1 x - c1) := by ring
  rw [hsplit]
  calc |(f t x - ((1 - lt) * f t0 x + lt * f t1 x)) +
        (1 - lt) * (f t0 x - c0) + lt * (f t1 x - c1)|
      ≤ |f t x - ((1 - lt) * f t0 x + lt * f t1 x)| +
        |(1 - lt) * (f t0 x - c0)| + |lt * (f t1 x - c1)| := by
        calc _ ≤ |(f t x - ((1 - lt) * f t0 x + lt * f t1 x)) + (1 - lt) * (f t0 x - c0)| +
                 |lt * (f t1 x - c1)| := abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
    _ = |f t x - ((1 - lt) * f t0 x + lt * f t1 x)| +
        (1 - lt) * |f t0 x - c0| + lt * |f t1 x - c1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1lt, abs_of_nonneg hlt0]
    _ ≤ (t1 - t0) ^ 2 / 8 * Mt + (1 - lt) * ((x1 - x0) ^ 2 / 8 * Mx) +
        lt * ((x1 - x0) ^ 2 / 8 * Mx) := by
        gcongr
    _ = (t1 - t0) ^ 2 / 8 * Mt + (x1 - x0) ^ 2 / 8 * Mx := by ring

/-! ### 2. Gaussian Convolution and Variance Contraction -/

lemma conv_smul_add {μ₁ μ₂ ν : Measure ℝ} [SFinite ν] {w₁ w₂ : ENNReal} :
    (w₁ • μ₁ + w₂ • μ₂) ∗ ν = w₁ • (μ₁ ∗ ν) + w₂ • (μ₂ ∗ ν) := by
  ext s hs
  have hmeas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_add
  simp only [Measure.conv, Measure.map_apply hmeas hs, Measure.add_apply, Measure.smul_apply,
    Measure.prod_apply (hmeas hs), lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

lemma conv_smul_add3 {μ₁ μ₂ μ₃ ν : Measure ℝ} [SFinite ν] {w₁ w₂ w₃ : ENNReal} :
    (w₁ • μ₁ + w₂ • μ₂ + w₃ • μ₃) ∗ ν =
      w₁ • (μ₁ ∗ ν) + w₂ • (μ₂ ∗ ν) + w₃ • (μ₃ ∗ ν) := by
  ext s hs
  have hmeas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_add
  simp only [Measure.conv, Measure.map_apply hmeas hs, Measure.add_apply, Measure.smul_apply,
    Measure.prod_apply (hmeas hs), lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

lemma bsMeasure_conv_bsMeasure (v h : NNReal) :
    bsMeasure v ∗ bsMeasure h = bsMeasure (v + h) := by
  unfold bsMeasure
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  push_cast; ring

lemma svMeasure_add_var {v η h : ℝ} (hv : 0 ≤ v) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hh : 0 ≤ h) :
    let a := v * η
    let v' := v + h
    svMeasure v η ∗ bsMeasure h.toNNReal =
      ENNReal.ofReal (1 / 2) • bsMeasure (Real.toNNReal (v' - a)) +
      ENNReal.ofReal (1 / 2) • bsMeasure (Real.toNNReal (v' + a)) := by
  intro a v'
  have : IsProbabilityMeasure (bsMeasure h.toNNReal) := (bsMeasure_isMartingaleLaw h.toNNReal).prob
  unfold svMeasure
  rw [conv_smul_add, bsMeasure_conv_bsMeasure, bsMeasure_conv_bsMeasure]
  have h1 : (v * (1 - η)).toNNReal + h.toNNReal = (v' - a).toNNReal := by
    apply Subtype.ext
    have ha1 : 0 ≤ v * (1 - η) := mul_nonneg hv (by linarith)
    have ha2 : 0 ≤ v' - a := by dsimp [v', a]; nlinarith
    simp [Real.coe_toNNReal _ ha1, Real.coe_toNNReal _ hh, Real.coe_toNNReal _ ha2, v', a]
    ring
  have h2 : (v * (1 + η)).toNNReal + h.toNNReal = (v' + a).toNNReal := by
    apply Subtype.ext
    have ha1 : 0 ≤ v * (1 + η) := mul_nonneg hv (by linarith)
    have ha2 : 0 ≤ v' + a := by dsimp [v', a]; nlinarith
    simp [Real.coe_toNNReal _ ha1, Real.coe_toNNReal _ hh, Real.coe_toNNReal _ ha2, v', a]
    ring
  rw [h1, h2]

lemma jumpMeasure_add_var {v0 p J h : ℝ} (hv0 : 0 ≤ v0) (hh : 0 ≤ h) :
    jumpMeasure v0 p J ∗ bsMeasure h.toNNReal = jumpMeasure (v0 + h) p J := by
  have : IsProbabilityMeasure (bsMeasure h.toNNReal) := (bsMeasure_isMartingaleLaw h.toNNReal).prob
  unfold jumpMeasure jumpDrift bsMeasure
  dsimp only
  rw [conv_smul_add, gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal]
  have hv : v0.toNNReal + h.toNNReal = (v0 + h).toNNReal := by
    apply Subtype.ext
    simp [Real.coe_toNNReal _ hv0, Real.coe_toNNReal _ hh, Real.coe_toNNReal _ (add_nonneg hv0 hh)]
  rw [hv, Real.coe_toNNReal _ hh]
  congr 2 <;> congr 1 <;> ring

lemma multiScaleMeasure_add_var {v u J h : ℝ} (hv : 0 < v) (hv2 : 0 ≤ v - u / 2)
    (hvu : 0 ≤ v + u) (hh : 0 ≤ h) :
    let v' := v + h
    multiScaleMeasure v (u / v) J ∗ bsMeasure h.toNNReal =
      multiScaleMeasure v' (u / v') J := by
  intro v'
  have hv' : 0 < v' := lt_of_lt_of_le hv (by linarith)
  have h1 : v * (1 + u / v) = v + u := by field_simp [hv.ne']
  have h2 : v * (1 - u / v / 2) = v - u / 2 := by field_simp [hv.ne']
  have h1' : v' * (1 + u / v') = v' + u := by field_simp [hv'.ne']
  have h2' : v' * (1 - u / v' / 2) = v' - u / 2 := by field_simp [hv'.ne']
  have hdrift : multiScaleDrift v (u / v) J + -(h / 2) = multiScaleDrift v' (u / v') J := by
    unfold multiScaleDrift
    rw [h1, h2, h1', h2']
    set S := (1 / 2 : ℝ) * Real.exp (v / 2) +
      (1 / 4 : ℝ) * Real.exp (J + (v + u) / 2) +
      (1 / 4 : ℝ) * Real.exp (-(J / 2) + (v - u / 2) / 2)
    have hS : 0 < S := by positivity
    have hS' : (1 / 2 : ℝ) * Real.exp (v' / 2) +
        (1 / 4 : ℝ) * Real.exp (J + (v' + u) / 2) +
        (1 / 4 : ℝ) * Real.exp (-(J / 2) + (v' - u / 2) / 2) = Real.exp (h / 2) * S := by
      dsimp [v', S]
      have e1 : Real.exp ((v + h) / 2) = Real.exp (h / 2) * Real.exp (v / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (J + (v + h + u) / 2) = Real.exp (h / 2) * Real.exp (J + (v + u) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have e3 : Real.exp (-(J / 2) + (v + h - u / 2) / 2) =
          Real.exp (h / 2) * Real.exp (-(J / 2) + (v - u / 2) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2, e3]; ring
    rw [hS', Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp]
    ring
  have : IsProbabilityMeasure (bsMeasure h.toNNReal) := (bsMeasure_isMartingaleLaw h.toNNReal).prob
  unfold multiScaleMeasure bsMeasure
  dsimp only
  rw [conv_smul_add3, gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal,
    gaussianReal_conv_gaussianReal, Real.coe_toNNReal _ hh, h1, h2, h1', h2']
  have hv_eq : v.toNNReal + h.toNNReal = v'.toNNReal := by
    apply Subtype.ext
    simp [Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ hh, Real.coe_toNNReal _ hv'.le, v']
  have hv1_eq : (v + u).toNNReal + h.toNNReal = (v' + u).toNNReal := by
    apply Subtype.ext
    simp [Real.coe_toNNReal _ hvu, Real.coe_toNNReal _ hh,
      Real.coe_toNNReal _ (by dsimp [v']; linarith : 0 ≤ v' + u), v']
    ring
  have hv2_eq : (v - u / 2).toNNReal + h.toNNReal = (v' - u / 2).toNNReal := by
    apply Subtype.ext
    simp [Real.coe_toNNReal _ hv2, Real.coe_toNNReal _ hh,
      Real.coe_toNNReal _ (by dsimp [v']; linarith : 0 ≤ v' - u / 2), v']
    ring
  rw [hv_eq, hv1_eq, hv2_eq]
  have hd1 : multiScaleDrift v (u / v) J + -h / 2 = multiScaleDrift v' (u / v') J := by
    linarith [hdrift]
  have hd2 : multiScaleDrift v (u / v) J + J + -h / 2 = multiScaleDrift v' (u / v') J + J := by
    linarith [hdrift]
  have hd3 : multiScaleDrift v (u / v) J - J / 2 + -h / 2 = multiScaleDrift v' (u / v') J - J / 2 := by
    linarith [hdrift]
  rw [hd1, hd2, hd3]

/-- Call price under convolution with `bsMeasure h` is a martingale-tilted average of shifted strikes. -/
lemma callPrice_conv_bsMeasure {μ : Measure ℝ} (hμ : IsMartingaleLaw μ)
    (h : NNReal) {K : ℝ} (hK : 0 < K) :
    callPrice (μ ∗ bsMeasure h) 1 K =
      ∫ y, Real.exp y * callPrice μ 1 (K * Real.exp (-y)) ∂(bsMeasure h) := by
  have := hμ.prob
  have hbs := bsMeasure_isMartingaleLaw h
  have := hbs.prob
  unfold callPrice
  rw [Measure.conv, integral_map (by fun_prop)]
  · let F : ℝ → ℝ → ℝ := fun x y => max (1 * Real.exp (x + y) - K) 0
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod (bsMeasure h)) := by
      have : Continuous (Function.uncurry F) :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_fst.add continuous_snd))).sub
          continuous_const).max continuous_const
      exact this.aestronglyMeasurable
    have hF_int : Integrable (Function.uncurry F) (μ.prod (bsMeasure h)) := by
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp p.1 * Real.exp p.2) (μ.prod (bsMeasure h)) :=
        hμ.integrable_exp.mul_prod hbs.integrable_exp
      refine hdom.mono' hF_meas (Filter.Eventually.of_forall fun p => ?_)
      change ‖max (1 * Real.exp (p.1 + p.2) - K) 0‖ ≤ Real.exp p.1 * Real.exp p.2
      rw [Real.norm_of_nonneg (le_max_right _ _), one_mul, Real.exp_add]
      exact max_le (by linarith) (by positivity)
    change ∫ z : ℝ × ℝ, Function.uncurry F z ∂(μ.prod (bsMeasure h)) = _
    rw [MeasureTheory.integral_prod_symm _ hF_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry, F, one_mul]
    rw [mul_max_of_nonneg _ _ (Real.exp_pos y).le, mul_zero, mul_sub]
    congr 2
    · rw [Real.exp_add, mul_comm]
    · rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · have hmeas : Continuous (fun z : ℝ => max (1 * Real.exp z - K) 0) :=
      ((continuous_const.mul Real.continuous_exp).sub continuous_const).max continuous_const
    exact hmeas.aestronglyMeasurable

/-- Convolving two martingale laws by `bsMeasure h` contracts their uniform strike distance! -/
theorem sup_diff_conv_bsMeasure_le {μ ν : Measure ℝ}
    (hμ : IsMartingaleLaw μ) (hν : IsMartingaleLaw ν) (h : NNReal) {B : ℝ}
    (hB : ∀ K' : ℝ, 0 < K' → |callPrice μ 1 K' - callPrice ν 1 K'| ≤ B)
    {K : ℝ} (hK : 0 < K) :
    |callPrice (μ ∗ bsMeasure h) 1 K - callPrice (ν ∗ bsMeasure h) 1 K| ≤ B := by
  have hbs := bsMeasure_isMartingaleLaw h
  have := hbs.prob
  rw [callPrice_conv_bsMeasure hμ h hK, callPrice_conv_bsMeasure hν h hK]
  have hint (η : Measure ℝ) (hη : IsMartingaleLaw η) :
      Integrable (fun y => Real.exp y * callPrice η 1 (K * Real.exp (-y))) (bsMeasure h) := by
    have := hη.prob
    refine hbs.integrable_exp.mono' ?_ ?_
    · have hlip : LipschitzWith 1 (fun k : ℝ => callPrice η 1 k) := by
        refine LipschitzWith.of_dist_le_mul fun k1 k2 => ?_
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        unfold callPrice
        have hint_k (k : ℝ) : Integrable (fun x => max (1 * Real.exp x - k) 0) η := by
          refine (hη.integrable_exp.add (integrable_const |k|)).mono' ?_ ?_
          · exact (((continuous_const.mul Real.continuous_exp).sub continuous_const).max
              continuous_const).aestronglyMeasurable
          · filter_upwards with x
            rw [Real.norm_of_nonneg (le_max_right _ _)]
            have hx : 1 * Real.exp x - k ≤ Real.exp x + |k| := by linarith [neg_le_abs k]
            exact max_le hx (add_nonneg (Real.exp_pos x).le (abs_nonneg k))
        rw [← integral_sub (hint_k k1) (hint_k k2)]
        calc |∫ x, (max (1 * Real.exp x - k1) 0 - max (1 * Real.exp x - k2) 0) ∂η|
            ≤ ∫ x, |max (1 * Real.exp x - k1) 0 - max (1 * Real.exp x - k2) 0| ∂η :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _x, |k1 - k2| ∂η := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
              dsimp only
              have h1 := le_abs_self (k1 - k2)
              have h2 := neg_le_abs (k1 - k2)
              rcases le_total (1 * Real.exp x - k1) 0 with ha | ha <;>
                rcases le_total (1 * Real.exp x - k2) 0 with hb | hb
              · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
              · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]; linarith
              · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]; linarith
              · rw [max_eq_left ha, max_eq_left hb, show (1 * Real.exp x - k1) - (1 * Real.exp x - k2) = -(k1 - k2) by ring, abs_neg]
          _ = |k1 - k2| := by simp
      have hcont : Continuous (fun y : ℝ => callPrice η 1 (K * Real.exp (-y))) :=
        hlip.continuous.comp (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
      exact (Real.continuous_exp.mul hcont).aestronglyMeasurable
    · filter_upwards with y
      have hbd := (callPrice_arbitrageFree hη).1 1 (K * Real.exp (-y)) zero_lt_one
        (mul_pos hK (Real.exp_pos _))
      have h0 : 0 ≤ callPrice η 1 (K * Real.exp (-y)) := (le_max_right _ _).trans hbd.1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hbd.2
  rw [← integral_sub (hint μ hμ) (hint ν hν)]
  calc |∫ y, (Real.exp y * callPrice μ 1 (K * Real.exp (-y)) -
              Real.exp y * callPrice ν 1 (K * Real.exp (-y))) ∂(bsMeasure h)|
      ≤ ∫ y, |Real.exp y * callPrice μ 1 (K * Real.exp (-y)) -
              Real.exp y * callPrice ν 1 (K * Real.exp (-y))| ∂(bsMeasure h) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, Real.exp y * B ∂(bsMeasure h) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hbs.integrable_exp.mul_const B) (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos y)]
        exact mul_le_mul_of_nonneg_left (hB _ (mul_pos hK (Real.exp_pos _))) (Real.exp_pos y).le
    _ = B := by rw [integral_mul_const, hbs.integral_exp, one_mul]

/-! ### 3. Uniform-in-K Gaussian Call Curvature (Zero `erf`!) -/

noncomputable def stdPhi (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)

noncomputable def stdTail (a : ℝ) : ℝ :=
  ∫ u in Ioi a, stdPhi u

lemma stdPhi_pos (u : ℝ) : 0 < stdPhi u := by
  unfold stdPhi; positivity

lemma stdPhi_even (u : ℝ) : stdPhi (-u) = stdPhi u := by
  unfold stdPhi; ring_nf

lemma hasDerivAt_stdPhi (u : ℝ) : HasDerivAt stdPhi (-u * stdPhi u) u := by
  unfold stdPhi
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
    have h := ((hasDerivAt_pow 2 u).neg).div_const 2
    exact h.congr_deriv (by ring)
  exact (h1.exp.const_mul _).congr_deriv (by ring)

lemma integrable_stdPhi : Integrable stdPhi volume := by
  unfold stdPhi
  have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  have heq : (fun u : ℝ => Real.exp (-u ^ 2 / 2)) = fun u => Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    ext u; ring_nf
  exact (heq ▸ h).const_mul _

lemma integral_stdPhi : ∫ u, stdPhi u = 1 := by
  unfold stdPhi
  rw [integral_const_mul]
  have heq : (fun u : ℝ => Real.exp (-u ^ 2 / 2)) = fun u => Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    ext u; ring_nf
  rw [heq, integral_gaussian (1 / 2 : ℝ)]
  have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [h2, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

lemma stdTail_nonneg (a : ℝ) : 0 ≤ stdTail a :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => (stdPhi_pos u).le

lemma stdTail_le_one (a : ℝ) : stdTail a ≤ 1 := by
  rw [← integral_stdPhi]
  exact setIntegral_le_integral integrable_stdPhi (Filter.Eventually.of_forall fun u => (stdPhi_pos u).le)

lemma hasDerivAt_stdTail (a : ℝ) : HasDerivAt stdTail (-stdPhi a) a := by
  have hcont : Continuous stdPhi := by unfold stdPhi; fun_prop
  have h_eq : ∀ x : ℝ, stdTail x = stdTail a - ∫ u in a..x, stdPhi u := by
    intro x
    rcases le_total a x with hax | hxa
    · have hunion : Ioi a = Ioc a x ∪ Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hax).symm
      have hdisj : Disjoint (Ioc a x) (Ioi x) := Set.Ioc_disjoint_Ioi_same
      have hsplit : stdTail a = (∫ u in Ioc a x, stdPhi u) + stdTail x := by
        unfold stdTail
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          integrable_stdPhi.integrableOn integrable_stdPhi.integrableOn]
      rw [intervalIntegral.integral_of_le hax]
      linarith
    · have hunion : Ioi x = Ioc x a ∪ Ioi a := (Set.Ioc_union_Ioi_eq_Ioi hxa).symm
      have hdisj : Disjoint (Ioc x a) (Ioi a) := Set.Ioc_disjoint_Ioi_same
      have hsplit : stdTail x = (∫ u in Ioc x a, stdPhi u) + stdTail a := by
        unfold stdTail
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          integrable_stdPhi.integrableOn integrable_stdPhi.integrableOn]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxa]
      linarith
  have hfun : stdTail = fun x => stdTail a - ∫ u in a..x, stdPhi u := funext h_eq
  rw [hfun]
  have hd : HasDerivAt (fun x => ∫ u in a..x, stdPhi u) (stdPhi a) a :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a a)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  simpa using hd.const_sub (stdTail a)

/-! ### Elementary Polynomial Bounds on `φ`, `|u| φ`, and `u² φ` -/

lemma stdPhi_le (u : ℝ) : stdPhi u ≤ 2 / 5 := by
  unfold stdPhi
  have h1 : Real.exp (-u ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have hpi : (25 / 4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have hsq : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    linarith
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) h1).trans hinv

lemma abs_mul_stdPhi_le (u : ℝ) : |u| * stdPhi u ≤ 1 / 4 := by
  unfold stdPhi
  have hsq_nn : 0 ≤ u ^ 2 / 2 := by positivity
  have hexp : 1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
    have h := Real.sum_le_exp_of_nonneg hsq_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h
    linarith
  have hpi : (628 / 100 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have hexp_pos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  have hrhs : |u| * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) ≤ 1 / 4 := by
    rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg]
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) hexp_pos
    have heq : |u| * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (u ^ 2 / 2))⁻¹ =
        |u| / (Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2)) := by
      field_simp [hden_pos.ne']
    rw [heq, div_le_iff₀ hden_pos]
    have hsq_ineq : (4 * |u|) ^ 2 ≤ (Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      have hpoly : 16 * u ^ 2 ≤ (628 / 100 : ℝ) * (1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2) ^ 2 := by
        nlinarith [sq_nonneg (u ^ 2 - 1), sq_nonneg (u ^ 2), sq_nonneg (u ^ 2 - 2)]
      have h1 : (1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2) ^ 2 ≤ (Real.exp (u ^ 2 / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp 2
      nlinarith [hpi, hpoly, h1, sq_nonneg (1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2)]
    have h4u : 4 * |u| ≤ Real.sqrt (2 * Real.pi) * Real.exp (u ^ 2 / 2) := by
      nlinarith [abs_nonneg u, hden_pos, hsq_ineq]
    linarith
  simpa [mul_assoc] using hrhs

lemma sq_mul_stdPhi_le (u : ℝ) : u ^ 2 * stdPhi u ≤ 3 / 10 := by
  unfold stdPhi
  set t := u ^ 2
  have ht : 0 ≤ t := sq_nonneg u
  have hsq_nn : 0 ≤ t / 2 := by positivity
  have hexp : 1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 ≤
      Real.exp (t / 2) := by
    have h := Real.sum_le_exp_of_nonneg hsq_nn 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h
    norm_num at h ⊢
    linarith
  have hpi : (25 / 4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
  have hsqrt : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hexp_pos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hrhs : t * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t / 2) ≤ 3 / 10 := by
    rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (t / 2) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) hexp_pos
    have heq : t * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (t / 2))⁻¹ =
        t / (Real.sqrt (2 * Real.pi) * Real.exp (t / 2)) := by
      field_simp [hden_pos.ne']
    rw [heq, div_le_iff₀ hden_pos]
    have hpoly : 10 * t ≤ (15 / 2 : ℝ) *
        (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24) := by
      have hsos : 0 ≤ (t ^ 2 + 4 * t - 12) ^ 2 + 56 * (t - 2) ^ 2 + 16 := by positivity
      linarith [show (15 / 2 : ℝ) *
          (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24) - 10 * t =
          (5 / 256 : ℝ) * ((t ^ 2 + 4 * t - 12) ^ 2 + 56 * (t - 2) ^ 2 + 16) by ring]
    have h1 : (15 / 2 : ℝ) * (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24) ≤
        3 * (Real.sqrt (2 * Real.pi) * Real.exp (t / 2)) := by
      nlinarith [hsqrt, hexp, hexp_pos]
    linarith
  simpa [mul_assoc, t] using hrhs

/-! ### Exact `stdTail` Representation of a Gaussian Call and Exact 2nd Derivative Bound -/

noncomputable def gCall (F s K : ℝ) : ℝ :=
  callPrice (gaussianReal (Real.log F - s ^ 2 / 2) (Real.toNNReal (s ^ 2))) 1 K

noncomputable def bsD1 (F s K : ℝ) : ℝ :=
  (Real.log (F / K) + s ^ 2 / 2) / s

noncomputable def bsD2 (F s K : ℝ) : ℝ :=
  (Real.log (F / K) - s ^ 2 / 2) / s

lemma integral_Ioi_stdPhi_affine {c s a : ℝ} (hs : 0 < s) :
    ∫ x in Ioi a, stdPhi ((x - c) / s) / s = stdTail ((a - c) / s) := by
  unfold stdTail
  have h1 : ∫ u in Ioi ((a - c) / s), stdPhi u =
      s⁻¹ * ∫ y in Ioi (a - c), stdPhi (y / s) := by
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi (fun y => stdPhi (y / s))
      ((a - c) / s) hs
    have hsimp : (fun u => stdPhi (s * u / s)) = stdPhi := by
      ext u; congr 1; field_simp [hs.ne']
    rw [hsimp, mul_div_cancel₀ _ hs.ne'] at hmul
    rw [hmul, smul_eq_mul]
  have h2 : ∫ y in Ioi (a - c), stdPhi (y / s) = ∫ x in Ioi a, stdPhi ((x - c) / s) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_sub_right_eq_self
        (fun y => (Ioi (a - c)).indicator (fun z => stdPhi (z / s)) y) c]
    congr 1; ext x
    by_cases hx : a < x
    · have hx' : a - c < x - c := by linarith
      rw [Set.indicator_of_mem (show x ∈ Ioi a from hx),
        Set.indicator_of_mem (show x - c ∈ Ioi (a - c) from hx')]
    · have hx' : ¬ a - c < x - c := by linarith
      rw [Set.indicator_of_notMem (show x ∉ Ioi a from hx),
        Set.indicator_of_notMem (show x - c ∉ Ioi (a - c) from hx')]
  rw [h1, h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  ring

lemma gCall_eq_stdTail {F s K : ℝ} (hF : 0 < F) (hs : 0 < s) (hK : 0 < K) :
    gCall F s K = F * stdTail (-bsD1 F s K) - K * stdTail (-bsD2 F s K) := by
  unfold gCall callPrice
  have hv_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hv_ne : (s ^ 2).toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ hv_pos.le, NNReal.coe_zero] at this
    exact hv_pos.ne' this
  rw [integral_gaussianReal_eq_integral_smul hv_ne]
  have hpdf1 (x : ℝ) :
      gaussianPDFReal (Real.log F - s ^ 2 / 2) (s ^ 2).toNNReal x =
      stdPhi ((x - (Real.log F - s ^ 2 / 2)) / s) / s := by
    unfold gaussianPDFReal stdPhi
    rw [Real.coe_toNNReal _ hv_pos.le]
    have hsq : Real.sqrt (2 * Real.pi * s ^ 2) = Real.sqrt (2 * Real.pi) * s := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
    rw [hsq, mul_inv]
    have hexp : -(x - (Real.log F - s ^ 2 / 2)) ^ 2 / (2 * s ^ 2) =
        -((x - (Real.log F - s ^ 2 / 2)) / s) ^ 2 / 2 := by
      field_simp [hs.ne']
    rw [hexp]; ring
  have hpdf2 (x : ℝ) :
      gaussianPDFReal (Real.log F - s ^ 2 / 2) (s ^ 2).toNNReal x * Real.exp x =
      F * (stdPhi ((x - (Real.log F + s ^ 2 / 2)) / s) / s) := by
    rw [hpdf1 x]
    unfold stdPhi
    have hexp :
        Real.exp (-((x - (Real.log F - s ^ 2 / 2)) / s) ^ 2 / 2) * Real.exp x =
        Real.exp (Real.log F) * Real.exp (-((x - (Real.log F + s ^ 2 / 2)) / s) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hs.ne']
      ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - (Real.log F - s ^ 2 / 2)) / s) ^ 2 / 2) / s *
            Real.exp x
        = (Real.sqrt (2 * Real.pi))⁻¹ / s *
            (Real.exp (-((x - (Real.log F - s ^ 2 / 2)) / s) ^ 2 / 2) * Real.exp x) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ / s *
            (Real.exp (Real.log F) * Real.exp (-((x - (Real.log F + s ^ 2 / 2)) / s) ^ 2 / 2)) := by
            rw [hexp]
      _ = Real.exp (Real.log F) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - (Real.log F + s ^ 2 / 2)) / s) ^ 2 / 2) / s) := by
            ring
      _ = F *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - (Real.log F + s ^ 2 / 2)) / s) ^ 2 / 2) / s) := by
            rw [Real.exp_log hF]
  -- Restrict integral to `Ioi (log K)` where `exp x > K`
  have hpt : (fun x => gaussianPDFReal (Real.log F - s ^ 2 / 2) (s ^ 2).toNNReal x •
      max (1 * Real.exp x - K) 0) =
      (Ioi (Real.log K)).indicator (fun x =>
        F * (stdPhi ((x - (Real.log F + s ^ 2 / 2)) / s) / s) -
        K * (stdPhi ((x - (Real.log F - s ^ 2 / 2)) / s) / s)) := by
    ext x
    by_cases hx : Real.log K < x
    · have hex : K < Real.exp x := (Real.log_lt_iff_lt_exp hK).mp hx
      rw [Set.indicator_of_mem (show x ∈ Ioi (Real.log K) from hx), smul_eq_mul, one_mul,
        max_eq_left (sub_nonneg.mpr hex.le), mul_sub, hpdf2 x, hpdf1 x, mul_comm K]
    · push Not at hx
      have hex : Real.exp x ≤ K := (Real.le_log_iff_exp_le hK).mp hx
      rw [Set.indicator_of_notMem (show x ∉ Ioi (Real.log K) from not_lt.mpr hx), smul_eq_mul,
        one_mul, max_eq_right (sub_nonpos.mpr hex), mul_zero]
  rw [hpt, integral_indicator measurableSet_Ioi]
  have hint_aff (c : ℝ) : IntegrableOn (fun x => stdPhi ((x - c) / s) / s) (Ioi (Real.log K)) volume := by
    have h1 : Integrable (fun x => stdPhi ((x - c) / s)) volume :=
      (integrable_stdPhi.comp_div hs.ne').comp_sub_right c
    exact (h1.div_const s).integrableOn
  rw [integral_sub ((hint_aff _).const_mul F) ((hint_aff _).const_mul K),
    integral_const_mul, integral_const_mul,
    integral_Ioi_stdPhi_affine hs, integral_Ioi_stdPhi_affine hs]
  have hd1 : (Real.log K - (Real.log F + s ^ 2 / 2)) / s = -bsD1 F s K := by
    unfold bsD1; rw [Real.log_div hF.ne' hK.ne']; ring
  have hd2 : (Real.log K - (Real.log F - s ^ 2 / 2)) / s = -bsD2 F s K := by
    unfold bsD2; rw [Real.log_div hF.ne' hK.ne']; ring
  rw [hd1, hd2]

/-- Core Black-Scholes identity: `F * φ(d₁) = K * φ(d₂)`. -/
lemma bs_pdf_identity {F s K : ℝ} (hF : 0 < F) (hs : 0 < s) (hK : 0 < K) :
    F * stdPhi (bsD1 F s K) = K * stdPhi (bsD2 F s K) := by
  unfold stdPhi bsD1 bsD2
  have hlog : Real.log (F / K) = Real.log F - Real.log K := Real.log_div hF.ne' hK.ne'
  have h1 : F * Real.exp (-((Real.log (F / K) + s ^ 2 / 2) / s) ^ 2 / 2) =
      K * Real.exp (-((Real.log (F / K) - s ^ 2 / 2) / s) ^ 2 / 2) := by
    calc F * Real.exp (-((Real.log (F / K) + s ^ 2 / 2) / s) ^ 2 / 2)
        = Real.exp (Real.log F) * Real.exp (-((Real.log F - Real.log K + s ^ 2 / 2) / s) ^ 2 / 2) := by
          rw [Real.exp_log hF, hlog]
      _ = Real.exp (Real.log F + -((Real.log F - Real.log K + s ^ 2 / 2) / s) ^ 2 / 2) :=
          (Real.exp_add _ _).symm
      _ = Real.exp (Real.log K + -((Real.log F - Real.log K - s ^ 2 / 2) / s) ^ 2 / 2) := by
          congr 1; field_simp [hs.ne']; ring
      _ = Real.exp (Real.log K) * Real.exp (-((Real.log F - Real.log K - s ^ 2 / 2) / s) ^ 2 / 2) :=
          Real.exp_add _ _
      _ = K * Real.exp (-((Real.log (F / K) - s ^ 2 / 2) / s) ^ 2 / 2) := by
          rw [Real.exp_log hK, hlog]
  calc F * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((Real.log (F / K) + s ^ 2 / 2) / s) ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (F * Real.exp (-((Real.log (F / K) + s ^ 2 / 2) / s) ^ 2 / 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (K * Real.exp (-((Real.log (F / K) - s ^ 2 / 2) / s) ^ 2 / 2)) := by rw [h1]
    _ = K * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((Real.log (F / K) - s ^ 2 / 2) / s) ^ 2 / 2)) := by ring

/-- Exact uniform-in-`K` curvature bound for a single weighted Gaussian call component `w(x) * gCall (F x) (s x) K`. -/
noncomputable def compCurvature (w w' w'' F F' F'' s s' s'' : ℝ) : ℝ :=
  |w''| * F + 2 * |w'| * (|F'| + (2 / 5 : ℝ) * F * |s'|) +
    w * (|F''| + (2 / 5 : ℝ) * F * |s''| + (2 / 5 : ℝ) / (F * s) * (F') ^ 2 +
         2 * (2 / 5 + 1 / (4 * s)) * |F'| * |s'| + F * (1 / 4 + 3 / (10 * s)) * (s') ^ 2)

lemma gCall_le_F {F s K : ℝ} (hF : 0 < F) (hs : 0 < s) (hK : 0 < K) :
    0 ≤ gCall F s K ∧ gCall F s K ≤ F := by
  rw [gCall_eq_stdTail hF hs hK]
  have h1 : 0 ≤ gCall F s K := callPrice_nonneg 1 K
  rw [gCall_eq_stdTail hF hs hK] at h1
  refine ⟨h1, ?_⟩
  have h2 := stdTail_le_one (-bsD1 F s K)
  have h3 := stdTail_nonneg (-bsD2 F s K)
  nlinarith

lemma hasDerivAt_bsD1 {F F' s s' : ℝ → ℝ} {x K : ℝ}
    (hF : HasDerivAt F (F' x) x) (hs : HasDerivAt s (s' x) x)
    (hFp : 0 < F x) (hsp : 0 < s x) (hK : 0 < K) :
    HasDerivAt (fun y => bsD1 (F y) (s y) K)
      (F' x / (F x * s x) + s' x * (1 - bsD1 (F x) (s x) K / s x)) x := by
  have heq : (fun y => bsD1 (F y) (s y) K) =ᶠ[nhds x]
      fun y => (Real.log (F y) - Real.log K) / s y + s y / 2 := by
    filter_upwards [(hF.continuousAt.eventually (lt_mem_nhds hFp)),
                    (hs.continuousAt.eventually (lt_mem_nhds hsp))] with y hFy hsy
    unfold bsD1
    rw [Real.log_div hFy.ne' hK.ne']
    field_simp [hsy.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hlog : HasDerivAt (fun y => Real.log (F y) - Real.log K) (F' x / F x) x :=
    (hF.log hFp.ne').sub_const _
  have hdiv := hlog.div hs hsp.ne'
  have hs2 := hs.div_const 2
  refine (hdiv.add hs2).congr_deriv ?_
  unfold bsD1
  rw [Real.log_div hFp.ne' hK.ne']
  field_simp [hFp.ne', hsp.ne']
  ring

theorem gCall_comp_deriv2 {w w' w'' F F' F'' s s' s'' : ℝ → ℝ} {S : Set ℝ}
    {K : ℝ} (hK : 0 < K)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ HasDerivAt w (w' x) x ∧ HasDerivAt w' (w'' x) x)
    (hF : ∀ x ∈ S, 0 < F x ∧ HasDerivAt F (F' x) x ∧ HasDerivAt F' (F'' x) x)
    (hs : ∀ x ∈ S, 0 < s x ∧ HasDerivAt s (s' x) x ∧ HasDerivAt s' (s'' x) x) :
    ∃ d1 d2 : ℝ → ℝ, ∀ x ∈ S,
      HasDerivAt (fun y => w y * gCall (F y) (s y) K) (d1 x) x ∧
      HasDerivAt d1 (d2 x) x ∧
      |d2 x| ≤ compCurvature (w x) (w' x) (w'' x) (F x) (F' x) (F'' x) (s x) (s' x) (s'' x) := by
  let g : ℝ → ℝ := fun y => gCall (F y) (s y) K
  let g1 : ℝ → ℝ := fun y =>
    F' y * stdTail (-bsD1 (F y) (s y) K) + F y * stdPhi (bsD1 (F y) (s y) K) * s' y
  let g2 : ℝ → ℝ := fun y =>
    let d := bsD1 (F y) (s y) K
    let p := stdPhi d
    F'' y * stdTail (-d) + F y * p * s'' y +
      p / (F y * s y) * (F' y) ^ 2 +
      2 * (p - d * p / s y) * F' y * s' y +
      F y * (-d * p + d ^ 2 * p / s y) * (s' y) ^ 2
  refine ⟨fun y => w' y * g y + w y * g1 y,
          fun y => w'' y * g y + 2 * w' y * g1 y + w y * g2 y, ?_⟩
  intro x hx
  obtain ⟨hw0, hw1, hw2⟩ := hw x hx
  obtain ⟨hFp, hF1, hF2⟩ := hF x hx
  obtain ⟨hsp, hs1, hs2⟩ := hs x hx
  -- First derivative of `g` at `x`
  have hg_deriv : HasDerivAt g (g1 x) x := by
    have hev : g =ᶠ[nhds x] fun y =>
        F y * stdTail (-bsD1 (F y) (s y) K) - K * stdTail (-bsD2 (F y) (s y) K) := by
      filter_upwards [hF1.continuousAt.eventually (lt_mem_nhds hFp),
                      hs1.continuousAt.eventually (lt_mem_nhds hsp)] with y hFy hsy
      exact gCall_eq_stdTail hFy hsy hK
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd1 := hasDerivAt_bsD1 hF1 hs1 hFp hsp hK
    have hd2 : HasDerivAt (fun y => bsD2 (F y) (s y) K)
        (F' x / (F x * s x) + s' x * (1 - bsD1 (F x) (s x) K / s x) - s' x) x := by
      have h2eq : (fun y => bsD2 (F y) (s y) K) =ᶠ[nhds x] fun y => bsD1 (F y) (s y) K - s y := by
        filter_upwards [hs1.continuousAt.eventually (lt_mem_nhds hsp)] with y hsy
        unfold bsD1 bsD2; field_simp [hsy.ne']; ring
      exact (hd1.sub hs1).congr_of_eventuallyEq h2eq
    have ht1 : HasDerivAt (fun y => stdTail (-bsD1 (F y) (s y) K))
        ((-stdPhi (-bsD1 (F x) (s x) K)) * -(F' x / (F x * s x) + s' x * (1 - bsD1 (F x) (s x) K / s x))) x :=
      (hasDerivAt_stdTail _).comp x hd1.neg
    have ht2 : HasDerivAt (fun y => stdTail (-bsD2 (F y) (s y) K))
        ((-stdPhi (-bsD2 (F x) (s x) K)) * -(F' x / (F x * s x) + s' x * (1 - bsD1 (F x) (s x) K / s x) - s' x)) x :=
      (hasDerivAt_stdTail _).comp x hd2.neg
    refine ((hF1.mul ht1).sub (ht2.const_mul K)).congr_deriv ?_
    simp only [stdPhi_even, g1]
    have hid := bs_pdf_identity hFp hsp hK
    linear_combination (F' x / (F x * s x) + s' x * (1 - bsD1 (F x) (s x) K / s x) - s' x) * hid
  -- Second derivative of `g` at `x`
  have hg1_deriv : HasDerivAt g1 (g2 x) x := by
    have hd1 := hasDerivAt_bsD1 hF1 hs1 hFp hsp hK
    have ht1 : HasDerivAt (fun y => stdTail (-bsD1 (F y) (s y) K))
        ((-stdPhi (-bsD1 (F x) (s x) K)) * -(F' x / (F x * s x) + s' x * (1 - bsD1 (F x) (s x) K / s x))) x :=
      (hasDerivAt_stdTail _).comp x hd1.neg
    have hp1 : HasDerivAt (fun y => stdPhi (bsD1 (F y) (s y) K))
        ((-bsD1 (F x) (s x) K * stdPhi (bsD1 (F x) (s x) K)) *
          (F' x / (F x * s x) + s' x * (1 - bsD1 (F x) (s x) K / s x))) x :=
      (hasDerivAt_stdPhi _).comp x hd1
    have hterm1 := hF2.mul ht1
    have hterm2 := (hF1.mul hp1).mul hs2
    refine (hterm1.add hterm2).congr_deriv ?_
    simp only [stdPhi_even, g2, Pi.mul_apply]
    field_simp [hFp.ne', hsp.ne']
    ring
  refine ⟨hw1.mul hg_deriv, ((hw2.mul hg_deriv).add (hw1.mul hg1_deriv)).congr_deriv (by ring), ?_⟩
  -- Pointwise absolute bound on `w'' g + 2 w' g1 + w g2`
  set d := bsD1 (F x) (s x) K
  set p := stdPhi d
  have hp0 : 0 ≤ p := (stdPhi_pos d).le
  have hp_le : p ≤ 2 / 5 := stdPhi_le d
  have hdp_le : |d| * p ≤ 1 / 4 := abs_mul_stdPhi_le d
  have hd2p_le : d ^ 2 * p ≤ 3 / 10 := sq_mul_stdPhi_le d
  have htail0 : 0 ≤ stdTail (-d) := stdTail_nonneg _
  have htail1 : stdTail (-d) ≤ 1 := stdTail_le_one _
  have hg_bd : |g x| ≤ F x := by
    have ⟨h0, h1⟩ := gCall_le_F hFp hsp hK
    rwa [abs_of_nonneg h0]
  have hg1_bd : |g1 x| ≤ |F' x| + (2 / 5 : ℝ) * F x * |s' x| := by
    dsimp [g1]
    calc |F' x * stdTail (-d) + F x * p * s' x|
        ≤ |F' x * stdTail (-d)| + |F x * p * s' x| := abs_add_le _ _
      _ = |F' x| * stdTail (-d) + F x * p * |s' x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg htail0, abs_of_pos hFp, abs_of_nonneg hp0]
      _ ≤ |F' x| * 1 + F x * (2 / 5 : ℝ) * |s' x| := by gcongr
      _ = |F' x| + (2 / 5 : ℝ) * F x * |s' x| := by ring
  have hg2_bd : |g2 x| ≤
      |F'' x| + (2 / 5 : ℝ) * F x * |s'' x| + (2 / 5 : ℝ) / (F x * s x) * (F' x) ^ 2 +
      2 * (2 / 5 + 1 / (4 * s x)) * |F' x| * |s' x| +
      F x * (1 / 4 + 3 / (10 * s x)) * (s' x) ^ 2 := by
    dsimp [g2]
    have hA : |F'' x * stdTail (-d)| ≤ |F'' x| := by
      rw [abs_mul, abs_of_nonneg htail0]; exact mul_le_of_le_one_right (abs_nonneg _) htail1
    have hB : |F x * p * s'' x| ≤ (2 / 5 : ℝ) * F x * |s'' x| := by
      rw [abs_mul, abs_mul, abs_of_pos hFp, abs_of_nonneg hp0]
      calc F x * p * |s'' x| ≤ F x * (2 / 5 : ℝ) * |s'' x| := by gcongr
        _ = (2 / 5 : ℝ) * F x * |s'' x| := by ring
    have hC : |p / (F x * s x) * (F' x) ^ 2| ≤ (2 / 5 : ℝ) / (F x * s x) * (F' x) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    have hD : |2 * (p - d * p / s x) * F' x * s' x| ≤
        2 * (2 / 5 + 1 / (4 * s x)) * |F' x| * |s' x| := by
      have hmid : |p - d * p / s x| ≤ 2 / 5 + 1 / (4 * s x) := by
        calc |p - d * p / s x| ≤ |p| + |d * p / s x| := abs_sub _ _
          _ = p + |d| * p / s x := by
              rw [abs_of_nonneg hp0, abs_div, abs_mul, abs_of_nonneg hp0, abs_of_pos hsp]
          _ ≤ 2 / 5 + (1 / 4) / s x := by gcongr
          _ = 2 / 5 + 1 / (4 * s x) := by ring
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
    have hE : |F x * (-d * p + d ^ 2 * p / s x) * (s' x) ^ 2| ≤
        F x * (1 / 4 + 3 / (10 * s x)) * (s' x) ^ 2 := by
      have hmid : |-d * p + d ^ 2 * p / s x| ≤ 1 / 4 + 3 / (10 * s x) := by
        calc |-d * p + d ^ 2 * p / s x| ≤ |-d * p| + |d ^ 2 * p / s x| := abs_add_le _ _
          _ = |d| * p + d ^ 2 * p / s x := by
              rw [abs_mul, abs_neg, abs_of_nonneg hp0, abs_div, abs_mul,
                abs_of_nonneg (sq_nonneg d), abs_of_nonneg hp0, abs_of_pos hsp]
          _ ≤ 1 / 4 + (3 / 10) / s x := by gcongr
          _ = 1 / 4 + 3 / (10 * s x) := by ring
      rw [abs_mul, abs_mul, abs_of_pos hFp, abs_of_nonneg (sq_nonneg (s' x))]
      gcongr
    calc |F'' x * stdTail (-d) + F x * p * s'' x + p / (F x * s x) * (F' x) ^ 2 +
            2 * (p - d * p / s x) * F' x * s' x + F x * (-d * p + d ^ 2 * p / s x) * (s' x) ^ 2|
        ≤ |F'' x * stdTail (-d) + F x * p * s'' x + p / (F x * s x) * (F' x) ^ 2 +
            2 * (p - d * p / s x) * F' x * s' x| +
          |F x * (-d * p + d ^ 2 * p / s x) * (s' x) ^ 2| := abs_add_le _ _
      _ ≤ |F'' x * stdTail (-d) + F x * p * s'' x + p / (F x * s x) * (F' x) ^ 2| +
          |2 * (p - d * p / s x) * F' x * s' x| +
          |F x * (-d * p + d ^ 2 * p / s x) * (s' x) ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ |F'' x * stdTail (-d) + F x * p * s'' x| + |p / (F x * s x) * (F' x) ^ 2| +
          |2 * (p - d * p / s x) * F' x * s' x| +
          |F x * (-d * p + d ^ 2 * p / s x) * (s' x) ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ |F'' x * stdTail (-d)| + |F x * p * s'' x| + |p / (F x * s x) * (F' x) ^ 2| +
          |2 * (p - d * p / s x) * F' x * s' x| +
          |F x * (-d * p + d ^ 2 * p / s x) * (s' x) ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  unfold compCurvature
  calc |w'' x * g x + 2 * w' x * g1 x + w x * g2 x|
      ≤ |w'' x * g x + 2 * w' x * g1 x| + |w x * g2 x| := abs_add_le _ _
    _ ≤ |w'' x * g x| + |2 * w' x * g1 x| + |w x * g2 x| := by gcongr; exact abs_add_le _ _
    _ = |w'' x| * |g x| + 2 * |w' x| * |g1 x| + w x * |g2 x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_mul, abs_of_nonneg hw0]
    _ ≤ |w'' x| * F x + 2 * |w' x| * (|F' x| + (2 / 5 : ℝ) * F x * |s' x|) +
        w x * (|F'' x| + (2 / 5 : ℝ) * F x * |s'' x| + (2 / 5 : ℝ) / (F x * s x) * (F' x) ^ 2 +
               2 * (2 / 5 + 1 / (4 * s x)) * |F' x| * |s' x| +
               F x * (1 / 4 + 3 / (10 * s x)) * (s' x) ^ 2) := by
        gcongr

end FourMomentOptionPricing.CallCurvature
