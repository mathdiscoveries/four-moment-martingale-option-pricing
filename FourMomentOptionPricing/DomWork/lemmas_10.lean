/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.CallAxioms
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace FourMomentOptionPricing.Energy

noncomputable def shareMeasure (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (Real.exp x))

noncomputable def cdfReal (Q : Measure ℝ) (y : ℝ) : ℝ :=
  (Q (Iic y)).toReal

lemma shareMeasure_isProbabilityMeasure {μ : Measure ℝ} (h : IsMartingaleLaw μ) :
    IsProbabilityMeasure (shareMeasure μ) := by
  refine ⟨?_⟩
  unfold shareMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable_exp
      (Filter.Eventually.of_forall fun x => (Real.exp_pos x).le),
    h.integral_exp, ENNReal.ofReal_one]

/-- Elementary Cauchy-Schwarz in `L²(volume)` without `Lp` coercion boilerplate. -/
lemma abs_integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hfg : Integrable (fun x => f x * g x) volume)
    (hf2 : Integrable (fun x => (f x) ^ 2) volume)
    (hg2 : Integrable (fun x => (g x) ^ 2) volume) :
    |∫ x, f x * g x| ≤ Real.sqrt (∫ x, (f x) ^ 2) * Real.sqrt (∫ x, (g x) ^ 2) := by
  set A := ∫ x, (f x) ^ 2
  set B := ∫ x, (g x) ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hkey : ∀ t : ℝ, 0 < t → |∫ x, f x * g x| ≤ (t * A + t⁻¹ * B) / 2 := by
    intro t ht
    have h1 : |∫ x, f x * g x| ≤ ∫ x, |f x * g x| := abs_integral_le_integral_abs
    have h2 : ∫ x, |f x * g x| ≤ ∫ x, (t * (f x) ^ 2 + t⁻¹ * (g x) ^ 2) / 2 := by
      refine integral_mono hfg.abs (((hf2.const_mul t).add (hg2.const_mul t⁻¹)).div_const 2) ?_
      intro x
      have hsq : 0 ≤ (Real.sqrt t * |f x| - (Real.sqrt t)⁻¹ * |g x|) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
      have hst : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      have hst' : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hst]
      have hexp : (Real.sqrt t * |f x| - (Real.sqrt t)⁻¹ * |g x|) ^ 2 =
          t * (f x) ^ 2 + t⁻¹ * (g x) ^ 2 - 2 * |f x * g x| := by
        rw [sub_sq, mul_pow, mul_pow, hst, hst', sq_abs, sq_abs, abs_mul]
        have hmid : 2 * (Real.sqrt t * |f x|) * ((Real.sqrt t)⁻¹ * |g x|) = 2 * (|f x| * |g x|) := by
          calc 2 * (Real.sqrt t * |f x|) * ((Real.sqrt t)⁻¹ * |g x|)
              = 2 * ((Real.sqrt t * (Real.sqrt t)⁻¹) * (|f x| * |g x|)) := by ring
            _ = 2 * (|f x| * |g x|) := by rw [hmul, one_mul]
        linarith
      linarith
    have h3 : ∫ x, (t * (f x) ^ 2 + t⁻¹ * (g x) ^ 2) / 2 = (t * A + t⁻¹ * B) / 2 := by
      rw [integral_div, integral_add (hf2.const_mul t) (hg2.const_mul t⁻¹),
        integral_const_mul, integral_const_mul]
    linarith
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    set c := |∫ x, f x * g x|
    have hle := hkey ((B + 1) / c) (div_pos (by linarith) hlt)
    rw [hA0, mul_zero, zero_add, inv_div] at hle
    have hlt1 : c * B / (B + 1) < c := by
      rw [div_lt_iff₀ (by linarith : 0 < B + 1)]
      nlinarith
    have heq : c / (B + 1) * B = c * B / (B + 1) := by ring
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      set c := |∫ x, f x * g x|
      have hle := hkey (c / (A + 1)) (div_pos hlt (by linarith))
      rw [hB0, mul_zero, add_zero] at hle
      have hlt1 : c * A / (A + 1) < c := by
        rw [div_lt_iff₀ (by linarith : 0 < A + 1)]
        nlinarith
      have heq : c / (A + 1) * A = c * A / (A + 1) := by ring
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hle := hkey (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBp hAp))
      have heq : (Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B) / 2 =
          Real.sqrt A * Real.sqrt B := by
        rw [Real.sqrt_div hB, inv_div]
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
        field_simp [hsA, hsB]
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
        ring
      linarith

/-- Integral of `exp (-c * y)` over `(a, ∞)` equals `exp (-c * a) / c` for `c > 0`. -/
lemma integral_Ioi_exp_neg_mul {c a : ℝ} (hc : 0 < c) :
    ∫ y in Ioi a, Real.exp (-c * y) = Real.exp (-c * a) / c := by
  have hderiv : ∀ x ∈ Ici a,
      HasDerivAt (fun t : ℝ => -Real.exp (-c * t) / c) (Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    exact ((h1.exp.neg).div_const c).congr_deriv (by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hc.ne'])
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-c * y)) (Ioi a) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -c < 0) a
  have htend : Filter.Tendsto (fun t : ℝ => -Real.exp (-c * t) / c) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => -c * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -c < 0) Filter.tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).neg).div_const c
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  ring

lemma integral_Ioi_K_exp_neg_sq {K : ℝ} (hK : 0 < K) :
    ∫ y in Ioi (Real.log K), (K * Real.exp (-y)) ^ 2 = 1 / 2 := by
  have heq : (fun y : ℝ => (K * Real.exp (-y)) ^ 2) =
      fun y => K ^ 2 * Real.exp (-(2 : ℝ) * y) := by
    ext y
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [heq, integral_const_mul, integral_Ioi_exp_neg_mul (c := 2) (a := Real.log K) (by norm_num)]
  have h1 : Real.exp (-(2 : ℝ) * Real.log K) = (K ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, show (2 : ℝ) * Real.log K = (2 : ℕ) * Real.log K by norm_num,
      Real.exp_nat_mul, Real.exp_log hK]
  rw [h1]
  field_simp [hK.ne']

/-- Exact Fubini representation of a unit-spot call price in terms of the share-measure survival function. -/
lemma callPrice_eq_integral_share_tail {μ : Measure ℝ} (hμ : IsMartingaleLaw μ)
    {K : ℝ} (hK : 0 < K) :
    callPrice μ 1 K =
      ∫ y in Ioi (Real.log K), K * Real.exp (-y) * (1 - cdfReal (shareMeasure μ) y) := by
  have hQ : IsProbabilityMeasure (shareMeasure μ) := shareMeasure_isProbabilityMeasure hμ
  -- First express `callPrice μ 1 K` as an integral over `shareMeasure μ`
  have hcall_Q : callPrice μ 1 K =
      ∫ x, max (1 - K * Real.exp (-x)) 0 ∂(shareMeasure μ) := by
    unfold callPrice shareMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (Real.exp_pos x).le, smul_eq_mul, one_mul,
      mul_max_of_nonneg _ _ (Real.exp_pos x).le, mul_zero, mul_sub, mul_one]
    congr 2
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hcall_Q]
  -- Pointwise identity: `max (1 - K * exp (-x)) 0 = ∫ y in Ioi (log K), (if y < x then K * exp (-y) else 0)`
  have hpt : ∀ x : ℝ, max (1 - K * Real.exp (-x)) 0 =
      ∫ y in Ioi (Real.log K), (Iio x).indicator (fun y => K * Real.exp (-y)) y := by
    intro x
    by_cases hx : Real.log K < x
    · have h1 : K * Real.exp (-x) < 1 := by
        rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos x), one_mul]
        exact (Real.log_lt_iff_lt_exp hK).mp hx
      rw [max_eq_left (sub_nonneg.mpr h1.le)]
      rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
      have hint : IntervalIntegrable (fun y => K * Real.exp (-y)) volume (Real.log K) x :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
      have hderiv : ∀ y ∈ Set.uIcc (Real.log K) x,
          HasDerivAt (fun y => -K * Real.exp (-y)) (K * Real.exp (-y)) y := by
        intro y _
        have h := ((hasDerivAt_id y).neg.exp).const_mul (-K)
        exact h.congr_deriv (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      rw [Real.exp_neg (Real.log K), Real.exp_log hK]
      field_simp [hK.ne'] <;> ring
    · push Not at hx
      have h1 : 1 ≤ K * Real.exp (-x) := by
        rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos x), one_mul]
        exact (Real.le_log_iff_exp_le hK).mp hx
      rw [max_eq_right (sub_nonpos.mpr h1)]
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [Set.indicator_of_notMem]
      exact not_lt.mpr (hx.trans (le_of_lt hy))
  simp_rw [hpt]
  -- Swap integrals via Tonelli/Fubini (nonnegative integrand!)
  let F : ℝ → ℝ → ℝ := fun x y => (Iio x).indicator (fun y => K * Real.exp (-y)) y
  have hF_nonneg : ∀ p : ℝ × ℝ, 0 ≤ F p.1 p.2 := fun p => by
    unfold F
    by_cases hp : p.2 < p.1
    · rw [Set.indicator_of_mem (show p.2 ∈ Iio p.1 from hp)]; positivity
    · rw [Set.indicator_of_notMem (show p.2 ∉ Iio p.1 from hp)]
  have hF_meas : Measurable (Function.uncurry F) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have : Function.uncurry F = Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun p => K * Real.exp (-p.2)) := by
      ext ⟨x, y⟩; simp [F, Set.indicator]
    rw [this]
    exact (measurable_const.mul (measurable_snd.neg.exp)).indicator hs
  let ν := volume.restrict (Ioi (Real.log K))
  have hν_sigma : SigmaFinite ν := inferInstance
  have hF_int : Integrable (Function.uncurry F) ((shareMeasure μ).prod ν) := by
    have hdom : Integrable (fun p : ℝ × ℝ => K * Real.exp (-p.2)) ((shareMeasure μ).prod ν) := by
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (shareMeasure μ) := integrable_const 1
      have h2 : Integrable (fun y : ℝ => K * Real.exp (-y)) ν := by
        have h_exp : IntegrableOn (fun y : ℝ => Real.exp (-1 * y)) (Ioi (Real.log K)) volume :=
          integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (Real.log K)
        have h_eq : (fun y : ℝ => Real.exp (-y)) = fun y => Real.exp (-1 * y) := by
          ext y; ring_nf
        exact (h_eq ▸ h_exp).const_mul K
      simpa using h1.mul_prod h2
    refine hdom.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    change ‖F p.1 p.2‖ ≤ K * Real.exp (-p.2)
    rw [Real.norm_of_nonneg (hF_nonneg p)]
    unfold F
    by_cases hp : p.2 < p.1
    · rw [Set.indicator_of_mem (show p.2 ∈ Iio p.1 from hp)]
    · rw [Set.indicator_of_notMem (show p.2 ∉ Iio p.1 from hp)]; positivity
  have hswap := MeasureTheory.integral_integral_swap hF_int
  change ∫ x, ∫ y, F x y ∂ν ∂(shareMeasure μ) = _
  rw [hswap]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  have hslice : (fun x : ℝ => F x y) = (Ioi y).indicator (fun _ => K * Real.exp (-y)) := by
    ext x
    by_cases h : y < x
    · simp [F, h]
    · simp [F, h]
  rw [hslice, integral_indicator measurableSet_Ioi, integral_const, smul_eq_mul, mul_comm]
  congr 1
  -- `(shareMeasure μ).real (Ioi y) = 1 - cdfReal (shareMeasure μ) y`
  unfold cdfReal Measure.real
  have hcompl : Ioi y = (Iic y)ᶜ := Set.compl_Iic.symm
  rw [hcompl, Measure.restrict_apply_univ, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Strike-uniform difference between two call curves is bounded by `1/√2` times the `L²`
distance of their share-measure CDFs. -/
theorem sup_call_diff_le_energy {μ ν : Measure ℝ}
    (hμ : IsMartingaleLaw μ) (hν : IsMartingaleLaw ν)
    (hL2 : Integrable (fun y => (cdfReal (shareMeasure μ) y - cdfReal (shareMeasure ν) y) ^ 2) volume)
    {K : ℝ} (hK : 0 < K) :
    |callPrice μ 1 K - callPrice ν 1 K| ≤
      (1 / Real.sqrt 2) *
        Real.sqrt (∫ y, (cdfReal (shareMeasure μ) y - cdfReal (shareMeasure ν) y) ^ 2) := by
  have hQμ : IsProbabilityMeasure (shareMeasure μ) := shareMeasure_isProbabilityMeasure hμ
  have hQν : IsProbabilityMeasure (shareMeasure ν) := shareMeasure_isProbabilityMeasure hν
  rw [callPrice_eq_integral_share_tail hμ hK, callPrice_eq_integral_share_tail hν hK]
  let f : ℝ → ℝ := (Ioi (Real.log K)).indicator (fun y => K * Real.exp (-y))
  let g : ℝ → ℝ := fun y => cdfReal (shareMeasure ν) y - cdfReal (shareMeasure μ) y
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have h_exp : IntegrableOn (fun y : ℝ => Real.exp (-1 * y)) (Ioi (Real.log K)) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (Real.log K)
    exact ((show (fun y : ℝ => Real.exp (-y)) = fun y => Real.exp (-1 * y) by ext y; ring_nf) ▸ h_exp).const_mul K
  have h_cdf_meas (Q : Measure ℝ) [IsProbabilityMeasure Q] : Measurable (cdfReal Q) := by
    have hmono : Monotone (cdfReal Q) := fun a b hab =>
      ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono (Set.Iic_subset_Iic.mpr hab))
    exact hmono.measurable
  have h_cdf_bdd (Q : Measure ℝ) [IsProbabilityMeasure Q] (y : ℝ) :
      0 ≤ cdfReal Q y ∧ cdfReal Q y ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hint_tail (Q : Measure ℝ) [IsProbabilityMeasure Q] :
      IntegrableOn (fun y => K * Real.exp (-y) * (1 - cdfReal Q y)) (Ioi (Real.log K)) volume := by
    refine (integrable_indicator_iff measurableSet_Ioi |>.mp hf_int).mono' ?_ ?_
    · exact ((measurable_const.mul (measurable_id.neg.exp)).mul (measurable_const.sub (h_cdf_meas Q))).aestronglyMeasurable
    · filter_upwards with y
      have ⟨h0, h1⟩ := h_cdf_bdd Q y
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
  rw [← integral_sub (hint_tail (shareMeasure μ)) (hint_tail (shareMeasure ν))]
  have hsub_eq :
      ∫ y in Ioi (Real.log K),
        (K * Real.exp (-y) * (1 - cdfReal (shareMeasure μ) y) -
         K * Real.exp (-y) * (1 - cdfReal (shareMeasure ν) y)) =
      ∫ y, f y * g y := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext y
    by_cases hy : y ∈ Ioi (Real.log K)
    · simp only [Set.indicator_of_mem hy, f, g]; ring
    · simp only [Set.indicator_of_notMem hy, f, zero_mul]
  rw [hsub_eq]
  have hfg : Integrable (fun y => f y * g y) volume := by
    refine hf_int.mono' ?_ ?_
    · exact (hf_int.aestronglyMeasurable.mul
        ((h_cdf_meas (shareMeasure ν)).sub (h_cdf_meas (shareMeasure μ))).aestronglyMeasurable)
    · filter_upwards with y
      have ⟨hμ0, hμ1⟩ := h_cdf_bdd (shareMeasure μ) y
      have ⟨hν0, hν1⟩ := h_cdf_bdd (shareMeasure ν) y
      have hf_nn : 0 ≤ f y := by
        unfold f; by_cases hy : y ∈ Ioi (Real.log K)
        · rw [Set.indicator_of_mem hy]; positivity
        · rw [Set.indicator_of_notMem hy]
      rw [norm_mul, Real.norm_of_nonneg hf_nn, Real.norm_eq_abs]
      exact mul_le_of_le_one_right hf_nn (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hf2 : Integrable (fun y => (f y) ^ 2) volume := by
    have heq : (fun y => (f y) ^ 2) =
        (Ioi (Real.log K)).indicator (fun y => (K * Real.exp (-y)) ^ 2) := by
      ext y; by_cases hy : y ∈ Ioi (Real.log K) <;> simp [f, hy]
    rw [heq, integrable_indicator_iff measurableSet_Ioi]
    have h_exp : IntegrableOn (fun y : ℝ => Real.exp (-2 * y)) (Ioi (Real.log K)) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (Real.log K)
    have h_eq : (fun y : ℝ => (K * Real.exp (-y)) ^ 2) = fun y => K ^ 2 * Real.exp (-2 * y) := by
      ext y; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    exact (h_eq ▸ h_exp.const_mul (K ^ 2))
  have hg2 : Integrable (fun y => (g y) ^ 2) volume := by
    have heq : (fun y => (g y) ^ 2) =
        fun y => (cdfReal (shareMeasure μ) y - cdfReal (shareMeasure ν) y) ^ 2 := by
      ext y; simp only [g]; ring
    exact heq ▸ hL2
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt hfg hf2 hg2
  have hf2_val : ∫ y, (f y) ^ 2 = 1 / 2 := by
    have heq : (fun y => (f y) ^ 2) =
        (Ioi (Real.log K)).indicator (fun y => (K * Real.exp (-y)) ^ 2) := by
      ext y; by_cases hy : y ∈ Ioi (Real.log K) <;> simp [f, hy]
    rw [heq, integral_indicator measurableSet_Ioi, integral_Ioi_K_exp_neg_sq hK]
  have hg2_eq : ∫ y, (g y) ^ 2 =
      ∫ y, (cdfReal (shareMeasure μ) y - cdfReal (shareMeasure ν) y) ^ 2 := by
    congr 1; ext y; simp only [g]; ring
  rw [hf2_val, hg2_eq, Real.sqrt_div zero_le_one, Real.sqrt_one] at hcs
  exact hcs

end FourMomentOptionPricing.Energy
