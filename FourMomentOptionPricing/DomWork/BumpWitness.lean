/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.lemmas_05
public import FourMomentOptionPricing.DomWork.lemmas_06
public import FourMomentOptionPricing.MarketLaws
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Smooth Gaussian-Bump Carr-Madan Lower Bound Witness

For `z : ℝ` and `t > 0`, define the smooth log-Gaussian payoff
  `bump z t k = exp (-(log k - z)^2 / (2 * t^2))` for `k > 0`, `0` for `k ≤ 0`.
Its second derivative `bumpDD z t k` vanishes super-exponentially at `0⁺` and `+∞`, changes
sign at exactly the two inflection points `k₁ = exp (z + t * d₁)` and `k₂ = exp (z + t * d₂)`
where `d₁, d₂ = (-t ∓ √(t² + 4)) / 2`, has exact `L¹(0, ∞)` norm
  `bumpTV z t = 2 * ((-d₁ / t) * exp (-z - t * d₁ - d₁² / 2) + (d₂ / t) * exp (-z - t * d₂ - d₂² / 2))`,
and replicates `∫ x, exp (-(x - z)^2 / (2 * t^2)) ∂μ` via `lemmas_06.replicate_second_derivative`
and `lemmas_05.gaussian_bump_expectation` (pure `exp` / `sqrt`, zero `erf`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace FourMomentOptionPricing.BumpWitness

noncomputable def bump (z t k : ℝ) : ℝ :=
  if 0 < k then Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2)) else 0

noncomputable def bumpD (z t k : ℝ) : ℝ :=
  if 0 < k then
    -((Real.log k - z) / (t ^ 2 * k)) * Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2))
  else 0

noncomputable def bumpDD (z t k : ℝ) : ℝ :=
  if 0 < k then
    (((Real.log k - z) ^ 2 + t ^ 2 * (Real.log k - z) - t ^ 2) / (t ^ 4 * k ^ 2)) *
      Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2))
  else 0

noncomputable def d1 (t : ℝ) : ℝ := (-t - Real.sqrt (t ^ 2 + 4)) / 2
noncomputable def d2 (t : ℝ) : ℝ := (-t + Real.sqrt (t ^ 2 + 4)) / 2

noncomputable def bumpTV (z t : ℝ) : ℝ :=
  2 * ((-(d1 t) / t) * Real.exp (-z - t * d1 t - (d1 t) ^ 2 / 2) +
       (d2 t / t) * Real.exp (-z - t * d2 t - (d2 t) ^ 2 / 2))

lemma d1_neg {t : ℝ} (ht : 0 < t) : d1 t < 0 := by
  unfold d1
  have : 0 < Real.sqrt (t ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  linarith

lemma d2_pos {t : ℝ} (ht : 0 < t) : 0 < d2 t := by
  unfold d2
  have h1 : t < Real.sqrt (t ^ 2 + 4) := by
    rw [Real.lt_sqrt ht.le]; linarith
  linarith

lemma d1_lt_d2 {t : ℝ} (ht : 0 < t) : d1 t < d2 t :=
  (d1_neg ht).trans (d2_pos ht)

lemma d1_d2_quad (t u : ℝ) :
    u ^ 2 + t * u - 1 = (u - d1 t) * (u - d2 t) := by
  unfold d1 d2
  have hsq : (Real.sqrt (t ^ 2 + 4)) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have h1 : (u - (-t - Real.sqrt (t ^ 2 + 4)) / 2) * (u - (-t + Real.sqrt (t ^ 2 + 4)) / 2) =
      u ^ 2 + t * u + t ^ 2 / 4 - (Real.sqrt (t ^ 2 + 4)) ^ 2 / 4 := by ring
  rw [h1, hsq]; ring

lemma bumpTV_pos {z t : ℝ} (ht : 0 < t) : 0 < bumpTV z t := by
  unfold bumpTV
  have h1 : 0 < -(d1 t) / t := div_pos (neg_pos.mpr (d1_neg ht)) ht
  have h2 : 0 < d2 t / t := div_pos (d2_pos ht) ht
  have e1 : 0 < Real.exp (-z - t * d1 t - (d1 t) ^ 2 / 2) := Real.exp_pos _
  have e2 : 0 < Real.exp (-z - t * d2 t - (d2 t) ^ 2 / 2) := Real.exp_pos _
  positivity

/-- Core super-exponential decay: for any polynomial in `|u|` and linear exponential `exp (a * u)`,
    `(|u|^m * exp(a * u - u^2 / 2)) → 0` as `|u| → ∞`. -/
private lemma tendsto_abs_pow_mul_exp_sub_sq {m : ℕ} {a : ℝ} :
    Tendsto (fun u : ℝ => |u| ^ m * Real.exp (a * u - u ^ 2 / 2)) (cocompact ℝ) (nhds 0) := by
  -- Use `u^2 / 4 ≥ |a| * |u| + C` for large `|u|`, so `exp(a*u - u^2/2) ≤ C' * exp(-u^2/4)`
  -- Even simpler: compare with `(|u|^m) / exp (u^2 / 4)` via `exp(x) ≥ x^(m+1)/(m+1)!` for `x ≥ 0`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Bound `|u|^m * exp (a*u - u^2/2)` by `C / |u|` for large `|u|`!
  have hquad : ∀ u : ℝ, a * u - u ^ 2 / 2 ≤ a ^ 2 - u ^ 2 / 4 := fun u => by
    nlinarith [sq_nonneg (u / 2 - a)]
  have hexp_pow : ∀ x : ℝ, 0 ≤ x → x ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp x := fun x hx => by
    have h := Real.sum_le_exp_of_nonneg hx (m + 2)
    have hmem : m + 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun j _ => by positivity) hmem).trans h
  set C := Real.exp (a ^ 2) * (4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)
  have hC : 0 < C := by positivity
  set R := max 1 (C / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  rw [Filter.eventually_iff]
  have hsub : {u : ℝ | R < |u|} ⊆ {u : ℝ | dist (|u| ^ m * Real.exp (a * u - u ^ 2 / 2)) 0 < ε} := by
    intro u hu
    simp only [mem_setOf_eq, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have hu_gt1 : 1 < |u| := lt_of_le_of_lt hR1 hu
    have hu_pos : 0 < |u| := zero_lt_one.trans hu_gt1
    have h1 : Real.exp (a * u - u ^ 2 / 2) ≤ Real.exp (a ^ 2) * (Real.exp (u ^ 2 / 4))⁻¹ := by
      calc Real.exp (a * u - u ^ 2 / 2) ≤ Real.exp (a ^ 2 - u ^ 2 / 4) :=
            Real.exp_le_exp.mpr (hquad u)
        _ = Real.exp (a ^ 2) * (Real.exp (u ^ 2 / 4))⁻¹ := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    have h2 : (u ^ 2 / 4) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp (u ^ 2 / 4) :=
      hexp_pow (u ^ 2 / 4) (by positivity)
    have h2pos : 0 < (u ^ 2 / 4) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have : 0 < u ^ 2 := by rw [← sq_abs]; positivity
      positivity
    have h3 : (Real.exp (u ^ 2 / 4))⁻¹ ≤ ((m + 1).factorial : ℝ) / (u ^ 2 / 4) ^ (m + 1) := by
      have hinv := inv_anti₀ h2pos h2
      rwa [inv_div] at hinv
    have h4 : |u| ^ m * Real.exp (a * u - u ^ 2 / 2) ≤ C / |u| := by
      calc |u| ^ m * Real.exp (a * u - u ^ 2 / 2)
          ≤ |u| ^ m * (Real.exp (a ^ 2) * (((m + 1).factorial : ℝ) / (u ^ 2 / 4) ^ (m + 1))) := by
            gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
        _ = C * (|u| ^ m / (u ^ 2) ^ (m + 1)) := by
            unfold C; rw [div_pow]; field_simp
        _ ≤ C / |u| := by
            have hu2 : (u ^ 2) ^ (m + 1) = |u| ^ (2 * m + 2) := by
              rw [← sq_abs, ← pow_mul]; congr 1
            rw [hu2, div_eq_mul_inv C]
            gcongr
            have hpow : |u| ^ (m + 1) ≤ |u| ^ (2 * m + 2) :=
              pow_le_pow_right₀ hu_gt1.le (by omega)
            rw [div_le_iff₀ (pow_pos hu_pos _)]
            calc |u| ^ m = |u|⁻¹ * |u| ^ (m + 1) := by
                  rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]
              _ ≤ |u|⁻¹ * |u| ^ (2 * m + 2) := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hu_pos.le)
    have h5 : C / |u| < ε := by
      rw [div_lt_iff₀ hu_pos]
      have hR2 : C / ε + 1 ≤ R := le_max_right _ _
      have huR : R < |u| := hu
      have hlt : C / ε < |u| := by linarith
      have hmul := (div_lt_iff₀ hε).mp hlt
      linarith
    exact lt_of_le_of_lt h4 h5
  have hmem : {u : ℝ | R < |u|} ∈ cocompact ℝ := by
    rw [cocompact_eq_atBot_atTop]
    refine Filter.mem_sup.mpr ⟨?_, ?_⟩
    · filter_upwards [Filter.eventually_lt_atBot (-R)] with u hu
      change R < |u|
      rw [abs_of_neg (by linarith)]; linarith
    · filter_upwards [Filter.eventually_gt_atTop R] with u hu
      change R < |u|
      rw [abs_of_pos (by linarith)]; linarith
  exact Filter.mem_of_superset hmem hsub

private lemma tendsto_log_factor_zero_right {z t : ℝ} (ht : 0 < t) (m : ℕ) (p : ℝ) :
    Tendsto (fun k : ℝ => |Real.log k - z| ^ m * k ^ p *
        Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hlog0 : Tendsto (fun k : ℝ => Real.log k - z) (nhdsWithin 0 (Ioi 0)) atBot := by
    simpa [sub_eq_add_neg] using Real.tendsto_log_nhdsGT_zero.atBot_add (tendsto_const_nhds (x := -z))
  have hlog : Tendsto (fun k : ℝ => (Real.log k - z) / t) (nhdsWithin 0 (Ioi 0)) atBot :=
    hlog0.atBot_div_const ht
  have hcocomp : Tendsto (fun k : ℝ => (Real.log k - z) / t) (nhdsWithin 0 (Ioi 0)) (cocompact ℝ) :=
    hlog.mono_right (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  have hcore := (tendsto_abs_pow_mul_exp_sub_sq (m := m) (a := p * t)).comp hcocomp
  have hconst := hcore.const_mul (t ^ m * Real.exp (p * z))
  simp only [mul_zero] at hconst
  refine hconst.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  simp only [Function.comp_apply]
  have hkp : k ^ p = Real.exp (p * Real.log k) := by
    rw [Real.rpow_def_of_pos hk, mul_comm]
  have habs : |Real.log k - z| = t * |(Real.log k - z) / t| := by
    rw [abs_div, abs_of_pos ht, mul_div_cancel₀ _ ht.ne']
  rw [hkp, habs, mul_pow]
  have hexp :
      Real.exp (p * z) * Real.exp (p * t * ((Real.log k - z) / t) - ((Real.log k - z) / t) ^ 2 / 2) =
      Real.exp (p * Real.log k) * Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [ht.ne']
    ring
  calc t ^ m * Real.exp (p * z) *
        (|(Real.log k - z) / t| ^ m *
          Real.exp (p * t * ((Real.log k - z) / t) - ((Real.log k - z) / t) ^ 2 / 2))
      = t ^ m * |(Real.log k - z) / t| ^ m *
        (Real.exp (p * z) *
          Real.exp (p * t * ((Real.log k - z) / t) - ((Real.log k - z) / t) ^ 2 / 2)) := by ring
    _ = t ^ m * |(Real.log k - z) / t| ^ m *
        (Real.exp (p * Real.log k) * Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2))) := by rw [hexp]
    _ = t ^ m * |(Real.log k - z) / t| ^ m * Real.exp (p * Real.log k) *
        Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2)) := by ring

private lemma tendsto_log_factor_atTop {z t : ℝ} (ht : 0 < t) (m : ℕ) (p : ℝ) :
    Tendsto (fun k : ℝ => |Real.log k - z| ^ m * k ^ p *
        Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2))) atTop (nhds 0) := by
  have hlog0 : Tendsto (fun k : ℝ => Real.log k - z) atTop atTop := by
    simpa [sub_eq_add_neg] using Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := -z))
  have hlog : Tendsto (fun k : ℝ => (Real.log k - z) / t) atTop atTop :=
    hlog0.atTop_div_const ht
  have hcocomp : Tendsto (fun k : ℝ => (Real.log k - z) / t) atTop (cocompact ℝ) :=
    hlog.mono_right (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
  have hcore := (tendsto_abs_pow_mul_exp_sub_sq (m := m) (a := p * t)).comp hcocomp
  have hconst := hcore.const_mul (t ^ m * Real.exp (p * z))
  simp only [mul_zero] at hconst
  refine hconst.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk
  simp only [Function.comp_apply]
  have hkp : k ^ p = Real.exp (p * Real.log k) := by
    rw [Real.rpow_def_of_pos hk, mul_comm]
  have habs : |Real.log k - z| = t * |(Real.log k - z) / t| := by
    rw [abs_div, abs_of_pos ht, mul_div_cancel₀ _ ht.ne']
  rw [hkp, habs, mul_pow]
  have hexp :
      Real.exp (p * z) * Real.exp (p * t * ((Real.log k - z) / t) - ((Real.log k - z) / t) ^ 2 / 2) =
      Real.exp (p * Real.log k) * Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [ht.ne']
    ring
  calc t ^ m * Real.exp (p * z) *
        (|(Real.log k - z) / t| ^ m *
          Real.exp (p * t * ((Real.log k - z) / t) - ((Real.log k - z) / t) ^ 2 / 2))
      = t ^ m * |(Real.log k - z) / t| ^ m *
        (Real.exp (p * z) *
          Real.exp (p * t * ((Real.log k - z) / t) - ((Real.log k - z) / t) ^ 2 / 2)) := by ring
    _ = t ^ m * |(Real.log k - z) / t| ^ m *
        (Real.exp (p * Real.log k) * Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2))) := by rw [hexp]
    _ = t ^ m * |(Real.log k - z) / t| ^ m * Real.exp (p * Real.log k) *
        Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2)) := by ring

lemma hasDerivAt_bump_pos {z t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    HasDerivAt (bump z t) (bumpD z t k) k := by
  have heq : bump z t =ᶠ[nhds k] fun y => Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2)) := by
    filter_upwards [eventually_gt_nhds hk] with y hy
    simp [bump, hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hlog : HasDerivAt (fun y => Real.log y - z) k⁻¹ k := (Real.hasDerivAt_log hk.ne').sub_const z
  have hsq : HasDerivAt (fun y => (Real.log y - z) ^ 2) (2 * (Real.log k - z) * k⁻¹) k :=
    (hlog.pow 2).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun y => -((Real.log y - z) ^ 2) / (2 * t ^ 2))
      (-(2 * (Real.log k - z) * k⁻¹) / (2 * t ^ 2)) k := (hsq.neg).div_const (2 * t ^ 2)
  refine hdiv.exp.congr_deriv ?_
  simp only [bumpD, if_pos hk]
  field_simp [ht.ne', hk.ne']

lemma hasDerivAt_bumpD_pos {z t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    HasDerivAt (bumpD z t) (bumpDD z t k) k := by
  have heq : bumpD z t =ᶠ[nhds k] fun y =>
      -((Real.log y - z) / (t ^ 2 * y)) * Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2)) := by
    filter_upwards [eventually_gt_nhds hk] with y hy
    simp [bumpD, hy]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hlog : HasDerivAt (fun y => Real.log y - z) k⁻¹ k := (Real.hasDerivAt_log hk.ne').sub_const z
  have hden : HasDerivAt (fun y => t ^ 2 * y) (t ^ 2) k := by
    simpa using (hasDerivAt_id k).const_mul (t ^ 2)
  have hfrac : HasDerivAt (fun y => -((Real.log y - z) / (t ^ 2 * y)))
      (-((k⁻¹ * (t ^ 2 * k) - (Real.log k - z) * t ^ 2) / (t ^ 2 * k) ^ 2)) k :=
    (hlog.div hden (by positivity)).neg
  have hexp : HasDerivAt (fun y => Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2)))
      (-((Real.log k - z) / (t ^ 2 * k)) * Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2))) k := by
    have h := hasDerivAt_bump_pos (z := z) ht hk
    simp only [bumpD, if_pos hk] at h
    exact h.congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hk] with y hy; simp [bump, hy])
  refine (hfrac.mul hexp).congr_deriv ?_
  simp only [bumpDD, if_pos hk]
  field_simp [ht.ne', hk.ne']
  ring

private lemma nhdsWithin_ne_eq_sup_Iio_Ioi (a : ℝ) :
    nhdsWithin a ({a}ᶜ) = nhdsWithin a (Iio a) ⊔ nhdsWithin a (Ioi a) := by
  rw [← nhdsWithin_union, Iio_union_Ioi]

lemma hasDerivAt_bump_zero {z t : ℝ} (ht : 0 < t) :
    HasDerivAt (bump z t) (bumpD z t 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [bump, bumpD, lt_irrefl, ↓reduceIte, zero_add, sub_zero, smul_eq_mul]
  rw [nhdsWithin_ne_eq_sup_Iio_Ioi, tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : k < 0)
    simp [not_lt.mpr hk.le]
  · have h := tendsto_log_factor_zero_right (z := z) ht 0 (-1)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    simp [hk, Real.rpow_neg_one]

lemma hasDerivAt_bumpD_zero {z t : ℝ} (ht : 0 < t) :
    HasDerivAt (bumpD z t) (bumpDD z t 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [bumpD, bumpDD, lt_irrefl, ↓reduceIte, zero_add, sub_zero, smul_eq_mul]
  rw [nhdsWithin_ne_eq_sup_Iio_Ioi, tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : k < 0)
    simp [not_lt.mpr hk.le]
  · have h := (tendsto_log_factor_zero_right (z := z) ht 1 (-2)).const_mul (t ^ 2)⁻¹
    simp only [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    rw [if_pos hk, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hk), abs_of_pos (by positivity : 0 < t ^ 2 * k)]
    have hk2 : k ^ (-2 : ℝ) = (k ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk.le, Real.rpow_natCast]
    rw [pow_one, hk2]
    exact le_of_eq (by field_simp [ht.ne', hk.ne'])

lemma continuousOn_bumpDD {z t : ℝ} (ht : 0 < t) :
    ContinuousOn (bumpDD z t) (Ici 0) := by
  intro k hk
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ k from hk) with rfl | hk_pos
  · -- Right continuity at `0`
    rw [ContinuousWithinAt, show bumpDD z t 0 = 0 by simp [bumpDD]]
    have h0 := (tendsto_log_factor_zero_right (z := z) ht 0 (-2)).const_mul (t ^ 2)⁻¹
    have h1 := (tendsto_log_factor_zero_right (z := z) ht 1 (-2)).const_mul (t ^ 2)⁻¹
    have h2 := (tendsto_log_factor_zero_right (z := z) ht 2 (-2)).const_mul (t ^ 4)⁻¹
    have hsum : Tendsto (fun y =>
        (t ^ 4)⁻¹ * (|Real.log y - z| ^ 2 * y ^ (-2 : ℝ) * Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2))) +
        (t ^ 2)⁻¹ * (|Real.log y - z| ^ 1 * y ^ (-2 : ℝ) * Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2))) +
        (t ^ 2)⁻¹ * (|Real.log y - z| ^ 0 * y ^ (-2 : ℝ) * Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2))))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (h2.add h1).add h0
    have hgt : Tendsto (bumpDD z t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ hsum
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [bumpDD, if_pos hy, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < t ^ 4 * y ^ 2)]
      have hy2 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast]
      rw [hy2, pow_zero, one_mul, pow_one]
      have htri : |(Real.log y - z) ^ 2 + t ^ 2 * (Real.log y - z) - t ^ 2| ≤
          |Real.log y - z| ^ 2 + t ^ 2 * |Real.log y - z| + t ^ 2 := by
        calc |(Real.log y - z) ^ 2 + t ^ 2 * (Real.log y - z) - t ^ 2|
            ≤ |(Real.log y - z) ^ 2 + t ^ 2 * (Real.log y - z)| + |t ^ 2| := abs_sub _ _
          _ ≤ |(Real.log y - z) ^ 2| + |t ^ 2 * (Real.log y - z)| + |t ^ 2| := by
              gcongr; exact abs_add_le _ _
          _ = |Real.log y - z| ^ 2 + t ^ 2 * |Real.log y - z| + t ^ 2 := by
              rw [abs_pow, abs_mul, abs_of_pos (sq_pos_of_pos ht)]
      have hfac := div_le_div_of_nonneg_right htri (by positivity : 0 ≤ t ^ 4 * y ^ 2)
      have hmul := mul_le_mul_of_nonneg_right hfac
        (Real.exp_pos (-((Real.log y - z) ^ 2) / (2 * t ^ 2))).le
      refine hmul.trans_eq ?_
      field_simp [ht.ne', hy.ne']
    -- Extend from `nhdsWithin 0 (Ioi 0)` to `nhdsWithin 0 (Ici 0)` since `bumpDD z t 0 = 0`
    rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) from Ioi_insert.symm]
    rw [nhdsWithin_insert]
    have hpure : Tendsto (bumpDD z t) (pure 0) (𝓝 0) := by
      simpa [bumpDD] using tendsto_pure_nhds (bumpDD z t) 0
    exact tendsto_sup.mpr ⟨hpure, hgt⟩
  · -- Continuity at `k > 0`
    have hcont : ContinuousAt (fun y =>
        (((Real.log y - z) ^ 2 + t ^ 2 * (Real.log y - z) - t ^ 2) / (t ^ 4 * y ^ 2)) *
          Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2))) k := by
      have hl : ContinuousAt Real.log k := Real.continuousAt_log hk_pos.ne'
      have hnum : ContinuousAt (fun y => (Real.log y - z) ^ 2 + t ^ 2 * (Real.log y - z) - t ^ 2) k :=
        (((hl.sub continuousAt_const).pow 2).add (continuousAt_const.mul (hl.sub continuousAt_const))).sub
          continuousAt_const
      have hden : ContinuousAt (fun y => t ^ 4 * y ^ 2) k :=
        continuousAt_const.mul (continuousAt_id.pow 2)
      have hexp : ContinuousAt (fun y => Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2))) k :=
        Real.continuous_exp.continuousAt.comp ((((hl.sub continuousAt_const).pow 2).neg).div_const (2 * t ^ 2))
      exact (hnum.div hden (by positivity)).mul hexp
    have heq : bumpDD z t =ᶠ[nhds k] fun y =>
        (((Real.log y - z) ^ 2 + t ^ 2 * (Real.log y - z) - t ^ 2) / (t ^ 4 * y ^ 2)) *
          Real.exp (-((Real.log y - z) ^ 2) / (2 * t ^ 2)) := by
      filter_upwards [eventually_gt_nhds hk_pos] with y hy
      simp [bumpDD, hy]
    exact (hcont.congr heq.symm).continuousWithinAt

lemma tendsto_bumpD_atTop {z t : ℝ} (ht : 0 < t) :
    Tendsto (bumpD z t) atTop (nhds 0) := by
  have h := (tendsto_log_factor_atTop (z := z) ht 1 (-1)).const_mul (t ^ 2)⁻¹
  simp only [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk
  rw [bumpD, if_pos hk, Real.norm_eq_abs, abs_mul, abs_neg, abs_div,
    abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < t ^ 2 * k),
    pow_one, Real.rpow_neg_one]
  exact le_of_eq (by field_simp [ht.ne', hk.ne'])

lemma bumpDD_sign_decomp {z t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    bumpDD z t k =
      ((Real.log k - z) / t - d1 t) * ((Real.log k - z) / t - d2 t) / (t ^ 2 * k ^ 2) *
        Real.exp (-((Real.log k - z) ^ 2) / (2 * t ^ 2)) := by
  simp only [bumpDD, if_pos hk]
  have hq := d1_d2_quad t ((Real.log k - z) / t)
  rw [← hq]
  field_simp [ht.ne', hk.ne']

lemma bumpD_at_root {z t d : ℝ} (ht : 0 < t) :
    bumpD z t (Real.exp (z + t * d)) = (-d / t) * Real.exp (-z - t * d - d ^ 2 / 2) := by
  have hk : 0 < Real.exp (z + t * d) := Real.exp_pos _
  simp only [bumpD, if_pos hk, Real.log_exp]
  have h1 : z + t * d - z = t * d := by ring
  rw [h1]
  have h2 : -((t * d) ^ 2) / (2 * t ^ 2) = -(d ^ 2 / 2) := by
    field_simp [ht.ne']
  rw [h2]
  have h3 : (Real.exp (z + t * d))⁻¹ * Real.exp (-(d ^ 2 / 2)) =
      Real.exp (-z - t * d - d ^ 2 / 2) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  calc -(t * d / (t ^ 2 * Real.exp (z + t * d))) * Real.exp (-(d ^ 2 / 2))
      = (-d / t) * ((Real.exp (z + t * d))⁻¹ * Real.exp (-(d ^ 2 / 2))) := by
        field_simp [ht.ne', hk.ne']
    _ = (-d / t) * Real.exp (-z - t * d - d ^ 2 / 2) := by rw [h3]

/-- Exact `L¹(0, ∞)` norm and integrability of `bumpDD z t`. -/
lemma integrableOn_and_integral_abs_bumpDD {z t : ℝ} (ht : 0 < t) :
    IntegrableOn (bumpDD z t) (Ioi 0) volume ∧
    ∫ k in Ioi (0 : ℝ), |bumpDD z t k| = bumpTV z t := by
  set k1 := Real.exp (z + t * d1 t)
  set k2 := Real.exp (z + t * d2 t)
  have hk1 : 0 < k1 := Real.exp_pos _
  have hk2 : 0 < k2 := Real.exp_pos _
  have hk12 : k1 < k2 := Real.exp_lt_exp.mpr (by nlinarith [d1_lt_d2 ht])
  have hdd_pos1 : ∀ k ∈ Ioo 0 k1, 0 ≤ bumpDD z t k := by
    intro k ⟨hk0, hkk1⟩
    rw [bumpDD_sign_decomp ht hk0]
    have hlog : Real.log k < z + t * d1 t := (Real.log_lt_iff_lt_exp hk0).mpr hkk1
    have hu1 : (Real.log k - z) / t < d1 t := (div_lt_iff₀ ht).mpr (by linarith)
    have hu2 : (Real.log k - z) / t < d2 t := hu1.trans (d1_lt_d2 ht)
    have hprod : 0 ≤ ((Real.log k - z) / t - d1 t) * ((Real.log k - z) / t - d2 t) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    positivity
  have hdd_neg : ∀ k ∈ Ioo k1 k2, bumpDD z t k ≤ 0 := by
    intro k ⟨hkk1, hkk2⟩
    have hk0 : 0 < k := hk1.trans hkk1
    rw [bumpDD_sign_decomp ht hk0]
    have hlog1 : z + t * d1 t < Real.log k := (Real.lt_log_iff_exp_lt hk0).mpr hkk1
    have hlog2 : Real.log k < z + t * d2 t := (Real.log_lt_iff_lt_exp hk0).mpr hkk2
    have hu1 : d1 t < (Real.log k - z) / t := (lt_div_iff₀ ht).mpr (by linarith)
    have hu2 : (Real.log k - z) / t < d2 t := (div_lt_iff₀ ht).mpr (by linarith)
    have hprod : ((Real.log k - z) / t - d1 t) * ((Real.log k - z) / t - d2 t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hprod (by positivity))
      (Real.exp_pos _).le
  have hdd_pos2 : ∀ k ∈ Ioi k2, 0 ≤ bumpDD z t k := by
    intro k hkk2
    have hk0 : 0 < k := hk2.trans hkk2
    rw [bumpDD_sign_decomp ht hk0]
    have hlog2 : z + t * d2 t < Real.log k := (Real.lt_log_iff_exp_lt hk0).mpr hkk2
    have hu2 : d2 t < (Real.log k - z) / t := (lt_div_iff₀ ht).mpr (by linarith)
    have hu1 : d1 t < (Real.log k - z) / t := (d1_lt_d2 ht).trans hu2
    have hprod : 0 ≤ ((Real.log k - z) / t - d1 t) * ((Real.log k - z) / t - d2 t) :=
      mul_nonneg (by linarith) (by linarith)
    positivity
  -- Piece 1: `(0, k1]`
  have hcont := continuousOn_bumpDD (z := z) ht
  have hint1 : IntegrableOn (bumpDD z t) (Ioc 0 k1) volume :=
    (hcont.mono (Icc_subset_Ici_self)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hval1 : ∫ k in Ioc 0 k1, |bumpDD z t k| = bumpD z t k1 := by
    have hae : EqOn (fun k => |bumpDD z t k|) (bumpDD z t) (Ioo 0 k1) := fun k hk =>
      abs_of_nonneg (hdd_pos1 k hk)
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hae,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk1.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := k1)
      (f := bumpD z t) (f' := bumpDD z t)
      (fun k hk => by
        rw [uIcc_of_le hk1.le] at hk
        rcases eq_or_lt_of_le hk.1 with rfl | hkp
        · exact hasDerivAt_bumpD_zero ht
        · exact hasDerivAt_bumpD_pos ht hkp)
      ((hcont.mono (by rw [uIcc_of_le hk1.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
    rw [hftc]; simp [bumpD]
  -- Piece 2: `(k1, k2]`
  have hint2 : IntegrableOn (bumpDD z t) (Ioc k1 k2) volume :=
    (hcont.mono (fun _ hx => hk1.le.trans hx.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hval2 : ∫ k in Ioc k1 k2, |bumpDD z t k| = bumpD z t k1 - bumpD z t k2 := by
    have hae : EqOn (fun k => |bumpDD z t k|) (fun k => -bumpDD z t k) (Ioo k1 k2) := fun k hk =>
      abs_of_nonpos (hdd_neg k hk)
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hae,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_neg,
      ← intervalIntegral.integral_of_le hk12.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := k1) (b := k2)
      (f := bumpD z t) (f' := bumpDD z t)
      (fun k hk => by
        rw [uIcc_of_le hk12.le] at hk
        exact hasDerivAt_bumpD_pos ht (hk1.trans_le hk.1))
      ((hcont.mono (by rw [uIcc_of_le hk12.le]; intro _ hx; exact hk1.le.trans hx.1)).intervalIntegrable)
    rw [hftc]; ring
  -- Piece 3: `(k2, ∞)` via improper integral of nonneg function!
  have hderiv3 : ∀ k ∈ Ici k2, HasDerivAt (bumpD z t) (bumpDD z t k) k := fun k hk =>
    hasDerivAt_bumpD_pos ht (hk2.trans_le hk)
  have hint3 : IntegrableOn (bumpDD z t) (Ioi k2) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv3 (fun k hk => hdd_pos2 k hk) (tendsto_bumpD_atTop ht)
  have hval3 : ∫ k in Ioi k2, |bumpDD z t k| = -bumpD z t k2 := by
    have hae : EqOn (fun k => |bumpDD z t k|) (bumpDD z t) (Ioi k2) := fun k hk =>
      abs_of_nonneg (hdd_pos2 k hk)
    rw [setIntegral_congr_fun measurableSet_Ioi hae,
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv3 hint3 (tendsto_bumpD_atTop ht)]
    ring
  -- Combine all 3 disjoint pieces covering `Ioi 0`
  have hunion1 : Ioi (0 : ℝ) = Ioc 0 k1 ∪ Ioi k1 := (Set.Ioc_union_Ioi_eq_Ioi hk1.le).symm
  have hunion2 : Ioi k1 = Ioc k1 k2 ∪ Ioi k2 := (Set.Ioc_union_Ioi_eq_Ioi hk12.le).symm
  have hdisj1 : Disjoint (Ioc 0 k1) (Ioi k1) := Set.Ioc_disjoint_Ioi_same
  have hdisj2 : Disjoint (Ioc k1 k2) (Ioi k2) := Set.Ioc_disjoint_Ioi_same
  have hint_gt1 : IntegrableOn (bumpDD z t) (Ioi k1) volume := by
    rw [hunion2]; exact hint2.union hint3
  have hint_all : IntegrableOn (bumpDD z t) (Ioi 0) volume := by
    rw [hunion1]; exact hint1.union hint_gt1
  refine ⟨hint_all, ?_⟩
  rw [hunion1, setIntegral_union hdisj1 measurableSet_Ioi hint1.abs hint_gt1.abs,
    hunion2, setIntegral_union hdisj2 measurableSet_Ioi hint2.abs hint3.abs,
    hval1, hval2, hval3]
  have hr1 := bumpD_at_root (z := z) (d := d1 t) ht
  have hr2 := bumpD_at_root (z := z) (d := d2 t) ht
  unfold bumpTV
  change bumpD z t k1 + (bumpD z t k1 - bumpD z t k2 + -bumpD z t k2) = _
  rw [show bumpD z t k1 = (-d1 t / t) * Real.exp (-z - t * d1 t - (d1 t) ^ 2 / 2) from hr1,
    show bumpD z t k2 = (-d2 t / t) * Real.exp (-z - t * d2 t - (d2 t) ^ 2 / 2) from hr2]
  ring

/-- Pointwise Carr-Madan replication of `bump z t (exp x) = exp (-(x - z)^2 / (2 * t^2))`. -/
lemma bump_replicate_pointwise {z t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ k in Ioi (0 : ℝ), bumpDD z t k * max (Real.exp x - k) 0 =
      Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) := by
  set y := Real.exp x
  have hy : 0 < y := Real.exp_pos x
  have hrep := replicate_second_derivative (f := bump z t) (d := bumpD z t) (dd := bumpDD z t)
    hy.le
    (fun k hk => by
      rcases eq_or_lt_of_le hk.1 with rfl | hkp
      · exact hasDerivAt_bump_zero ht
      · exact hasDerivAt_bump_pos ht hkp)
    (fun k hk => by
      rcases eq_or_lt_of_le hk.1 with rfl | hkp
      · exact hasDerivAt_bumpD_zero ht
      · exact hasDerivAt_bumpD_pos ht hkp)
    ((continuousOn_bumpDD ht).mono Icc_subset_Ici_self)
  have hval : bump z t y - bump z t 0 - y * bumpD z t 0 = Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) := by
    simp [bump, bumpD, y, hy]
  rw [hval] at hrep
  rw [← hrep, intervalIntegral.integral_of_le hy.le]
  have hunion : Ioi (0 : ℝ) = Ioc 0 y ∪ Ioi y := (Set.Ioc_union_Ioi_eq_Ioi hy.le).symm
  have hdisj : Disjoint (Ioc 0 y) (Ioi y) := Set.Ioc_disjoint_Ioi_same
  have hint_all := (integrableOn_and_integral_abs_bumpDD (z := z) ht).1
  have hint1 : IntegrableOn (fun k => bumpDD z t k * max (y - k) 0) (Ioc 0 y) volume := by
    refine ((hint_all.mono_set Ioc_subset_Ioi_self).abs.const_mul y).mono' ?_ ?_
    · exact ((hint_all.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable.mul
        ((continuous_const.sub continuous_id).max continuous_const).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with k ⟨hk0, hky⟩
      rw [Real.norm_eq_abs, abs_mul, max_eq_left (sub_nonneg.mpr hky),
        abs_of_nonneg (sub_nonneg.mpr hky), mul_comm y]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hzero2 : EqOn (fun k => bumpDD z t k * max (y - k) 0) (fun _ => 0) (Ioi y) := fun k hk => by
    simp [max_eq_right (sub_nonpos.mpr (le_of_lt (show y < k from hk)))]
  have hint2 : IntegrableOn (fun k => bumpDD z t k * max (y - k) 0) (Ioi y) volume :=
    (integrableOn_zero (μ := volume) (s := Ioi y)).congr_fun hzero2.symm measurableSet_Ioi
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
    setIntegral_congr_fun measurableSet_Ioi hzero2, integral_zero, add_zero]
  refine setIntegral_congr_fun measurableSet_Ioc fun k ⟨_, hky⟩ => ?_
  rw [max_eq_left (sub_nonneg.mpr hky), mul_comm]

/-- Replicate the Gaussian bump expectation of any martingale law by integrating `bumpDD` against calls. -/
lemma callPrice_replicate_bump {μ : Measure ℝ} (hμ : IsMartingaleLaw μ)
    {z t : ℝ} (ht : 0 < t) :
    ∫ k in Ioi (0 : ℝ), bumpDD z t k * callPrice μ 1 k =
      ∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ := by
  have := hμ.prob
  have hdd_int := (integrableOn_and_integral_abs_bumpDD (z := z) ht).1
  let ν := volume.restrict (Ioi (0 : ℝ))
  have : SigmaFinite ν := inferInstance
  let F : ℝ → ℝ → ℝ := fun k x => bumpDD z t k * max (1 * Real.exp x - k) 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (ν.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => bumpDD z t p.1) (ν.prod μ) :=
      hdd_int.aestronglyMeasurable.comp_fst
    have h2 : Continuous (fun p : ℝ × ℝ => max (1 * Real.exp p.2 - p.1) 0) :=
      ((continuous_const.mul (Real.continuous_exp.comp continuous_snd)).sub continuous_fst).max
        continuous_const
    exact h1.mul h2.aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (ν.prod μ) := by
    have hdom : Integrable (fun p : ℝ × ℝ => |bumpDD z t p.1| * Real.exp p.2) (ν.prod μ) :=
      hdd_int.abs.mul_prod hμ.integrable_exp
    refine hdom.mono' hF_meas ?_
    have hpos1 : ∀ᵐ p ∂(ν.prod μ), 0 < p.1 := by
      have h0 : (ν.prod μ) {p : ℝ × ℝ | ¬ 0 < p.1} = 0 := by
        have hsub : {p : ℝ × ℝ | ¬ 0 < p.1} = (Ioi (0 : ℝ))ᶜ ×ˢ (univ : Set ℝ) := by
          ext ⟨a, b⟩; simp
        rw [hsub, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
          compl_inter_self, measure_empty, zero_mul]
      exact ae_iff.mpr h0
    filter_upwards [hpos1] with p hp
    change ‖bumpDD z t p.1 * max (1 * Real.exp p.2 - p.1) 0‖ ≤ |bumpDD z t p.1| * Real.exp p.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (1 * Real.exp p.2 - p.1) 0)]
    have hmax : max (1 * Real.exp p.2 - p.1) 0 ≤ Real.exp p.2 :=
      max_le (by linarith) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left hmax (abs_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  calc ∫ k in Ioi (0 : ℝ), bumpDD z t k * callPrice μ 1 k
      = ∫ k, ∫ x, F k x ∂μ ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        simp only [F, callPrice, integral_const_mul]
    _ = ∫ x, ∫ k, F k x ∂ν ∂μ := hswap
    _ = ∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simpa [F, one_mul] using bump_replicate_pointwise ht x

private lemma continuous_callPrice_strike {η : Measure ℝ} (hη : IsMartingaleLaw η) :
    Continuous (fun k : ℝ => callPrice η 1 k) := by
  have := hη.prob
  have hlip : LipschitzWith 1 (fun k : ℝ => callPrice η 1 k) := by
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
          · rw [max_eq_left ha, max_eq_left hb,
              show (1 * Real.exp x - k1) - (1 * Real.exp x - k2) = -(k1 - k2) by ring, abs_neg]
      _ = |k1 - k2| := by simp
  exact hlip.continuous

/-- Exact signed lower bound on `supPricingError bsCall μ` for any martingale law `μ`
and any Black-Scholes variance `V : NNReal`. -/
theorem bump_lower_bound_martingale {μ : Measure ℝ} (hμ : IsMartingaleLaw μ) (V : NNReal)
    {z t : ℝ} (ht : 0 < t) (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
    sgn * ((∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ) -
           (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure V))) /
        bumpTV z t ≤
      supPricingError (fun S K => bsCall S K V) μ := by
  have hC : IsArbitrageFreeCall (fun S K => bsCall S K V) :=
    callPrice_arbitrageFree (bsMeasure_isMartingaleLaw V)
  have ⟨hdd_int, htv⟩ := integrableOn_and_integral_abs_bumpDD (z := z) ht
  have hbdd : BddAbove {e : ℝ | ∃ K : ℝ, 0 < K ∧ e = |bsCall 1 K V - callPrice μ 1 K|} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hm := (callPrice_arbitrageFree hμ).1 1 k zero_lt_one hk
    have hc := hC.1 1 k zero_lt_one hk
    have h0 : 0 ≤ max (1 - k) 0 := le_max_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound : ∀ k ∈ Ioi (0 : ℝ),
      |bumpDD z t k * (bsCall 1 k V - callPrice μ 1 k)| ≤
        |bumpDD z t k| * supPricingError (fun S K => bsCall S K V) μ := by
    intro k hk
    rw [abs_mul]
    have hle : |bsCall 1 k V - callPrice μ 1 k| ≤ supPricingError (fun S K => bsCall S K V) μ :=
      le_csSup hbdd ⟨k, hk, rfl⟩
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hwit : |∫ k in Ioi (0 : ℝ), bumpDD z t k * (bsCall 1 k V - callPrice μ 1 k)| ≤
      bumpTV z t * supPricingError (fun S K => bsCall S K V) μ := by
    calc |∫ k in Ioi (0 : ℝ), bumpDD z t k * (bsCall 1 k V - callPrice μ 1 k)|
        ≤ ∫ k in Ioi (0 : ℝ), |bumpDD z t k * (bsCall 1 k V - callPrice μ 1 k)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ k in Ioi (0 : ℝ), |bumpDD z t k| * supPricingError (fun S K => bsCall S K V) μ := by
          refine setIntegral_mono_on ?_ (hdd_int.abs.mul_const _) measurableSet_Ioi hbound
          have hcont_diff : Continuous (fun k : ℝ => bsCall 1 k V - callPrice μ 1 k) :=
            (continuous_callPrice_strike (bsMeasure_isMartingaleLaw V)).sub
              (continuous_callPrice_strike hμ)
          refine (hdd_int.abs.mul_const (supPricingError (fun S K => bsCall S K V) μ)).mono'
            (continuous_abs.comp_aestronglyMeasurable
              (hdd_int.aestronglyMeasurable.mul hcont_diff.aestronglyMeasurable)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact hbound k hk
      _ = (∫ k in Ioi (0 : ℝ), |bumpDD z t k|) * supPricingError (fun S K => bsCall S K V) μ :=
          integral_mul_const _ _
      _ = bumpTV z t * supPricingError (fun S K => bsCall S K V) μ := by rw [htv]
  have hrep_bs := callPrice_replicate_bump (bsMeasure_isMartingaleLaw V) (z := z) ht
  have hrep_mu := callPrice_replicate_bump hμ (z := z) ht
  have hsub_int :
      ∫ k in Ioi (0 : ℝ), bumpDD z t k * (bsCall 1 k V - callPrice μ 1 k) =
      (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure V)) -
      (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ) := by
    have h1 : IntegrableOn (fun k => bumpDD z t k * bsCall 1 k V) (Ioi 0) volume := by
      refine hdd_int.abs.mono' ?_ ?_
      · exact hdd_int.aestronglyMeasurable.mul
          (continuous_callPrice_strike (bsMeasure_isMartingaleLaw V)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        have hbd := (callPrice_arbitrageFree (bsMeasure_isMartingaleLaw V)).1 1 k zero_lt_one hk
        have h0 : 0 ≤ bsCall 1 k V := (le_max_right (1 - k) 0).trans hbd.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        exact mul_le_of_le_one_right (abs_nonneg _) hbd.2
    have h2 : IntegrableOn (fun k => bumpDD z t k * callPrice μ 1 k) (Ioi 0) volume := by
      refine hdd_int.abs.mono' ?_ ?_
      · exact hdd_int.aestronglyMeasurable.mul
          (continuous_callPrice_strike hμ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        have hbd := (callPrice_arbitrageFree hμ).1 1 k zero_lt_one hk
        have h0 : 0 ≤ callPrice μ 1 k := (le_max_right (1 - k) 0).trans hbd.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        exact mul_le_of_le_one_right (abs_nonneg _) hbd.2
    have hmul_sub : (fun k => bumpDD z t k * (bsCall 1 k V - callPrice μ 1 k)) =
        fun k => bumpDD z t k * bsCall 1 k V - bumpDD z t k * callPrice μ 1 k := by
      ext k; ring
    rw [hmul_sub, integral_sub h1 h2]
    unfold bsCall
    rw [hrep_bs, hrep_mu]
  rw [hsub_int, abs_sub_comm] at hwit
  have htv_pos : 0 < bumpTV z t := bumpTV_pos ht
  rw [div_le_iff₀ htv_pos]
  calc sgn * ((∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ) -
              (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure V)))
      ≤ |sgn * ((∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ) -
                (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure V)))| := le_abs_self _
    _ = |sgn| * |(∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ) -
                 (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure V))| := abs_mul _ _
    _ ≤ 1 * |(∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ) -
             (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure V))| :=
        mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)
    _ = |(∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ) -
         (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure V))| := one_mul _
    _ ≤ bumpTV z t * supPricingError (fun S K => bsCall S K V) μ := hwit
    _ = supPricingError (fun S K => bsCall S K V) μ * bumpTV z t := mul_comm _ _

/-- Exact signed lower bound on `supPricingError bsCall μ` from any Gaussian bump `(z, t, sgn)`. -/
theorem bump_lower_bound {μ : Measure ℝ} (hμ : InMarketClass μ)
    {z t : ℝ} (ht : 0 < t) (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
    sgn * ((∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂μ) -
           (∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure (logVar μ).toNNReal))) /
        bumpTV z t ≤
      supPricingError (fun S K => bsCall S K (logVar μ).toNNReal) μ :=
  bump_lower_bound_martingale (market_martingale hμ) (logVar μ).toNNReal ht sgn hsgn

/-- Closed-form bump expectation for a single Gaussian `N(m, v)`. -/
noncomputable def gaussBump (z t m v : ℝ) : ℝ :=
  (t / Real.sqrt (t ^ 2 + v)) * Real.exp (-(m - z) ^ 2 / (2 * (t ^ 2 + v)))

lemma integral_bump_gaussianReal {z t m v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    ∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(gaussianReal m v.toNNReal) =
      gaussBump z t m v := by
  have h := gaussian_bump_expectation m z v.toNNReal (t := t ^ 2) (sq_pos_of_pos ht)
  rw [Real.coe_toNNReal v hv] at h
  rw [h]
  unfold gaussBump
  rw [Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.le]

lemma integrable_bump_gaussianReal (z t m : ℝ) (v : NNReal) :
    Integrable (fun x : ℝ => Real.exp (-(x - z) ^ 2 / (2 * t ^ 2))) (gaussianReal m v) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · fun_prop
  · filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnn : 0 ≤ (x - z) ^ 2 / (2 * t ^ 2) := by positivity
    have hle : -(x - z) ^ 2 / (2 * t ^ 2) ≤ 0 := by rw [neg_div]; linarith
    exact Real.exp_le_one_iff.mpr hle

lemma integral_bump_bsMeasure {z t V : ℝ} (ht : 0 < t) (hV : 0 ≤ V) :
    ∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(bsMeasure V.toNNReal) =
      gaussBump z t (-V / 2) V := by
  unfold bsMeasure
  rw [Real.coe_toNNReal V hV]
  exact integral_bump_gaussianReal ht hV

lemma integral_bump_svMeasure {z t v η : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hη0 : -1 ≤ η) (hη1 : η ≤ 1) :
    ∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(svMeasure v η) =
      (1 / 2 : ℝ) * gaussBump z t (-(v * (1 - η)) / 2) (v * (1 - η)) +
      (1 / 2 : ℝ) * gaussBump z t (-(v * (1 + η)) / 2) (v * (1 + η)) := by
  have hv1 : 0 ≤ v * (1 - η) := mul_nonneg hv (by linarith)
  have hv2 : 0 ≤ v * (1 + η) := mul_nonneg hv (by linarith)
  unfold svMeasure bsMeasure
  rw [integral_add_smul (by norm_num) (by norm_num)
      (integrable_bump_gaussianReal _ _ _ _) (integrable_bump_gaussianReal _ _ _ _)]
  rw [Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2,
    integral_bump_gaussianReal ht hv1, integral_bump_gaussianReal ht hv2]

lemma integral_bump_jumpMeasure {z t v0 p J : ℝ} (ht : 0 < t) (hv0 : 0 ≤ v0) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(jumpMeasure v0 p J) =
      (1 - p) * gaussBump z t (jumpDrift v0 p J) v0 +
      p * gaussBump z t (jumpDrift v0 p J + J) v0 := by
  unfold jumpMeasure
  dsimp only
  rw [integral_add_smul (by linarith) hp0
      (integrable_bump_gaussianReal _ _ _ _) (integrable_bump_gaussianReal _ _ _ _),
    integral_bump_gaussianReal ht hv0, integral_bump_gaussianReal ht hv0]

lemma integral_bump_multiScaleMeasure {z t v η J : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hη0 : -1 ≤ η) (hη1 : η ≤ 2) :
    ∫ x, Real.exp (-(x - z) ^ 2 / (2 * t ^ 2)) ∂(multiScaleMeasure v η J) =
      (1 / 2 : ℝ) * gaussBump z t (multiScaleDrift v η J) v +
      (1 / 4 : ℝ) * gaussBump z t (multiScaleDrift v η J + J) (v * (1 + η)) +
      (1 / 4 : ℝ) * gaussBump z t (multiScaleDrift v η J - J / 2) (v * (1 - η / 2)) := by
  have hv1 : 0 ≤ v * (1 + η) := mul_nonneg hv (by linarith)
  have hv2 : 0 ≤ v * (1 - η / 2) := mul_nonneg hv (by linarith)
  unfold multiScaleMeasure
  dsimp only
  rw [integral_add3_smul (by norm_num) (by norm_num) (by norm_num)
      (integrable_bump_gaussianReal _ _ _ _) (integrable_bump_gaussianReal _ _ _ _)
      (integrable_bump_gaussianReal _ _ _ _),
    integral_bump_gaussianReal ht hv, integral_bump_gaussianReal ht hv1,
    integral_bump_gaussianReal ht hv2]

end FourMomentOptionPricing.BumpWitness
