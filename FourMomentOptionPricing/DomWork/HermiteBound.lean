/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.CallAxioms
public import FourMomentOptionPricing.MarketLaws
public import FourMomentOptionPricing.DomWork.lemmas_10
public import FourMomentOptionPricing.DomWork.CallCurvature
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Hermite-Projection Weighted-Sobolev Upper Bound (`Q10`)

Zero-`erf` pure `exp`/`sqrt` strike-uniform upper bound on `|callPrice μ 1 K - callPrice ν 1 K|`
for any two Gaussian-mixture martingale laws `μ, ν` and any Gaussian reference `N(c, s²)` with
`max v_i < 2 s²`:
  `|callPrice μ 1 K - callPrice ν 1 K|² ≤
    s² * min 1 (1 / (2 * √(2π) * s)) *
      (chi / (n + 1) + ∑ k ∈ Icc 1 n, (1 / k - 1 / (n + 1)) * c_k² / k!)`
where `chi = ∫ h² dγ` is the exact Gaussian-kernel Gram form and `c_k = ∫ h He_k dγ` is computed
by the 2-term Hermite-moment recurrence `heMom (k+2) d t = d * heMom (k+1) d t + (k+1)*(t-1) * heMom k d t`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped InnerProductSpace
open FourMomentOptionPricing.CallCurvature (stdPhi stdPhi_pos integrable_stdPhi integral_stdPhi hasDerivAt_stdPhi)

namespace FourMomentOptionPricing.HermiteBound

/-- Standard Gaussian probability measure `N(0, 1)`. -/
noncomputable abbrev stdGauss : Measure ℝ := gaussianReal 0 1

/-- Probabilist's Hermite polynomials `He_0 = 1, He_1 = u, He_{k+2} = u He_{k+1} - (k+1) He_k`. -/
def He : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, u => u
  | k + 2, u => u * He (k + 1) u - (k + 1 : ℝ) * He k u

lemma He_zero (u : ℝ) : He 0 u = 1 := rfl
lemma He_one (u : ℝ) : He 1 u = u := rfl
lemma He_succ_succ (k : ℕ) (u : ℝ) : He (k + 2) u = u * He (k + 1) u - (k + 1 : ℝ) * He k u := rfl

lemma He_deriv : ∀ (k : ℕ) (u : ℝ), HasDerivAt (He (k + 1)) ((k + 1 : ℝ) * He k u) u
  | 0, u => by
    have h1 : He (0 + 1) = fun x => x := funext He_one
    rw [h1]
    simpa [He] using hasDerivAt_id' u
  | k + 1, u => by
    have hrec : He (k + 2) = fun x => x * He (k + 1) x - (k + 1 : ℝ) * He k x := funext (He_succ_succ k)
    rw [hrec]
    cases k with
    | zero =>
      have hd := ((hasDerivAt_id' u).mul (He_deriv 0 u)).sub (hasDerivAt_const u (1 : ℝ))
      have heq : (fun x : ℝ => x * He (0 + 1) x - ((0 : ℕ) + 1 : ℝ) * He 0 x) =
          fun x => x * He (0 + 1) x - 1 := by ext x; simp [He]
      rw [heq]
      refine hd.congr_deriv ?_
      simp [He]; ring
    | succ k' =>
      have h1 := (hasDerivAt_id' u).mul (He_deriv (k' + 1) u)
      have h2 := (He_deriv k' u).const_mul ((k' + 1 : ℕ) + 1 : ℝ)
      have hd := h1.sub h2
      refine hd.congr_deriv ?_
      have hprev : He (k' + 1 + 1) u = u * He (k' + 1) u - (k' + 1 : ℝ) * He k' u := He_succ_succ k' u
      push_cast
      linear_combination -(k' + 2 : ℝ) * hprev

lemma He_gauss_deriv (k : ℕ) (u : ℝ) :
    HasDerivAt (fun x => He k x * stdPhi x) (-He (k + 1) u * stdPhi u) u := by
  cases k with
  | zero =>
    have h := (hasDerivAt_stdPhi u)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [He])).congr_deriv ?_
    simp [He]
  | succ k' =>
    have h1 := He_deriv k' u
    have h2 := hasDerivAt_stdPhi u
    refine (h1.mul h2).congr_deriv ?_
    have hrec := He_succ_succ k' u
    linear_combination stdPhi u * hrec

lemma He_continuous : ∀ k : ℕ, Continuous (He k)
  | 0 => continuous_const
  | 1 => continuous_id
  | k + 2 => (continuous_id.mul (He_continuous (k + 1))).sub (continuous_const.mul (He_continuous k))

lemma He_poly_bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |He k u| ≤ C * (1 + |u|) ^ k
  | 0 => ⟨1, zero_le_one, fun _ => by simp [He]⟩
  | 1 => ⟨1, zero_le_one, fun u => by simp [He]⟩
  | k + 2 => by
    obtain ⟨C1, hC1, hb1⟩ := He_poly_bound (k + 1)
    obtain ⟨C0, hC0, hb0⟩ := He_poly_bound k
    refine ⟨C1 + (k + 1 : ℝ) * C0, by positivity, fun u => ?_⟩
    have hu1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
    have h1 : |u| * |He (k + 1) u| ≤ C1 * (1 + |u|) ^ (k + 2) := by
      calc |u| * |He (k + 1) u| ≤ (1 + |u|) * (C1 * (1 + |u|) ^ (k + 1)) := by
            gcongr; linarith; exact hb1 u
        _ = C1 * (1 + |u|) ^ (k + 2) := by rw [pow_succ']; ring
    have h2 : (k + 1 : ℝ) * |He k u| ≤ (k + 1 : ℝ) * C0 * (1 + |u|) ^ (k + 2) := by
      have hp : (1 + |u|) ^ k ≤ (1 + |u|) ^ (k + 2) := pow_le_pow_right₀ hu1 (by omega)
      calc (k + 1 : ℝ) * |He k u| ≤ (k + 1 : ℝ) * (C0 * (1 + |u|) ^ k) := by gcongr; exact hb0 u
        _ ≤ (k + 1 : ℝ) * (C0 * (1 + |u|) ^ (k + 2)) := by gcongr
        _ = (k + 1 : ℝ) * C0 * (1 + |u|) ^ (k + 2) := by ring
    calc |He (k + 2) u| = |u * He (k + 1) u - (k + 1 : ℝ) * He k u| := rfl
      _ ≤ |u * He (k + 1) u| + |(k + 1 : ℝ) * He k u| := abs_sub _ _
      _ = |u| * |He (k + 1) u| + (k + 1 : ℝ) * |He k u| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
      _ ≤ C1 * (1 + |u|) ^ (k + 2) + (k + 1 : ℝ) * C0 * (1 + |u|) ^ (k + 2) := add_le_add h1 h2
      _ = (C1 + (k + 1 : ℝ) * C0) * (1 + |u|) ^ (k + 2) := by ring

lemma integrable_pow_abs_gaussianReal (m : ℝ) (v : NNReal) (n : ℕ) :
    Integrable (fun u : ℝ => (1 + |u|) ^ n) (gaussianReal m v) := by
  have hpos : Integrable (fun u : ℝ => Real.exp (1 * u)) (gaussianReal m v) :=
    integrable_exp_mul_gaussianReal (μ := m) (v := v) 1
  have hneg : Integrable (fun u : ℝ => Real.exp ((-1) * u)) (gaussianReal m v) :=
    integrable_exp_mul_gaussianReal (μ := m) (v := v) (-1)
  have hdom : Integrable (fun u : ℝ =>
      (n.factorial : ℝ) * Real.exp 1 * (Real.exp (1 * u) + Real.exp ((-1) * u))) (gaussianReal m v) :=
    (hpos.add hneg).const_mul ((n.factorial : ℝ) * Real.exp 1)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_pow : (1 + |u|) ^ n / (n.factorial : ℝ) ≤ Real.exp (1 + |u|) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 1 + |u|) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    exact (Finset.single_le_sum (fun j _ => by positivity) hmem).trans h
  have hfac : (1 + |u|) ^ n ≤ (n.factorial : ℝ) * Real.exp (1 + |u|) := by
    have hfp : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    exact (div_le_iff₀ hfp).mp hexp_pow |>.trans_eq (mul_comm _ _)
  have habs : Real.exp |u| ≤ Real.exp (1 * u) + Real.exp ((-1) * u) := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, one_mul]; linarith [Real.exp_pos ((-1) * u)]
    · rw [abs_of_nonpos hu, neg_one_mul]; linarith [Real.exp_pos (1 * u)]
  calc (1 + |u|) ^ n ≤ (n.factorial : ℝ) * Real.exp (1 + |u|) := hfac
    _ = (n.factorial : ℝ) * Real.exp 1 * Real.exp |u| := by rw [Real.exp_add, mul_assoc]
    _ ≤ (n.factorial : ℝ) * Real.exp 1 * (Real.exp (1 * u) + Real.exp ((-1) * u)) := by gcongr

lemma memLp_He_stdGauss (k : ℕ) : MemLp (He k) 2 stdGauss := by
  obtain ⟨C, hC, hb⟩ := He_poly_bound k
  have hint : Integrable (fun u => (C * (1 + |u|) ^ k) ^ 2) stdGauss := by
    have h := integrable_pow_abs_gaussianReal 0 1 (2 * k)
    have heq : (fun u : ℝ => (C * (1 + |u|) ^ k) ^ 2) = fun u => C ^ 2 * (1 + |u|) ^ (2 * k) := by
      ext u; rw [mul_pow, ← pow_mul, mul_comm k 2]
    exact heq ▸ h.const_mul (C ^ 2)
  refine (memLp_two_iff_integrable_sq (He_continuous k).aestronglyMeasurable).mpr ?_
  refine hint.mono' ((He_continuous k).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (abs_nonneg _) (hb u) 2
  simpa [sq_abs] using this

lemma integral_stdGauss_eq_stdPhi (f : ℝ → ℝ) :
    ∫ u, f u ∂stdGauss = ∫ u, f u * stdPhi u := by
  unfold stdGauss
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [gaussianPDFReal, stdPhi, smul_eq_mul, mul_comm]

lemma tendsto_poly_stdPhi_cocompact (m : ℕ) :
    Tendsto (fun u : ℝ => (1 + |u|) ^ m * stdPhi u) (cocompact ℝ) (nhds 0) := by
  -- Bound `(1 + |u|)^m ≤ 2^m * (1 + |u|^m)` and use exponential decay of `stdPhi u`
  have hdecay (k : ℕ) : Tendsto (fun u : ℝ => |u| ^ k * Real.exp (-u ^ 2 / 2)) (cocompact ℝ) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hexp_pow : ∀ x : ℝ, 0 ≤ x → x ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp x := fun x hx => by
      have h := Real.sum_le_exp_of_nonneg hx (k + 2)
      have hmem : k + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
      exact (Finset.single_le_sum (fun j _ => by positivity) hmem).trans h
    set C := (2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)
    set R := max 1 (C / ε + 1)
    have hmem : {u : ℝ | R < |u|} ∈ cocompact ℝ := by
      rw [cocompact_eq_atBot_atTop]
      refine Filter.mem_sup.mpr ⟨?_, ?_⟩
      · filter_upwards [Filter.eventually_lt_atBot (-R)] with u hu
        rw [abs_of_neg (by linarith [le_max_left (1:ℝ) (C/ε+1)])]; linarith
      · filter_upwards [Filter.eventually_gt_atTop R] with u hu
        rw [abs_of_pos (by linarith [le_max_left (1:ℝ) (C/ε+1)])]; linarith
    refine Filter.mem_of_superset hmem fun u hu => ?_
    change R < |u| at hu
    change dist (|u| ^ k * Real.exp (-u ^ 2 / 2)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hu1 : 1 < |u| := lt_of_le_of_lt (le_max_left _ _) hu
    have hup : 0 < |u| := zero_lt_one.trans hu1
    have h1 := hexp_pow (u ^ 2 / 2) (by positivity)
    have h1pos : 0 < (u ^ 2 / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have : 0 < u ^ 2 := by rw [← sq_abs]; positivity
      positivity
    rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg]
    have h2 : (Real.exp (u ^ 2 / 2))⁻¹ ≤ ((k + 1).factorial : ℝ) / (u ^ 2 / 2) ^ (k + 1) := by
      rw [← inv_div ((u ^ 2 / 2) ^ (k + 1))]
      exact inv_anti₀ h1pos h1
    have h3 : |u| ^ k * (Real.exp (u ^ 2 / 2))⁻¹ ≤ C / |u| := by
      calc |u| ^ k * (Real.exp (u ^ 2 / 2))⁻¹
          ≤ |u| ^ k * (((k + 1).factorial : ℝ) / (u ^ 2 / 2) ^ (k + 1)) := by gcongr
        _ = C * (|u| ^ k / (u ^ 2) ^ (k + 1)) := by unfold C; rw [div_pow]; field_simp
        _ ≤ C / |u| := by
            have hu2 : (u ^ 2) ^ (k + 1) = |u| ^ (2 * k + 2) := by
              rw [← sq_abs, ← pow_mul]; ring
            rw [hu2, div_eq_mul_inv C]
            gcongr
            rw [div_le_iff₀ (pow_pos hup _)]
            have hpow : |u| ^ (k + 1) ≤ |u| ^ (2 * k + 2) := pow_le_pow_right₀ hu1.le (by omega)
            calc |u| ^ k = |u|⁻¹ * |u| ^ (k + 1) := by
                  rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hup.ne', one_mul]
              _ ≤ |u|⁻¹ * |u| ^ (2 * k + 2) := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hup.le)
    have h4 : C / |u| < ε := by
      rw [div_lt_iff₀ hup]
      have hR : C / ε + 1 ≤ R := le_max_right _ _
      have hlt : C / ε < |u| := by linarith
      have hmul := (div_lt_iff₀ hε).mp hlt
      linarith
    exact h3.trans_lt h4
  have hsum : Tendsto (fun u : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * (2 : ℝ) ^ m *
        (|u| ^ 0 * Real.exp (-u ^ 2 / 2) + |u| ^ m * Real.exp (-u ^ 2 / 2)))
      (cocompact ℝ) (nhds 0) := by
    simpa using ((hdecay 0).add (hdecay m)).const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * (2 : ℝ) ^ m)
  refine squeeze_zero_norm (fun u => ?_) hsum
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (stdPhi_pos u).le)]
  unfold stdPhi
  have hle : (1 + |u|) ^ m ≤ (2 : ℝ) ^ m * (1 + |u| ^ m) := by
    have h1 : 1 + |u| ≤ 2 * max 1 |u| := by linarith [le_max_left (1:ℝ) |u|, le_max_right (1:ℝ) |u|]
    calc (1 + |u|) ^ m ≤ (2 * max 1 |u|) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = (2 : ℝ) ^ m * (max 1 |u|) ^ m := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ m * (1 + |u| ^ m) := by
          gcongr
          rcases le_total 1 |u| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg u) m]
  have hfac := mul_le_mul_of_nonneg_right hle
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))) (Real.exp_pos (-u ^ 2 / 2)).le)
  refine hfac.trans_eq ?_
  rw [pow_zero, one_mul]; ring

lemma integrable_stdGauss_iff_mul_stdPhi {g : ℝ → ℝ} :
    Integrable g stdGauss ↔ Integrable (fun u => g u * stdPhi u) volume := by
  unfold stdGauss
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun u => by simp [gaussianPDF_def])]
  have heq : (fun u => (gaussianPDF 0 1 u).toReal • g u) = fun u => g u * stdPhi u := by
    ext u
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    simp [gaussianPDFReal, stdPhi, smul_eq_mul, mul_comm]
  rw [heq]

/-- Gaussian integration by parts against `He_{k+1}` for smooth `f` with vanishing boundary. -/
lemma stdGauss_ibp_He {f f' : ℝ → ℝ} (k : ℕ)
    (hderiv : ∀ u, HasDerivAt f (f' u) u)
    (hf_int : Integrable (fun u => f u * He (k + 1) u) stdGauss)
    (hf'_int : Integrable (fun u => f' u * He k u) stdGauss)
    (htend : Tendsto (fun u => f u * (He k u * stdPhi u)) (cocompact ℝ) (nhds 0)) :
    ∫ u, f u * He (k + 1) u ∂stdGauss = ∫ u, f' u * He k u ∂stdGauss := by
  rw [integral_stdGauss_eq_stdPhi, integral_stdGauss_eq_stdPhi]
  have h1 : Integrable (fun u => f u * He (k + 1) u * stdPhi u) volume :=
    integrable_stdGauss_iff_mul_stdPhi.mp hf_int
  have h2 : Integrable (fun u => f' u * He k u * stdPhi u) volume :=
    integrable_stdGauss_iff_mul_stdPhi.mp hf'_int
  have hd : ∀ u, HasDerivAt (fun x => f x * (He k x * stdPhi x))
      (f' u * He k u * stdPhi u - f u * He (k + 1) u * stdPhi u) u := fun u =>
    ((hderiv u).mul (He_gauss_deriv k u)).congr_deriv (by ring)
  have ht_bot : Tendsto (fun u => f u * (He k u * stdPhi u)) atBot (nhds 0) :=
    htend.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  have ht_top : Tendsto (fun u => f u * (He k u * stdPhi u)) atTop (nhds 0) :=
    htend.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)
  have hzero := integral_of_hasDerivAt_of_tendsto hd (h2.sub h1) ht_bot ht_top
  rw [sub_self, integral_sub h2 h1] at hzero
  linarith

/-- Orthogonality of probabilist's Hermite polynomials in `L²(stdGauss)`. -/
lemma He_orthog : ∀ j k : ℕ,
    ∫ u, He j u * He k u ∂stdGauss = if j = k then (k.factorial : ℝ) else 0
  | 0, 0 => by simp [He]
  | 0, k + 1 => by
    simp only [Nat.zero_ne_add_one, ↓reduceIte, He_zero, one_mul]
    have h1 := stdGauss_ibp_He (f := fun _ => (1 : ℝ)) (f' := fun _ => 0) k
      (fun u => hasDerivAt_const u 1)
      (by simpa using (memLp_He_stdGauss (k + 1)).integrable one_le_two)
      (by simp)
      (by
        obtain ⟨C, hC, hb⟩ := He_poly_bound k
        refine squeeze_zero_norm (fun u => ?_)
          (by simpa using (tendsto_poly_stdPhi_cocompact k).const_mul C)
        rw [one_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (stdPhi_pos u)]
        exact (mul_le_mul_of_nonneg_right (hb u) (stdPhi_pos u).le).trans_eq (by ring))
    simpa using h1
  | j + 1, 0 => by
    have h := He_orthog 0 (j + 1)
    simp only [Nat.zero_ne_add_one, ↓reduceIte] at h
    simpa [mul_comm] using h
  | j + 1, k + 1 => by
    have hmul_int : Integrable (fun u => ((j + 1 : ℝ) * He j u) * He k u) stdGauss := by
      simpa [mul_assoc] using ((memLp_He_stdGauss j).integrable_mul (memLp_He_stdGauss k)).const_mul (j + 1 : ℝ)
    have h1 := stdGauss_ibp_He (f := He (j + 1)) (f' := fun u => (j + 1 : ℝ) * He j u) k
      (He_deriv j)
      ((memLp_He_stdGauss (j + 1)).integrable_mul (memLp_He_stdGauss (k + 1)))
      hmul_int
      (by
        obtain ⟨C1, hC1, hb1⟩ := He_poly_bound (j + 1)
        obtain ⟨C2, hC2, hb2⟩ := He_poly_bound k
        refine squeeze_zero_norm (fun u => ?_)
          (by simpa using (tendsto_poly_stdPhi_cocompact (j + 1 + k)).const_mul (C1 * C2))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdPhi_pos u)]
        calc |He (j + 1) u| * (|He k u| * stdPhi u)
            ≤ (C1 * (1 + |u|) ^ (j + 1)) * (C2 * (1 + |u|) ^ k * stdPhi u) := by
              exact mul_le_mul (hb1 u) (mul_le_mul_of_nonneg_right (hb2 u) (stdPhi_pos u).le)
                (mul_nonneg (abs_nonneg _) (stdPhi_pos u).le) (by positivity)
          _ = C1 * C2 * ((1 + |u|) ^ (j + 1 + k) * stdPhi u) := by rw [pow_add]; ring)
    have hmul : (fun u => ((j + 1 : ℝ) * He j u) * He k u) =
        fun u => (j + 1 : ℝ) * (He j u * He k u) := by ext u; ring
    rw [h1, hmul, integral_const_mul, He_orthog j k]
    by_cases hjk : j = k
    · subst hjk; simp [Nat.factorial_succ]
    · simp [hjk]

/-- Every monomial `u^k` is in the real linear span of `{He 0, ..., He k}`. -/
lemma pow_mem_span_He : ∀ k : ℕ, ∀ w : ℝ → ℝ, MemLp w 2 stdGauss →
    (∀ j : ℕ, ∫ u, w u * He j u ∂stdGauss = 0) →
    ∫ u, w u * u ^ k ∂stdGauss = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w hw hzero
    -- Express `u^k - He k u` as a linear combination of `u^j` for `j < k`!
    -- Even easier: prove `∃ coeffs : Fin k → ℝ, ∀ u, u^k = He k u + ∑ i : Fin k, coeffs i * u^i.val`
    have hexpr : ∀ n : ℕ, ∃ c : Fin n → ℝ, ∀ u : ℝ,
        He n u = u ^ n + ∑ i : Fin n, c i * u ^ (i : ℕ) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
        match n with
        | 0 => exact ⟨Fin.elim0, fun u => by simp [He]⟩
        | 1 => exact ⟨fun _ => 0, fun u => by simp [He]⟩
        | m + 2 =>
          obtain ⟨c1, hc1⟩ := ihn (m + 1) (by omega)
          obtain ⟨c0, hc0⟩ := ihn m (by omega)
          let c : Fin (m + 2) → ℝ := fun i =>
            (if h1 : 1 ≤ i.val then c1 ⟨i.val - 1, by omega⟩ else 0) -
            (if h0 : i.val < m then (m + 1 : ℝ) * c0 ⟨i.val, h0⟩ else
             if i.val = m then (m + 1 : ℝ) else 0)
          refine ⟨c, fun u => ?_⟩
          rw [He_succ_succ m u, hc1 u, hc0 u]
          -- Expand `u * (u^(m+1) + ∑_{j<m+1} c1 j * u^j) - (m+1) * (u^m + ∑_{j<m} c0 j * u^j)`
          have hsum_split :
              ∑ i : Fin (m + 2), c i * u ^ (i : ℕ) =
              (∑ j : Fin (m + 1), c1 j * u ^ ((j : ℕ) + 1)) -
              ((m + 1 : ℝ) * u ^ m + ∑ j : Fin m, (m + 1 : ℝ) * c0 j * u ^ (j : ℕ)) := by
            simp only [c, sub_mul, Finset.sum_sub_distrib]
            congr 1
            · rw [Fin.sum_univ_succ]
              have h0 : ¬ (1 ≤ (0 : ℕ)) := by omega
              simp only [Fin.val_zero, h0, ↓reduceDIte, zero_mul, zero_add]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj : 1 ≤ j.succ.val := by simp [Fin.val_succ]
              simp [Fin.val_succ, hj]
            · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have h1 : ¬ (m + 1 < m) := by omega
              have h2 : ¬ (m + 1 = m) := by omega
              have h3 : ¬ (m < m) := by omega
              simp only [Fin.val_last, Fin.val_castSucc, h1, h2, h3, ↓reduceDIte, ↓reduceIte,
                zero_mul, add_zero]
              rw [add_comm]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [j.isLt]
          rw [hsum_split, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          have hpow1 : u * u ^ (m + 1) = u ^ (m + 2) := by ring
          have hpow2 : ∑ j : Fin (m + 1), u * (c1 j * u ^ (j : ℕ)) =
              ∑ j : Fin (m + 1), c1 j * u ^ ((j : ℕ) + 1) :=
            Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
          have hpow3 : ∑ j : Fin m, (m + 1 : ℝ) * (c0 j * u ^ (j : ℕ)) =
              ∑ j : Fin m, (m + 1 : ℝ) * c0 j * u ^ (j : ℕ) :=
            Finset.sum_congr rfl fun j _ => by ring
          rw [hpow1, hpow2, hpow3]
          ring
    obtain ⟨c, hc⟩ := hexpr k
    have hpow_mem (j : ℕ) : MemLp (fun u : ℝ => u ^ j) 2 stdGauss := by
      refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
      refine (integrable_pow_abs_gaussianReal 0 1 (2 * j)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul, mul_comm j 2]
      calc u ^ (2 * j) = (u ^ 2) ^ j := by rw [pow_mul]
        _ = (|u| ^ 2) ^ j := by rw [sq_abs]
        _ = |u| ^ (2 * j) := by rw [← pow_mul]
        _ ≤ (1 + |u|) ^ (2 * j) := pow_le_pow_left₀ (abs_nonneg u) (by linarith) (2 * j)
    have heq : (fun u => w u * He k u) =
        fun u => w u * u ^ k + ∑ i : Fin k, (c i) * (w u * u ^ (i : ℕ)) := by
      ext u; rw [hc u, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hint_k : Integrable (fun u => w u * u ^ k) stdGauss := hw.integrable_mul (hpow_mem k)
    have hint_i (i : Fin k) : Integrable (fun u => c i * (w u * u ^ (i : ℕ))) stdGauss :=
      (hw.integrable_mul (hpow_mem i.val)).const_mul (c i)
    have h0 := hzero k
    rw [heq, integral_add hint_k (integrable_finsetSum _ fun i _ => hint_i i),
      integral_finsetSum _ fun i _ => hint_i i] at h0
    have hsum0 : ∑ i : Fin k, ∫ u, c i * (w u * u ^ (i : ℕ)) ∂stdGauss = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, ih i.val i.isLt w hw hzero, mul_zero]
    linarith

/-- Completeness of Hermite polynomials in `L²(stdGauss)` via characteristic function uniqueness. -/
theorem He_complete {w : ℝ → ℝ} (hw : MemLp w 2 stdGauss)
    (hzero : ∀ k : ℕ, ∫ u, w u * He k u ∂stdGauss = 0) :
    w =ᵐ[stdGauss] 0 := by
  -- Step 1: For every `t : ℝ`, `∫ u, (w u : ℂ) * Complex.exp (I * t * u) ∂stdGauss = 0`
  have hcf : ∀ t : ℝ, ∫ u, (w u : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂stdGauss = 0 := by
    intro t
    let F : ℕ → ℝ → ℂ := fun N u =>
      (w u : ℂ) * ∑ k ∈ Finset.range N, (Complex.I * (t : ℂ) * (u : ℂ)) ^ k / (k.factorial : ℂ)
    let bound : ℝ → ℝ := fun u => ‖w u‖ * (Real.exp (|t| * u) + Real.exp (-|t| * u))
    have hdom_mem : MemLp (fun u => Real.exp (|t| * u) + Real.exp (-|t| * u)) 2 stdGauss := by
      have hexp (a : ℝ) : MemLp (fun u => Real.exp (a * u)) 2 stdGauss := by
        refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
        have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * a)
        have heq : (fun u : ℝ => (Real.exp (a * u)) ^ 2) = fun u => Real.exp (2 * a * u) := by
          ext u; rw [← Real.exp_nat_mul]; congr 1; ring
        exact heq ▸ h
      exact (hexp |t|).add (hexp (-|t|))
    have hbound_int : Integrable bound stdGauss := hw.norm.integrable_mul hdom_mem
    have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) stdGauss := by
      have h1 : AEStronglyMeasurable (fun u => (w u : ℂ)) stdGauss :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable
      have h2 : Continuous (fun u : ℝ => ∑ k ∈ Finset.range N, (Complex.I * (t : ℂ) * (u : ℂ)) ^ k / (k.factorial : ℂ)) :=
        continuous_finset_sum _ fun k _ => by fun_prop
      exact h1.mul h2.aestronglyMeasurable
    have hF_bound (N : ℕ) : ∀ᵐ u ∂stdGauss, ‖F N u‖ ≤ bound u := by
      filter_upwards with u
      simp only [F, bound, norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖∑ k ∈ Finset.range N, (Complex.I * (t : ℂ) * (u : ℂ)) ^ k / (k.factorial : ℂ)‖
          ≤ ∑ k ∈ Finset.range N, ‖(Complex.I * (t : ℂ) * (u : ℂ)) ^ k / (k.factorial : ℂ)‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.range N, (|t| * |u|) ^ k / (k.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              Complex.norm_natCast]
        _ ≤ Real.exp (|t| * |u|) := Real.sum_le_exp_of_nonneg (by positivity) N
        _ ≤ Real.exp (|t| * u) + Real.exp (-|t| * u) := by
            rcases le_total 0 u with hu | hu
            · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-|t| * u)]
            · rw [abs_of_nonpos hu, mul_neg, ← neg_mul]; linarith [Real.exp_pos (|t| * u)]
    have hF_lim : ∀ᵐ u ∂stdGauss,
        Tendsto (fun N => F N u) atTop (nhds ((w u : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))) := by
      filter_upwards with u
      have hexp : Tendsto (fun N => ∑ k ∈ Finset.range N, (Complex.I * (t : ℂ) * (u : ℂ)) ^ k / (k.factorial : ℂ))
          atTop (nhds (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))) := by
        simpa [Complex.exp_eq_exp_ℂ] using
          (NormedSpace.expSeries_div_hasSum_exp (Complex.I * (t : ℂ) * (u : ℂ))).tendsto_sum_nat
      exact tendsto_const_nhds.mul hexp
    have hlim := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
    have hFN_zero (N : ℕ) : ∫ u, F N u ∂stdGauss = 0 := by
      have heq : F N = fun u => ∑ k ∈ Finset.range N,
          ((Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) * ((w u * u ^ k : ℝ) : ℂ) := by
        ext u; simp only [F, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow]; push_cast; ring
      rw [heq, integral_finsetSum]
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [integral_const_mul, integral_complex_ofReal, pow_mem_span_He k w hw hzero,
          Complex.ofReal_zero, mul_zero]
      · intro k _
        have hpow_mem : MemLp (fun u : ℝ => u ^ k) 2 stdGauss := by
          refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
          refine (integrable_pow_abs_gaussianReal 0 1 (2 * k)).mono' (by fun_prop)
            (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul, mul_comm k 2]
          calc u ^ (2 * k) = (u ^ 2) ^ k := by rw [pow_mul]
            _ = (|u| ^ 2) ^ k := by rw [sq_abs]
            _ = |u| ^ (2 * k) := by rw [← pow_mul]
            _ ≤ (1 + |u|) ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg u) (by linarith) (2 * k)
        have hi : Integrable (fun u => w u * u ^ k) stdGauss := hw.integrable_mul hpow_mem
        exact hi.ofReal.const_mul _
    simp_rw [hFN_zero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Step 2: Split `w = w⁺ - w⁻` and apply `Measure.ext_of_charFun`
  let wp : ℝ → ℝ := fun u => max (w u) 0
  let wn : ℝ → ℝ := fun u => max (-w u) 0
  have hw_int : Integrable w stdGauss := hw.integrable one_le_two
  have hwp_int : Integrable wp stdGauss := hw_int.sup (integrable_const 0)
  have hwn_int : Integrable wn stdGauss := hw_int.neg.sup (integrable_const 0)
  let μp : Measure ℝ := stdGauss.withDensity (fun u => ENNReal.ofReal (wp u))
  let μn : Measure ℝ := stdGauss.withDensity (fun u => ENNReal.ofReal (wn u))
  have : IsFiniteMeasure μp := ⟨by
    unfold μp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwp_int (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μn := ⟨by
    unfold μn
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwn_int (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
    exact ENNReal.ofReal_lt_top⟩
  have hchar : charFun μp = charFun μn := by
    ext t
    rw [charFun_apply_real, charFun_apply_real]
    have hcomp (f : ℝ → ℝ) (hf_int : Integrable f stdGauss) (hf_nn : ∀ u, 0 ≤ f u) :
        ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(stdGauss.withDensity (fun u => ENNReal.ofReal (f u))) =
        ∫ x, (f x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂stdGauss := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ (hf_int.aemeasurable.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hf_nn x), Complex.real_smul]
      congr 2; ring
    dsimp only [μp, μn]
    rw [hcomp wp hwp_int (fun _ => le_max_right _ _), hcomp wn hwn_int (fun _ => le_max_right _ _)]
    have hsub : (fun x => (wp x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
                          (wn x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
        fun x => (w x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
      ext x
      have hreal : wp x - wn x = w x := by
        dsimp [wp, wn]; rcases le_total 0 (w x) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      rw [← sub_mul, ← Complex.ofReal_sub, hreal]
    have hint_c (f : ℝ → ℝ) (hf : Integrable f stdGauss) :
        Integrable (fun x => (f x : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) stdGauss := by
      refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
          (by fun_prop)
      · rw [norm_mul, Complex.norm_real]
        have h1 : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
          have : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [h1, mul_one]
    have h0 := hcf t
    rw [← hsub, integral_sub (hint_c wp hwp_int) (hint_c wn hwn_int)] at h0
    exact sub_eq_zero.mp h0
  have hmeas_eq : μp = μn := Measure.ext_of_charFun hchar
  -- Densities agree a.e. w.r.t. `stdGauss`
  have hae_enn : (fun u => ENNReal.ofReal (wp u)) =ᵐ[stdGauss] (fun u => ENNReal.ofReal (wn u)) :=
    (withDensity_eq_iff_of_sigmaFinite (hwp_int.aemeasurable.ennreal_ofReal)
      (hwn_int.aemeasurable.ennreal_ofReal)).mp hmeas_eq
  filter_upwards [hae_enn] with u hu
  have hreal : wp u = wn u :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hu
  dsimp [wp, wn] at hreal
  rcases le_total 0 (w u) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)] at hreal; exact hreal
  · rw [max_eq_right h, max_eq_left (by linarith)] at hreal; change w u = 0; linarith

/-! ### Hilbert Basis of Normalized Hermite Polynomials in `L²(stdGauss)` -/

noncomputable def heBasisVec (k : ℕ) : Lp ℝ 2 stdGauss :=
  (Real.sqrt (k.factorial : ℝ))⁻¹ • (memLp_He_stdGauss k).toLp (He k)

lemma heBasisVec_orthonormal : Orthonormal ℝ heBasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold heBasisVec
  rw [inner_smul_left, inner_smul_right, L2.inner_def]
  simp only [RCLike.conj_to_real, RCLike.inner_apply, conj_trivial]
  have hae : (fun u => ((memLp_He_stdGauss j).toLp (He j) u) * ((memLp_He_stdGauss i).toLp (He i) u)) =ᵐ[stdGauss]
      fun u => He i u * He j u := by
    filter_upwards [(memLp_He_stdGauss i).coeFn_toLp, (memLp_He_stdGauss j).coeFn_toLp] with u hi hj
    rw [hi, hj, mul_comm]
  rw [integral_congr_ae hae, He_orthog i j]
  split_ifs with h
  · subst h
    have hfp : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
    have hs : Real.sqrt (i.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
    field_simp [hs]
    rw [Real.sq_sqrt hfp.le]
  · simp

noncomputable def hermiteBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 stdGauss) :=
  HilbertBasis.mkOfOrthogonalEqBot heBasisVec_orthonormal (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hzero : ∀ k : ℕ, ∫ u, (x : ℝ → ℝ) u * He k u ∂stdGauss = 0 := by
      intro k
      have horth : ⟪heBasisVec k, x⟫_ℝ = 0 := by
        rw [Submodule.mem_orthogonal] at hx
        exact hx (heBasisVec k) (Submodule.subset_span ⟨k, rfl⟩)
      unfold heBasisVec at horth
      rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at horth
      have hne : (Real.sqrt (k.factorial : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
      have hi0 : ⟪(memLp_He_stdGauss k).toLp (He k), x⟫_ℝ = 0 := horth.resolve_left hne
      rw [L2.inner_def] at hi0
      simp only [RCLike.inner_apply, conj_trivial] at hi0
      have hae : (fun u => (x : ℝ → ℝ) u * ((memLp_He_stdGauss k).toLp (He k) u)) =ᵐ[stdGauss]
          fun u => (x : ℝ → ℝ) u * He k u := by
        filter_upwards [(memLp_He_stdGauss k).coeFn_toLp] with u hu; rw [hu]
      rwa [integral_congr_ae hae] at hi0
    have h0 := He_complete (Lp.memLp x) hzero
    exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 stdGauss).symm))

lemma hermiteBasis_apply (k : ℕ) : hermiteBasis k = heBasisVec k := by
  unfold hermiteBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Higher-order Gaussian Poincaré / weighted-Sobolev duality inequality! -/
theorem hermite_sobolev_bound (F F' H : Lp ℝ 2 stdGauss) (n : ℕ)
    (hH0 : ⟪H, heBasisVec 0⟫_ℝ = 0)
    (hIBP : ∀ k : ℕ, ⟪F, heBasisVec (k + 1)⟫_ℝ = ⟪F', heBasisVec k⟫_ℝ / Real.sqrt (k + 1 : ℝ)) :
    ⟪F, H⟫_ℝ ^ 2 ≤
      ‖F'‖ ^ 2 *
        (‖H‖ ^ 2 / (n + 1 : ℝ) +
         ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ) - 1 / (n + 1 : ℝ)) * ⟪H, heBasisVec k⟫_ℝ ^ 2) := by
  let a : ℕ → ℝ := fun k => ⟪F, heBasisVec k⟫_ℝ
  let b : ℕ → ℝ := fun k => ⟪H, heBasisVec k⟫_ℝ
  let d : ℕ → ℝ := fun k => ⟪F', heBasisVec k⟫_ℝ
  have hFH : HasSum (fun k => a k * b k) ⟪F, H⟫_ℝ := by
    simpa [a, b, hermiteBasis_apply, real_inner_comm] using hermiteBasis.hasSum_inner_mul_inner F H
  have hHH : HasSum (fun k => b k ^ 2) (‖H‖ ^ 2) := by
    have h := hermiteBasis.hasSum_inner_mul_inner H H
    simpa [b, hermiteBasis_apply, real_inner_comm, real_inner_self_eq_norm_sq, pow_two] using h
  have hFF' : HasSum (fun k => d k ^ 2) (‖F'‖ ^ 2) := by
    have h := hermiteBasis.hasSum_inner_mul_inner F' F'
    simpa [d, hermiteBasis_apply, real_inner_comm, real_inner_self_eq_norm_sq, pow_two] using h
  -- Finite-sum Cauchy-Schwarz for every `N ≥ n + 1`, then take limit `N → ∞`!
  set R := ‖H‖ ^ 2 / (n + 1 : ℝ) +
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ) - 1 / (n + 1 : ℝ)) * b k ^ 2
  have hfin : ∀ N : ℕ, n + 1 ≤ N → (∑ k ∈ Finset.range N, a k * b k) ^ 2 ≤ ‖F'‖ ^ 2 * R := by
    intro N hN
    -- Split off `k = 0` (where `b 0 = 0`)
    have hsum0 : ∑ k ∈ Finset.range N, a k * b k = ∑ k ∈ Finset.Ico 1 N, a k * b k := by
      have : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [this, Finset.sum_insert (by simp)]
      simp only [b, hH0, mul_zero, zero_add]
    rw [hsum0]
    have hcs : (∑ k ∈ Finset.Ico 1 N, (Real.sqrt (k : ℝ) * a k) * (b k / Real.sqrt (k : ℝ))) ^ 2 ≤
        (∑ k ∈ Finset.Ico 1 N, (Real.sqrt (k : ℝ) * a k) ^ 2) *
        (∑ k ∈ Finset.Ico 1 N, (b k / Real.sqrt (k : ℝ)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hrew : ∑ k ∈ Finset.Ico 1 N, (Real.sqrt (k : ℝ) * a k) * (b k / Real.sqrt (k : ℝ)) =
        ∑ k ∈ Finset.Ico 1 N, a k * b k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1
      have hsq : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
      field_simp [hsq]
    rw [hrew] at hcs
    have hF_bd : ∑ k ∈ Finset.Ico 1 N, (Real.sqrt (k : ℝ) * a k) ^ 2 ≤ ‖F'‖ ^ 2 := by
      have heq : ∑ k ∈ Finset.Ico 1 N, (Real.sqrt (k : ℝ) * a k) ^ 2 =
          ∑ m ∈ Finset.range (N - 1), d m ^ 2 := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Ico] at hk1 hk2; omega
        · intro m hm; simp only [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          have ha_eq : a (m + 1) = d m / Real.sqrt (m + 1 : ℝ) := hIBP m
          rw [ha_eq]
          have hsp : Real.sqrt (m + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
          rw [mul_div_cancel₀ _ hsp]
      rw [heq]
      exact sum_le_hasSum (Finset.range (N - 1)) (fun k _ => sq_nonneg (d k)) hFF'
    have hH_bd : ∑ k ∈ Finset.Ico 1 N, (b k / Real.sqrt (k : ℝ)) ^ 2 ≤ R := by
      have hterm : ∑ k ∈ Finset.Ico 1 N, (b k / Real.sqrt (k : ℝ)) ^ 2 =
          ∑ k ∈ Finset.Ico 1 N, b k ^ 2 / (k : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [div_pow, Real.sq_sqrt hkpos]
      rw [hterm]
      -- Split `Ico 1 N = Icc 1 n ∪ Ico (n+1) N`
      have hsplit : Finset.Ico 1 N = Finset.Icc 1 n ∪ Finset.Ico (n + 1) N := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Ico (n + 1) N) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : ∑ k ∈ Finset.Ico (n + 1) N, b k ^ 2 / (k : ℝ) ≤
          (∑ k ∈ Finset.Ico (n + 1) N, b k ^ 2) / (n + 1 : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkn : (n + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hkn
      have htot : (∑ k ∈ Finset.Icc 1 n, b k ^ 2) + (∑ k ∈ Finset.Ico (n + 1) N, b k ^ 2) ≤ ‖H‖ ^ 2 := by
        rw [← Finset.sum_union hdisj, ← hsplit]
        exact sum_le_hasSum (Finset.Ico 1 N) (fun k _ => sq_nonneg (b k)) hHH
      have hrew_R : R = (‖H‖ ^ 2 - ∑ k ∈ Finset.Icc 1 n, b k ^ 2) / (n + 1 : ℝ) +
          ∑ k ∈ Finset.Icc 1 n, b k ^ 2 / (k : ℝ) := by
        unfold R
        rw [sub_div, Finset.sum_div]
        have : ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ) - 1 / (n + 1 : ℝ)) * b k ^ 2 =
            (∑ k ∈ Finset.Icc 1 n, b k ^ 2 / (k : ℝ)) -
            (∑ k ∈ Finset.Icc 1 n, b k ^ 2 / (n + 1 : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      rw [hrew_R]
      have hdiv_le : (∑ k ∈ Finset.Ico (n + 1) N, b k ^ 2) / (n + 1 : ℝ) ≤
          (‖H‖ ^ 2 - ∑ k ∈ Finset.Icc 1 n, b k ^ 2) / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact hcs.trans (mul_le_mul hF_bd hH_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have htend : Tendsto (fun N => (∑ k ∈ Finset.range N, a k * b k) ^ 2) atTop (nhds (⟪F, H⟫_ℝ ^ 2)) :=
    (hFH.tendsto_sum_nat).pow 2
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n + 1, hfin⟩)

/-! ### Exact Hermite Moments and Gram Kernel of Gaussian Mixtures -/

/-- Exact Hermite moment `∫ He_k(u) dN(d, t)` via the 2-term Stein recurrence. -/
def heMom : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, d, _ => d
  | k + 2, d, t => d * heMom (k + 1) d t + (k + 1 : ℝ) * (t - 1) * heMom k d t

/-- Stein's lemma on `N(d, t)`: `∫ (u - d) f(u) dN(d, t) = t * ∫ f'(u) dN(d, t)` for polynomials `f = He k`. -/
lemma stein_He_gaussianReal (d : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ u, (u - d) * He k u ∂(gaussianReal d t.toNNReal) =
      t * ∫ u, (k : ℝ) * (if k = 0 then 0 else He (k - 1) u) ∂(gaussianReal d t.toNNReal) := by
  have ht_ne : t.toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ ht.le, NNReal.coe_zero] at this; exact ht.ne' this
  rw [integral_gaussianReal_eq_integral_smul ht_ne, integral_gaussianReal_eq_integral_smul ht_ne]
  have hpdf_deriv (u : ℝ) : HasDerivAt (gaussianPDFReal d t.toNNReal)
      (-((u - d) / t) * gaussianPDFReal d t.toNNReal u) u := by
    unfold gaussianPDFReal
    rw [Real.coe_toNNReal _ ht.le]
    have h1 : HasDerivAt (fun x => -(x - d) ^ 2 / (2 * t)) (-((u - d) / t)) u := by
      have h := ((((hasDerivAt_id u).sub_const d).pow 2).neg).div_const (2 * t)
      exact h.congr_deriv (by simp only [id_eq]; field_simp [ht.ne']; ring)
    exact (h1.exp.const_mul _).congr_deriv (by ring)
  have hHe_deriv (u : ℝ) : HasDerivAt (He k) ((k : ℝ) * (if k = 0 then 0 else He (k - 1) u)) u := by
    cases k with
    | zero => simpa [He] using hasDerivAt_const u (1 : ℝ)
    | succ k' => simpa using He_deriv k' u
  have hd (u : ℝ) : HasDerivAt (fun x => He k x * gaussianPDFReal d t.toNNReal x)
      ((k : ℝ) * (if k = 0 then 0 else He (k - 1) u) * gaussianPDFReal d t.toNNReal u -
       ((u - d) / t) * He k u * gaussianPDFReal d t.toNNReal u) u :=
    ((hHe_deriv u).mul (hpdf_deriv u)).congr_deriv (by ring)
  -- Integrability and vanishing at `±∞` via change of variable `u = d + √t * z`
  have hint_g (g : ℝ → ℝ) (hg : Integrable g (gaussianReal d t.toNNReal)) :
      Integrable (fun u => g u * gaussianPDFReal d t.toNNReal u) volume := by
    rw [gaussianReal_of_var_ne_zero _ ht_ne,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Filter.Eventually.of_forall fun u => by simp [gaussianPDF_def])] at hg
    have heq : (fun u => (gaussianPDF d t.toNNReal u).toReal • g u) =
        fun u => g u * gaussianPDFReal d t.toNNReal u := by
      ext u; simp [gaussianPDF_def, smul_eq_mul, mul_comm,
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    exact heq ▸ hg
  have hHe_int (m : ℕ) : Integrable (He m) (gaussianReal d t.toNNReal) := by
    obtain ⟨C, _, hb⟩ := He_poly_bound m
    exact ((integrable_pow_abs_gaussianReal d t.toNNReal m).const_mul C).mono'
      (He_continuous m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hb u)
  have h1_int : Integrable (fun u => (k : ℝ) * (if k = 0 then 0 else He (k - 1) u) *
      gaussianPDFReal d t.toNNReal u) volume := by
    apply hint_g
    cases k with
    | zero => simp
    | succ k' => simpa using (hHe_int k').const_mul (k' + 1 : ℝ)
  have h2_int : Integrable (fun u => ((u - d) / t) * He k u * gaussianPDFReal d t.toNNReal u) volume := by
    apply hint_g
    obtain ⟨C, _, hb⟩ := He_poly_bound k
    have hdom := ((integrable_pow_abs_gaussianReal d t.toNNReal (k + 1)).const_mul (C * (1 + |d|) / t))
    refine hdom.mono' (by exact (((continuous_id.sub continuous_const).div_const t).mul (He_continuous k)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht]
    have hdu : |u - d| ≤ (1 + |d|) * (1 + |u|) := by
      have := abs_sub u d; nlinarith [abs_nonneg u, abs_nonneg d]
    calc |u - d| / t * |He k u| ≤ ((1 + |d|) * (1 + |u|)) / t * (C * (1 + |u|) ^ k) := by
          gcongr; exact hb u
      _ = C * (1 + |d|) / t * (1 + |u|) ^ (k + 1) := by rw [pow_succ']; ring
  have htend : Tendsto (fun u => He k u * gaussianPDFReal d t.toNNReal u) (cocompact ℝ) (nhds 0) := by
    obtain ⟨C, hC, hb⟩ := He_poly_bound k
    have hscale : Tendsto (fun u => (u - d) / Real.sqrt t) (cocompact ℝ) (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      have hsub_bot : Tendsto (fun u : ℝ => u - d) atBot atBot := by
        simpa [sub_eq_add_neg] using tendsto_id.atBot_add (tendsto_const_nhds (x := -d))
      have hsub_top : Tendsto (fun u : ℝ => u - d) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -d))
      refine tendsto_sup.mpr ⟨?_, ?_⟩
      · exact (hsub_bot.atBot_div_const (Real.sqrt_pos.mpr ht)).mono_right le_sup_left
      · exact (hsub_top.atTop_div_const (Real.sqrt_pos.mpr ht)).mono_right le_sup_right
    have hcore := ((tendsto_poly_stdPhi_cocompact k).comp hscale).const_mul
      (C * (1 + |d| + Real.sqrt t) ^ k / Real.sqrt t)
    simp only [mul_zero] at hcore
    refine squeeze_zero_norm (fun u => ?_) hcore
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    have hpdf : gaussianPDFReal d t.toNNReal u = stdPhi ((u - d) / Real.sqrt t) / Real.sqrt t := by
      unfold gaussianPDFReal stdPhi
      rw [Real.coe_toNNReal _ ht.le, Real.sqrt_mul (by positivity), mul_inv]
      have hexp : -(u - d) ^ 2 / (2 * t) = -((u - d) / Real.sqrt t) ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt ht.le]; ring
      rw [hexp]; ring
    rw [hpdf]
    have hu_bd : 1 + |u| ≤ (1 + |d| + Real.sqrt t) * (1 + |(u - d) / Real.sqrt t|) := by
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have htri : |u| ≤ |d| + Real.sqrt t * |(u - d) / Real.sqrt t| := by
        have heq_u : u = d + Real.sqrt t * ((u - d) / Real.sqrt t) := by field_simp [hs.ne']; ring
        calc |u| = |d + Real.sqrt t * ((u - d) / Real.sqrt t)| := by conv_lhs => rw [heq_u]
          _ ≤ |d| + |Real.sqrt t * ((u - d) / Real.sqrt t)| := abs_add_le _ _
          _ = |d| + Real.sqrt t * |(u - d) / Real.sqrt t| := by rw [abs_mul, abs_of_pos hs]
      nlinarith [abs_nonneg d, abs_nonneg ((u - d) / Real.sqrt t)]
    have hpow := pow_le_pow_left₀ (by positivity) hu_bd k
    rw [mul_pow] at hpow
    have hpdf_nn : 0 ≤ stdPhi ((u - d) / Real.sqrt t) / Real.sqrt t :=
      div_nonneg (stdPhi_pos _).le (Real.sqrt_pos.mpr ht).le
    calc |He k u| * (stdPhi ((u - d) / Real.sqrt t) / Real.sqrt t)
        ≤ C * (1 + |u|) ^ k * (stdPhi ((u - d) / Real.sqrt t) / Real.sqrt t) :=
          mul_le_mul_of_nonneg_right (hb u) hpdf_nn
      _ ≤ C * ((1 + |d| + Real.sqrt t) ^ k * (1 + |(u - d) / Real.sqrt t|) ^ k) *
            (stdPhi ((u - d) / Real.sqrt t) / Real.sqrt t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hpdf_nn
      _ = C * (1 + |d| + Real.sqrt t) ^ k / Real.sqrt t *
            ((1 + |(u - d) / Real.sqrt t|) ^ k * stdPhi ((u - d) / Real.sqrt t)) := by ring
  have hbot_le : atBot ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_left
  have htop_le : atTop ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_right
  have ht_bot := htend.mono_left hbot_le
  have ht_top := htend.mono_left htop_le
  have hzero := integral_of_hasDerivAt_of_tendsto hd (h1_int.sub h2_int) ht_bot ht_top
  rw [sub_self, integral_sub h1_int h2_int] at hzero
  have hrew1 : (fun u => gaussianPDFReal d t.toNNReal u • ((u - d) * He k u)) =
      fun u => t * (((u - d) / t) * He k u * gaussianPDFReal d t.toNNReal u) := by
    ext u; simp only [smul_eq_mul]; field_simp [ht.ne']
  have hrew2 : (fun u => gaussianPDFReal d t.toNNReal u • ((k : ℝ) * (if k = 0 then 0 else He (k - 1) u))) =
      fun u => (k : ℝ) * (if k = 0 then 0 else He (k - 1) u) * gaussianPDFReal d t.toNNReal u := by
    ext u; simp only [smul_eq_mul]; ring
  rw [hrew1, hrew2, integral_const_mul]
  congr 1
  linarith

lemma integral_He_gaussianReal (d : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ k : ℕ, ∫ u, He k u ∂(gaussianReal d t.toNNReal) = heMom k d t
  | 0 => by simp [He, heMom]
  | 1 => by simp [He, heMom, integral_id_gaussianReal]
  | k + 2 => by
    have hHe_int (m : ℕ) : Integrable (He m) (gaussianReal d t.toNNReal) := by
      obtain ⟨C, _, hb⟩ := He_poly_bound m
      exact ((integrable_pow_abs_gaussianReal d t.toNNReal m).const_mul C).mono'
        (He_continuous m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hb u)
    have huHe_int : Integrable (fun u => u * He (k + 1) u) (gaussianReal d t.toNNReal) := by
      obtain ⟨C, _, hb⟩ := He_poly_bound (k + 1)
      exact ((integrable_pow_abs_gaussianReal d t.toNNReal (k + 2)).const_mul C).mono'
        (continuous_id.mul (He_continuous (k + 1))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |u| * |He (k + 1) u| ≤ (1 + |u|) * (C * (1 + |u|) ^ (k + 1)) := by
                gcongr; linarith; exact hb u
            _ = C * (1 + |u|) ^ (k + 2) := by rw [pow_succ']; ring)
    have hstein := stein_He_gaussianReal d ht (k + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hstein
    have hsplit : (fun u => (u - d) * He (k + 1) u) =
        fun u => u * He (k + 1) u - d * He (k + 1) u := by ext u; ring
    rw [hsplit, integral_sub huHe_int ((hHe_int (k + 1)).const_mul d),
      integral_const_mul, integral_const_mul] at hstein
    have hrec : (fun u => He (k + 2) u) = fun u => u * He (k + 1) u - (k + 1 : ℝ) * He k u :=
      funext (He_succ_succ k)
    rw [hrec, integral_sub huHe_int ((hHe_int k).const_mul _), integral_const_mul]
    rw [integral_He_gaussianReal d ht (k + 1)] at hstein
    rw [integral_He_gaussianReal d ht k] at hstein ⊢
    simp only [heMom]
    push_cast at hstein ⊢
    linarith

/-- Closed-form `L²(stdGauss)` inner product kernel between two Gaussian densities divided by `stdPhi`. -/
noncomputable def gaussKernel (d1 t1 d2 t2 : ℝ) : ℝ :=
  Real.exp (((t2 - 1) * d1 ^ 2 + (t1 - 1) * d2 ^ 2 + 2 * d1 * d2) / (2 * (t1 + t2 - t1 * t2))) /
    Real.sqrt (t1 + t2 - t1 * t2)

lemma integral_gaussRatio_mul {d1 t1 d2 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hdet : 0 < t1 + t2 - t1 * t2) :
    ∫ u, (gaussianPDFReal d1 t1.toNNReal u / stdPhi u) *
         (gaussianPDFReal d2 t2.toNNReal u / stdPhi u) ∂stdGauss =
      gaussKernel d1 t1 d2 t2 := by
  rw [integral_stdGauss_eq_stdPhi]
  set D := t1 + t2 - t1 * t2
  have hD : 0 < D := hdet
  set w : ℝ := t1 * t2 / D
  have hw : 0 < w := div_pos (mul_pos ht1 ht2) hD
  have hw_ne : w.toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ hw.le, NNReal.coe_zero] at this; exact hw.ne' this
  set c : ℝ := (t2 * d1 + t1 * d2) / D
  have hident (u : ℝ) :
      (gaussianPDFReal d1 t1.toNNReal u / stdPhi u) *
        (gaussianPDFReal d2 t2.toNNReal u / stdPhi u) * stdPhi u =
      gaussKernel d1 t1 d2 t2 * gaussianPDFReal c w.toNNReal u := by
    have hsp : stdPhi u ≠ 0 := (stdPhi_pos u).ne'
    have hsimp : (gaussianPDFReal d1 t1.toNNReal u / stdPhi u) *
        (gaussianPDFReal d2 t2.toNNReal u / stdPhi u) * stdPhi u =
        gaussianPDFReal d1 t1.toNNReal u * gaussianPDFReal d2 t2.toNNReal u / stdPhi u := by
      field_simp [hsp]
    rw [hsimp]
    unfold gaussianPDFReal stdPhi gaussKernel
    rw [Real.coe_toNNReal _ ht1.le, Real.coe_toNNReal _ ht2.le, Real.coe_toNNReal _ hw.le]
    have hnorm :
        (Real.sqrt (2 * Real.pi * t1))⁻¹ * (Real.sqrt (2 * Real.pi * t2))⁻¹ /
          (Real.sqrt (2 * Real.pi))⁻¹ =
        (Real.sqrt D)⁻¹ * (Real.sqrt (2 * Real.pi * w))⁻¹ := by
      have hsq1 : Real.sqrt (2 * Real.pi * t1) = Real.sqrt (2 * Real.pi) * Real.sqrt t1 :=
        Real.sqrt_mul (by positivity) t1
      have hsq2 : Real.sqrt (2 * Real.pi * t2) = Real.sqrt (2 * Real.pi) * Real.sqrt t2 :=
        Real.sqrt_mul (by positivity) t2
      have hsqw : Real.sqrt (2 * Real.pi * w) =
          Real.sqrt (2 * Real.pi) * (Real.sqrt t1 * Real.sqrt t2 / Real.sqrt D) := by
        rw [Real.sqrt_mul (by positivity), show w = t1 * t2 / D from rfl,
          Real.sqrt_div (by positivity), Real.sqrt_mul ht1.le]
      rw [hsq1, hsq2, hsqw]
      have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs1 : Real.sqrt t1 ≠ 0 := (Real.sqrt_pos.mpr ht1).ne'
      have hs2 : Real.sqrt t2 ≠ 0 := (Real.sqrt_pos.mpr ht2).ne'
      have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      field_simp [h2pi, hs1, hs2, hsD]
    have hexp :
        (-(u - d1) ^ 2 / (2 * t1)) + (-(u - d2) ^ 2 / (2 * t2)) - (-u ^ 2 / 2) =
        ((t2 - 1) * d1 ^ 2 + (t1 - 1) * d2 ^ 2 + 2 * d1 * d2) / (2 * D) +
          (-(u - c) ^ 2 / (2 * w)) := by
      have hD' : t1 + t2 - t1 * t2 ≠ 0 := hD.ne'
      dsimp [c, w, D]
      field_simp [ht1.ne', ht2.ne', hD']
      ring
    have hexp_eq :
        Real.exp (-(u - d1) ^ 2 / (2 * t1)) * Real.exp (-(u - d2) ^ 2 / (2 * t2)) /
          Real.exp (-u ^ 2 / 2) =
        Real.exp (((t2 - 1) * d1 ^ 2 + (t1 - 1) * d2 ^ 2 + 2 * d1 * d2) / (2 * D)) *
          Real.exp (-(u - c) ^ 2 / (2 * w)) := by
      rw [← Real.exp_add, ← Real.exp_sub, hexp, Real.exp_add]
    calc (Real.sqrt (2 * Real.pi * t1))⁻¹ * Real.exp (-(u - d1) ^ 2 / (2 * t1)) *
          ((Real.sqrt (2 * Real.pi * t2))⁻¹ * Real.exp (-(u - d2) ^ 2 / (2 * t2))) /
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
        = ((Real.sqrt (2 * Real.pi * t1))⁻¹ * (Real.sqrt (2 * Real.pi * t2))⁻¹ /
            (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (-(u - d1) ^ 2 / (2 * t1)) * Real.exp (-(u - d2) ^ 2 / (2 * t2)) /
            Real.exp (-u ^ 2 / 2)) := by ring
      _ = ((Real.sqrt D)⁻¹ * (Real.sqrt (2 * Real.pi * w))⁻¹) *
          (Real.exp (((t2 - 1) * d1 ^ 2 + (t1 - 1) * d2 ^ 2 + 2 * d1 * d2) / (2 * D)) *
            Real.exp (-(u - c) ^ 2 / (2 * w))) := by rw [hnorm, hexp_eq]
      _ = Real.exp (((t2 - 1) * d1 ^ 2 + (t1 - 1) * d2 ^ 2 + 2 * d1 * d2) / (2 * D)) / Real.sqrt D *
          ((Real.sqrt (2 * Real.pi * w))⁻¹ * Real.exp (-(u - c) ^ 2 / (2 * w))) := by ring
  simp_rw [hident]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one c hw_ne, mul_one]

lemma memLp_gaussRatio {d t : ℝ} (ht : 0 < t) (ht2 : t < 2) :
    MemLp (fun u => gaussianPDFReal d t.toNNReal u / stdPhi u) 2 stdGauss := by
  have hdet : 0 < t + t - t * t := by nlinarith
  refine (memLp_two_iff_integrable_sq ?_).mpr ?_
  · have h1 : Continuous (gaussianPDFReal d t.toNNReal) := by unfold gaussianPDFReal; fun_prop
    have h2 : Continuous stdPhi := by unfold stdPhi; fun_prop
    exact (h1.div h2 (fun u => (stdPhi_pos u).ne')).aestronglyMeasurable
  · rw [integrable_stdGauss_iff_mul_stdPhi]
    set D := t + t - t * t
    set w : ℝ := t * t / D
    have hw : 0 < w := div_pos (mul_pos ht ht) hdet
    have hw_ne : w.toNNReal ≠ 0 := by
      intro h; have := congrArg NNReal.toReal h
      rw [Real.coe_toNNReal _ hw.le, NNReal.coe_zero] at this; exact hw.ne' this
    set c : ℝ := (t * d + t * d) / D
    have hident : (fun u => (gaussianPDFReal d t.toNNReal u / stdPhi u) ^ 2 * stdPhi u) =
        fun u => gaussKernel d t d t * gaussianPDFReal c w.toNNReal u := by
      ext u
      rw [pow_two]
      have hsp : stdPhi u ≠ 0 := (stdPhi_pos u).ne'
      have hsimp : (gaussianPDFReal d t.toNNReal u / stdPhi u) *
          (gaussianPDFReal d t.toNNReal u / stdPhi u) * stdPhi u =
          gaussianPDFReal d t.toNNReal u * gaussianPDFReal d t.toNNReal u / stdPhi u := by
        field_simp [hsp]
      rw [hsimp]
      unfold gaussianPDFReal stdPhi gaussKernel
      rw [Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ hw.le]
      have hnorm :
          (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (2 * Real.pi * t))⁻¹ /
            (Real.sqrt (2 * Real.pi))⁻¹ =
          (Real.sqrt D)⁻¹ * (Real.sqrt (2 * Real.pi * w))⁻¹ := by
        have hsq1 : Real.sqrt (2 * Real.pi * t) = Real.sqrt (2 * Real.pi) * Real.sqrt t :=
          Real.sqrt_mul (by positivity) t
        have hsqw : Real.sqrt (2 * Real.pi * w) =
            Real.sqrt (2 * Real.pi) * (Real.sqrt t * Real.sqrt t / Real.sqrt D) := by
          rw [Real.sqrt_mul (by positivity), show w = t * t / D from rfl,
            Real.sqrt_div (by positivity), Real.sqrt_mul ht.le]
        rw [hsq1, hsqw]
        have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hs1 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
        field_simp [h2pi, hs1, hsD]
      have hexp :
          (-(u - d) ^ 2 / (2 * t)) + (-(u - d) ^ 2 / (2 * t)) - (-u ^ 2 / 2) =
          ((t - 1) * d ^ 2 + (t - 1) * d ^ 2 + 2 * d * d) / (2 * D) +
            (-(u - c) ^ 2 / (2 * w)) := by
        have h2t : 2 - t ≠ 0 := by linarith
        have hD_eq : D = t * (2 - t) := by dsimp [D]; ring
        have hw_eq : w = t / (2 - t) := by dsimp [w]; rw [hD_eq]; field_simp [ht.ne', h2t]
        have hc_eq : c = 2 * d / (2 - t) := by dsimp [c]; rw [hD_eq]; field_simp [ht.ne', h2t]; ring
        rw [hD_eq, hw_eq, hc_eq]
        field_simp [ht.ne', h2t]; ring
      have hexp_eq :
          Real.exp (-(u - d) ^ 2 / (2 * t)) * Real.exp (-(u - d) ^ 2 / (2 * t)) /
            Real.exp (-u ^ 2 / 2) =
          Real.exp (((t - 1) * d ^ 2 + (t - 1) * d ^ 2 + 2 * d * d) / (2 * D)) *
            Real.exp (-(u - c) ^ 2 / (2 * w)) := by
        rw [← Real.exp_add, ← Real.exp_sub, hexp, Real.exp_add]
      calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(u - d) ^ 2 / (2 * t)) *
            ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(u - d) ^ 2 / (2 * t))) /
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
          = ((Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (2 * Real.pi * t))⁻¹ /
              (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-(u - d) ^ 2 / (2 * t)) * Real.exp (-(u - d) ^ 2 / (2 * t)) /
              Real.exp (-u ^ 2 / 2)) := by ring
        _ = ((Real.sqrt D)⁻¹ * (Real.sqrt (2 * Real.pi * w))⁻¹) *
            (Real.exp (((t - 1) * d ^ 2 + (t - 1) * d ^ 2 + 2 * d * d) / (2 * D)) *
              Real.exp (-(u - c) ^ 2 / (2 * w))) := by rw [hnorm, hexp_eq]
        _ = Real.exp (((t - 1) * d ^ 2 + (t - 1) * d ^ 2 + 2 * d * d) / (2 * D)) / Real.sqrt D *
            ((Real.sqrt (2 * Real.pi * w))⁻¹ * Real.exp (-(u - c) ^ 2 / (2 * w))) := by ring
    rw [hident]
    exact (integrable_gaussianPDFReal c w.toNNReal).const_mul _

/-! ### Share-Measure Call Payoff IBP and Derivative Energy Bound -/

noncomputable def sharePayoff (c s K u : ℝ) : ℝ :=
  max (1 - K * Real.exp (-(c + s * u))) 0

noncomputable def sharePayoffDeriv (c s K u : ℝ) : ℝ :=
  (Ioi ((Real.log K - c) / s)).indicator (fun x => s * K * Real.exp (-(c + s * x))) u

lemma memLp_sharePayoff' {c s K : ℝ} (hK : 0 < K) : MemLp (sharePayoff c s K) 2 stdGauss := by
  refine (memLp_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · unfold sharePayoff; fun_prop
  · unfold sharePayoff
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [mul_pos hK (Real.exp_pos (-(c + s * u)))]) zero_le_one

lemma memLp_sharePayoffDeriv {c s K : ℝ} (hs : 0 < s) (hK : 0 < K) :
    MemLp (sharePayoffDeriv c s K) 2 stdGauss := by
  refine (memLp_const s).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · unfold sharePayoffDeriv
    exact ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).neg))).aestronglyMeasurable).indicator
      measurableSet_Ioi
  · unfold sharePayoffDeriv
    by_cases hu : (Real.log K - c) / s < u
    · rw [Set.indicator_of_mem (show u ∈ Ioi ((Real.log K - c) / s) from hu),
        Real.norm_of_nonneg (by positivity)]
      have h1 : Real.log K < c + s * u := by
        have := (div_lt_iff₀ hs).mp hu; linarith
      have h2 : K * Real.exp (-(c + s * u)) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
        exact ((Real.log_lt_iff_lt_exp hK).mp h1).le
      calc s * K * Real.exp (-(c + s * u)) = s * (K * Real.exp (-(c + s * u))) := by ring
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
        _ = s := mul_one s
    · rw [Set.indicator_of_notMem (show u ∉ Ioi ((Real.log K - c) / s) from hu), norm_zero]
      exact hs.le

/-- Exact Gaussian IBP for the kinked share-measure call payoff `sharePayoff c s K`. -/
lemma sharePayoff_ibp_He {c s K : ℝ} (hs : 0 < s) (hK : 0 < K) (k : ℕ) :
    ∫ u, sharePayoff c s K u * He (k + 1) u ∂stdGauss =
      ∫ u, sharePayoffDeriv c s K u * He k u ∂stdGauss := by
  rw [integral_stdGauss_eq_stdPhi, integral_stdGauss_eq_stdPhi]
  set u0 := (Real.log K - c) / s
  have hzero_le : ∀ u ≤ u0, sharePayoff c s K u = 0 := by
    intro u hu
    unfold sharePayoff
    have h1 : c + s * u ≤ Real.log K := by
      have := (le_div_iff₀ hs).mp hu; linarith
    have h2 : 1 ≤ K * Real.exp (-(c + s * u)) := by
      rw [Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), one_mul]
      exact (Real.le_log_iff_exp_le hK).mp h1
    exact max_eq_right (sub_nonpos.mpr h2)
  have heq_gt : ∀ u, u0 < u → sharePayoff c s K u = 1 - K * Real.exp (-(c + s * u)) := by
    intro u hu
    unfold sharePayoff
    have h1 : Real.log K < c + s * u := by
      have := (div_lt_iff₀ hs).mp hu; linarith
    have h2 : K * Real.exp (-(c + s * u)) < 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
      exact (Real.log_lt_iff_lt_exp hK).mp h1
    exact max_eq_left (sub_nonneg.mpr h2.le)
  have hf_int : Integrable (fun u => sharePayoff c s K u * He (k + 1) u * stdPhi u) volume :=
    integrable_stdGauss_iff_mul_stdPhi.mp
      ((memLp_sharePayoff' hK).integrable_mul (memLp_He_stdGauss (k + 1)))
  have hf'_int : Integrable (fun u => sharePayoffDeriv c s K u * He k u * stdPhi u) volume :=
    integrable_stdGauss_iff_mul_stdPhi.mp
      ((memLp_sharePayoffDeriv hs hK).integrable_mul (memLp_He_stdGauss k))
  -- Both integrals vanish on `Iic u0`, so restrict to `Ioi u0`!
  have hL : ∫ u, sharePayoff c s K u * He (k + 1) u * stdPhi u =
      ∫ u in Ioi u0, (1 - K * Real.exp (-(c + s * u))) * He (k + 1) u * stdPhi u := by
    have h1 : (fun u => sharePayoff c s K u * He (k + 1) u * stdPhi u) =
        (Ioi u0).indicator (fun u => (1 - K * Real.exp (-(c + s * u))) * He (k + 1) u * stdPhi u) := by
      ext u; by_cases hu : u0 < u
      · rw [Set.indicator_of_mem (show u ∈ Ioi u0 from hu), heq_gt u hu]
      · push Not at hu
        rw [Set.indicator_of_notMem (show u ∉ Ioi u0 from not_lt.mpr hu), hzero_le u hu]; ring
    rw [h1, integral_indicator measurableSet_Ioi]
  have hR : ∫ u, sharePayoffDeriv c s K u * He k u * stdPhi u =
      ∫ u in Ioi u0, s * K * Real.exp (-(c + s * u)) * He k u * stdPhi u := by
    have h1 : (fun u => sharePayoffDeriv c s K u * He k u * stdPhi u) =
        (Ioi u0).indicator (fun u => s * K * Real.exp (-(c + s * u)) * He k u * stdPhi u) := by
      ext u; unfold sharePayoffDeriv
      by_cases hu : u0 < u
      · rw [Set.indicator_of_mem (show u ∈ Ioi u0 from hu),
          Set.indicator_of_mem (show u ∈ Ioi ((Real.log K - c) / s) from hu)]
      · rw [Set.indicator_of_notMem (show u ∉ Ioi u0 from hu),
          Set.indicator_of_notMem (show u ∉ Ioi ((Real.log K - c) / s) from hu)]; ring
    rw [h1, integral_indicator measurableSet_Ioi]
  rw [hL, hR]
  -- Apply improper FTC on `Ioi u0` to `G u = (1 - K * exp(-(c + s * u))) * (He k u * stdPhi u)`!
  let G : ℝ → ℝ := fun u => (1 - K * Real.exp (-(c + s * u))) * (He k u * stdPhi u)
  have hG_deriv : ∀ u ∈ Ici u0, HasDerivAt G
      (s * K * Real.exp (-(c + s * u)) * He k u * stdPhi u -
       (1 - K * Real.exp (-(c + s * u))) * He (k + 1) u * stdPhi u) u := by
    intro u _
    have h1 : HasDerivAt (fun x => -(c + s * x)) (-s) u := by
      have h := (((hasDerivAt_id u).const_mul s).const_add c).neg
      exact h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => 1 - K * Real.exp (-(c + s * x))) (s * K * Real.exp (-(c + s * u))) u := by
      exact ((h1.exp.const_mul K).const_sub 1).congr_deriv (by ring)
    exact (h2.mul (He_gauss_deriv k u)).congr_deriv (by ring)
  have hG_u0 : G u0 = 0 := by
    dsimp [G, u0]
    have h1 : c + s * ((Real.log K - c) / s) = Real.log K := by field_simp [hs.ne']; ring
    rw [h1, Real.exp_neg, Real.exp_log hK, mul_inv_cancel₀ hK.ne', sub_self, zero_mul]
  have hG_top : Tendsto G atTop (nhds 0) := by
    obtain ⟨C, hC, hb⟩ := He_poly_bound k
    have htop_le : atTop ≤ cocompact ℝ := by rw [cocompact_eq_atBot_atTop]; exact le_sup_right
    have hcore : Tendsto (fun u => C * ((1 + |u|) ^ k * stdPhi u)) atTop (nhds 0) := by
      simpa using ((tendsto_poly_stdPhi_cocompact k).mono_left htop_le).const_mul C
    refine squeeze_zero_norm' ?_ hcore
    filter_upwards [Filter.eventually_gt_atTop u0] with u hu
    dsimp [G]
    have h1 : Real.log K < c + s * u := by
      have := (div_lt_iff₀ hs).mp hu; linarith
    have h2 : K * Real.exp (-(c + s * u)) < 1 := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
      exact (Real.log_lt_iff_lt_exp hK).mp h1
    have hbd : |1 - K * Real.exp (-(c + s * u))| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr h2.le)]
      linarith [mul_pos hK (Real.exp_pos (-(c + s * u)))]
    rw [abs_mul, abs_mul, abs_of_pos (stdPhi_pos u)]
    calc |1 - K * Real.exp (-(c + s * u))| * (|He k u| * stdPhi u)
        ≤ 1 * (C * (1 + |u|) ^ k * stdPhi u) :=
          mul_le_mul hbd (mul_le_mul_of_nonneg_right (hb u) (stdPhi_pos u).le)
            (mul_nonneg (abs_nonneg _) (stdPhi_pos u).le) zero_le_one
      _ = C * ((1 + |u|) ^ k * stdPhi u) := by ring
  have hInt1 : IntegrableOn (fun u => s * K * Real.exp (-(c + s * u)) * He k u * stdPhi u) (Ioi u0) volume := by
    have h := hf'_int.integrableOn (s := Ioi u0)
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    dsimp only [sharePayoffDeriv]
    rw [Set.indicator_of_mem (show u ∈ Ioi ((Real.log K - c) / s) from hu)]
  have hInt2 : IntegrableOn (fun u => (1 - K * Real.exp (-(c + s * u))) * He (k + 1) u * stdPhi u) (Ioi u0) volume := by
    have h := hf_int.integrableOn (s := Ioi u0)
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    dsimp only
    rw [heq_gt u hu]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv (hInt1.sub hInt2) hG_top
  rw [hG_u0, sub_zero, integral_sub hInt1 hInt2] at hftc
  linarith

/-- Derivative energy bound: `‖sharePayoffDeriv c s K‖² ≤ s² * min 1 (1 / (2 * √(2π) * s))`. -/
lemma sharePayoffDeriv_norm_sq_le {c s K : ℝ} (hs : 0 < s) (hK : 0 < K) :
    ∫ u, (sharePayoffDeriv c s K u) ^ 2 ∂stdGauss ≤
      s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s)) := by
  rw [mul_min_of_nonneg _ _ (sq_nonneg s)]
  refine le_min ?_ ?_
  · rw [mul_one]
    have hbd : ∀ u, (sharePayoffDeriv c s K u) ^ 2 ≤ s ^ 2 := by
      intro u; unfold sharePayoffDeriv
      by_cases hu : (Real.log K - c) / s < u
      · rw [Set.indicator_of_mem (show u ∈ Ioi ((Real.log K - c) / s) from hu)]
        have h1 : Real.log K < c + s * u := by have := (div_lt_iff₀ hs).mp hu; linarith
        have h2 : K * Real.exp (-(c + s * u)) ≤ 1 := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
          exact ((Real.log_lt_iff_lt_exp hK).mp h1).le
        have h3 : s * K * Real.exp (-(c + s * u)) ≤ s := by nlinarith
        exact pow_le_pow_left₀ (by positivity) h3 2
      · rw [Set.indicator_of_notMem (show u ∉ Ioi ((Real.log K - c) / s) from hu), zero_pow (by norm_num)]
        exact sq_nonneg s
    calc ∫ u, (sharePayoffDeriv c s K u) ^ 2 ∂stdGauss
        ≤ ∫ _u, s ^ 2 ∂stdGauss :=
          integral_mono ((memLp_sharePayoffDeriv hs hK).integrable_sq) (integrable_const _) hbd
      _ = s ^ 2 := by simp
  · rw [integral_stdGauss_eq_stdPhi]
    have hphi_le (u : ℝ) : stdPhi u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      unfold stdPhi
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
    have hcomp : ∫ u, (sharePayoffDeriv c s K u) ^ 2 = s / 2 := by
      have heq : (fun u => (sharePayoffDeriv c s K u) ^ 2) =
          (Ioi ((Real.log K - c) / s)).indicator (fun u => s ^ 2 * (K * Real.exp (-(c + s * u))) ^ 2) := by
        ext u; unfold sharePayoffDeriv
        by_cases hu : (Real.log K - c) / s < u
        · rw [Set.indicator_of_mem (show u ∈ Ioi _ from hu), Set.indicator_of_mem (show u ∈ Ioi _ from hu)]; ring
        · rw [Set.indicator_of_notMem (show u ∉ Ioi _ from hu), Set.indicator_of_notMem (show u ∉ Ioi _ from hu)]; ring
      rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul]
      -- Substitute `y = c + s * u` (`du = dy / s`) to match `lemmas_10.integral_Ioi_K_exp_neg_sq`!
      have hsub1 : ∫ u in Ioi ((Real.log K - c) / s), (K * Real.exp (-(c + s * u))) ^ 2 =
          s⁻¹ * ∫ y in Ioi (Real.log K), (K * Real.exp (-y)) ^ 2 := by
        have h1 := MeasureTheory.integral_comp_mul_left_Ioi
          (fun z => (K * Real.exp (-(c + z))) ^ 2) ((Real.log K - c) / s) hs
        rw [mul_div_cancel₀ _ hs.ne', smul_eq_mul] at h1
        rw [h1]
        congr 1
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_add_left_eq_self
            (fun y => (Ioi (Real.log K)).indicator (fun w => (K * Real.exp (-w)) ^ 2) y) c]
        congr 1; ext z
        by_cases hz : Real.log K - c < z
        · have hz' : Real.log K < c + z := by linarith
          rw [Set.indicator_of_mem (show z ∈ Ioi (Real.log K - c) from hz),
            Set.indicator_of_mem (show c + z ∈ Ioi (Real.log K) from hz')]
        · have hz' : ¬ Real.log K < c + z := by linarith
          rw [Set.indicator_of_notMem (show z ∉ Ioi (Real.log K - c) from hz),
            Set.indicator_of_notMem (show c + z ∉ Ioi (Real.log K) from hz')]
      rw [hsub1, Energy.integral_Ioi_K_exp_neg_sq hK]
      field_simp [hs.ne']
    have hint_sq : Integrable (fun u => (sharePayoffDeriv c s K u) ^ 2) volume := by
      have heq : (fun u => (sharePayoffDeriv c s K u) ^ 2) =
          (Ioi ((Real.log K - c) / s)).indicator
            (fun u => (s ^ 2 * K ^ 2 * Real.exp (-2 * c)) * Real.exp (-(2 * s) * u)) := by
        ext u; unfold sharePayoffDeriv
        by_cases hu : (Real.log K - c) / s < u
        · rw [Set.indicator_of_mem (show u ∈ Ioi _ from hu), Set.indicator_of_mem (show u ∈ Ioi _ from hu)]
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, mul_assoc (s ^ 2 * K ^ 2), ← Real.exp_add]
          congr 2; push_cast; ring
        · rw [Set.indicator_of_notMem (show u ∉ Ioi _ from hu), Set.indicator_of_notMem (show u ∉ Ioi _ from hu)]; ring
      rw [heq, integrable_indicator_iff measurableSet_Ioi]
      exact (integrableOn_exp_mul_Ioi (by linarith : -(2 * s) < 0) _).const_mul _
    calc ∫ u, (sharePayoffDeriv c s K u) ^ 2 * stdPhi u
        ≤ ∫ u, (sharePayoffDeriv c s K u) ^ 2 * (Real.sqrt (2 * Real.pi))⁻¹ :=
          integral_mono
            (integrable_stdGauss_iff_mul_stdPhi.mp (memLp_sharePayoffDeriv hs hK).integrable_sq)
            (hint_sq.mul_const _)
            (fun u => mul_le_mul_of_nonneg_left (hphi_le u) (sq_nonneg _))
      _ = (∫ u, (sharePayoffDeriv c s K u) ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ := integral_mul_const _ _
      _ = (s / 2) * (Real.sqrt (2 * Real.pi))⁻¹ := by rw [hcomp]
      _ = s ^ 2 * (1 / (2 * Real.sqrt (2 * Real.pi) * s)) := by field_simp [hs.ne']

/-! ### Main Theorem: Exact Finite Gaussian-Mixture Hermite Upper Bound -/

/-- A signed Gaussian component `(w, m, v)` of a difference of two martingale laws. -/
structure GaussComp where
  w : ℝ
  m : ℝ
  v : ℝ

noncomputable def shareAtom (c s : ℝ) (g : GaussComp) : ℝ × ℝ × ℝ :=
  (g.w * Real.exp (g.m + g.v / 2), (g.m + g.v - c) / s, g.v / s ^ 2)

/-- Exact closed-form `L²(stdGauss)` Gram norm `chi` of the tilted density difference. -/
noncomputable def hermiteChi (atoms : List GaussComp) (c s : ℝ) : ℝ :=
  (atoms.map fun g1 =>
    let a1 := shareAtom c s g1
    (atoms.map fun g2 =>
      let a2 := shareAtom c s g2
      a1.1 * a2.1 * gaussKernel a1.2.1 a1.2.2 a2.2.1 a2.2.2).sum).sum

/-- Exact closed-form `k`-th unnormalized Hermite moment `∫ h He_k dγ`. -/
noncomputable def hermiteCoeff (atoms : List GaussComp) (c s : ℝ) (k : ℕ) : ℝ :=
  (atoms.map fun g =>
    let a := shareAtom c s g
    a.1 * heMom k a.2.1 a.2.2).sum

/-- Exact order-`n` Hermite weighted-Sobolev error functional (pure `exp`/`sqrt`, zero `erf`). -/
noncomputable def hermiteErr (atoms : List GaussComp) (c s : ℝ) (n : ℕ) : ℝ :=
  hermiteChi atoms c s / (n + 1 : ℝ) +
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ) - 1 / (n + 1 : ℝ)) *
      (hermiteCoeff atoms c s k) ^ 2 / (k.factorial : ℝ)

/-- Exact share-measure rescaling of a single Gaussian component's call price. -/
lemma callPrice_gaussian_eq_sharePayoff {m v c s K : ℝ} (hv : 0 < v) (hs : 0 < s) (hK : 0 < K) :
    callPrice (gaussianReal m v.toNNReal) 1 K =
      Real.exp (m + v / 2) *
        ∫ u, sharePayoff c s K u *
          (gaussianPDFReal ((m + v - c) / s) (v / s ^ 2).toNNReal u / stdPhi u) ∂stdGauss := by
  rw [integral_stdGauss_eq_stdPhi]
  have hsimp : (fun u => sharePayoff c s K u *
      (gaussianPDFReal ((m + v - c) / s) (v / s ^ 2).toNNReal u / stdPhi u) * stdPhi u) =
      fun u => sharePayoff c s K u * gaussianPDFReal ((m + v - c) / s) (v / s ^ 2).toNNReal u := by
    ext u; have hsp := (stdPhi_pos u).ne'; field_simp [hsp]
  rw [hsimp]
  have hv_ne : v.toNNReal ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ hv.le, NNReal.coe_zero] at this; exact hv.ne' this
  unfold callPrice
  rw [integral_gaussianReal_eq_integral_smul hv_ne]
  -- Change of variable `x = c + s * u` (`dx = s du`)!
  have hsub := Measure.integral_comp_mul_left
    (fun y => gaussianPDFReal m v.toNNReal (c + y) • max (1 * Real.exp (c + y) - K) 0) s
  have hsub2 := MeasureTheory.integral_add_left_eq_self (μ := volume)
    (fun x => gaussianPDFReal m v.toNNReal x • max (1 * Real.exp x - K) 0) c
  rw [← hsub2]
  have hscale : ∫ y, gaussianPDFReal m v.toNNReal (c + y) • max (1 * Real.exp (c + y) - K) 0 =
      s * ∫ u, gaussianPDFReal m v.toNNReal (c + s * u) • max (1 * Real.exp (c + s * u) - K) 0 := by
    rw [hsub, abs_of_pos (inv_pos.mpr hs), smul_eq_mul, mul_inv_cancel_left₀ hs.ne']
  rw [hscale, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul, one_mul, sharePayoff]
  -- Pointwise identity: `s * φ_{m,v}(c+su) * max(e^{c+su}-K, 0) = e^{m+v/2} * max(1-Ke^{-(c+su)}, 0) * φ_{d,t}(u)`
  have hmax : max (Real.exp (c + s * u) - K) 0 =
      Real.exp (c + s * u) * max (1 - K * Real.exp (-(c + s * u))) 0 := by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero, mul_sub, mul_one]
    congr 2
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hmax]
  have hpdf : s * gaussianPDFReal m v.toNNReal (c + s * u) * Real.exp (c + s * u) =
      Real.exp (m + v / 2) * gaussianPDFReal ((m + v - c) / s) (v / s ^ 2).toNNReal u := by
    unfold gaussianPDFReal
    have ht : 0 < v / s ^ 2 := div_pos hv (sq_pos_of_pos hs)
    rw [Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ ht.le]
    have hsq : Real.sqrt (2 * Real.pi * (v / s ^ 2)) = Real.sqrt (2 * Real.pi * v) / s := by
      rw [show 2 * Real.pi * (v / s ^ 2) = (2 * Real.pi * v) / s ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
    rw [hsq]
    have hexp : -(c + s * u - m) ^ 2 / (2 * v) + (c + s * u) =
        (m + v / 2) + (-(u - (m + v - c) / s) ^ 2 / (2 * (v / s ^ 2))) := by
      field_simp [hv.ne', hs.ne']; ring
    have hexp_eq : Real.exp (-(c + s * u - m) ^ 2 / (2 * v)) * Real.exp (c + s * u) =
        Real.exp (m + v / 2) * Real.exp (-(u - (m + v - c) / s) ^ 2 / (2 * (v / s ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add, hexp]
    have hrv : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc s * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(c + s * u - m) ^ 2 / (2 * v))) *
            Real.exp (c + s * u)
        = (s / Real.sqrt (2 * Real.pi * v)) *
            (Real.exp (-(c + s * u - m) ^ 2 / (2 * v)) * Real.exp (c + s * u)) := by
            field_simp [hrv]
      _ = (s / Real.sqrt (2 * Real.pi * v)) *
            (Real.exp (m + v / 2) * Real.exp (-(u - (m + v - c) / s) ^ 2 / (2 * (v / s ^ 2)))) := by
            rw [hexp_eq]
      _ = Real.exp (m + v / 2) *
            ((Real.sqrt (2 * Real.pi * v) / s)⁻¹ * Real.exp (-(u - (m + v - c) / s) ^ 2 / (2 * (v / s ^ 2)))) := by
            field_simp [hrv, hs.ne']
  calc s * (gaussianPDFReal m v.toNNReal (c + s * u) *
            (Real.exp (c + s * u) * max (1 - K * Real.exp (-(c + s * u))) 0))
      = (s * gaussianPDFReal m v.toNNReal (c + s * u) * Real.exp (c + s * u)) *
          max (1 - K * Real.exp (-(c + s * u))) 0 := by ring
    _ = (Real.exp (m + v / 2) * gaussianPDFReal ((m + v - c) / s) (v / s ^ 2).toNNReal u) *
          max (1 - K * Real.exp (-(c + s * u))) 0 := by rw [hpdf]
    _ = Real.exp (m + v / 2) *
          (max (1 - K * Real.exp (-(c + s * u))) 0 *
            gaussianPDFReal ((m + v - c) / s) (v / s ^ 2).toNNReal u) := by ring

/-- Master Hermite-projection weighted-Sobolev bound for ANY balanced list of Gaussian components. -/
theorem sup_call_diff_le_hermite (atoms : List GaussComp) {c s K : ℝ} (hs : 0 < s) (hK : 0 < K)
    (n : ℕ)
    (hvalid : ∀ g ∈ atoms, 0 < g.v ∧ g.v / s ^ 2 < 2)
    (hbal : (atoms.map fun g => g.w * Real.exp (g.m + g.v / 2)).sum = 0) :
    ((atoms.map fun g => g.w * callPrice (gaussianReal g.m g.v.toNNReal) 1 K).sum) ^ 2 ≤
      s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s)) * hermiteErr atoms c s n := by
  let atomFun (g : GaussComp) : ℝ → ℝ := fun u =>
    let a := shareAtom c s g
    a.1 * (gaussianPDFReal a.2.1 a.2.2.toNNReal u / stdPhi u)
  let hfun : ℝ → ℝ := fun u => (atoms.map fun g => atomFun g u).sum
  have hlist_mem : ∀ L : List GaussComp, (∀ g ∈ L, 0 < g.v ∧ g.v / s ^ 2 < 2) →
      MemLp (fun u => (L.map fun g => atomFun g u).sum) 2 stdGauss := by
    intro L
    induction L with
    | nil => intro _; simp [MemLp.zero]
    | cons g gs ih =>
      intro hL
      have hg := hL g List.mem_cons_self
      have h1 : MemLp (atomFun g) 2 stdGauss :=
        (memLp_gaussRatio (div_pos hg.1 (sq_pos_of_pos hs)) hg.2).const_mul _
      have h2 := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      exact h1.add h2
  have hh_mem : MemLp hfun 2 stdGauss := hlist_mem atoms hvalid
  let F : Lp ℝ 2 stdGauss := (memLp_sharePayoff' hK).toLp (sharePayoff c s K)
  let F' : Lp ℝ 2 stdGauss := (memLp_sharePayoffDeriv hs hK).toLp (sharePayoffDeriv c s K)
  let H : Lp ℝ 2 stdGauss := hh_mem.toLp hfun
  -- 1. Evaluate `⟪F, H⟫` = signed call price sum!
  have hFH_eq : ⟪F, H⟫_ℝ = (atoms.map fun g => g.w * callPrice (gaussianReal g.m g.v.toNNReal) 1 K).sum := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    have hae : (fun u => H u * F u) =ᵐ[stdGauss] fun u => hfun u * sharePayoff c s K u := by
      filter_upwards [hh_mem.coeFn_toLp, (memLp_sharePayoff' hK).coeFn_toLp] with u hu1 hu2
      rw [hu1, hu2]
    rw [integral_congr_ae hae]
    -- Expand `hfun` sum term by term
    have hsum : ∀ L : List GaussComp, (∀ g ∈ L, 0 < g.v ∧ g.v / s ^ 2 < 2) →
        ∫ u, (L.map fun g => atomFun g u).sum * sharePayoff c s K u ∂stdGauss =
        (L.map fun g => g.w * callPrice (gaussianReal g.m g.v.toNNReal) 1 K).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons g gs ih =>
        intro hL
        have hg := hL g List.mem_cons_self
        have hgs := fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have h1_mem : MemLp (atomFun g) 2 stdGauss :=
          (memLp_gaussRatio (div_pos hg.1 (sq_pos_of_pos hs)) hg.2).const_mul _
        have h2_mem : MemLp (fun u => (gs.map fun x => atomFun x u).sum) 2 stdGauss := hlist_mem gs hgs
        have hsp : (fun u => (atomFun g u + (gs.map fun x => atomFun x u).sum) * sharePayoff c s K u) =
            fun u => atomFun g u * sharePayoff c s K u +
                     (gs.map fun x => atomFun x u).sum * sharePayoff c s K u := by ext u; ring
        have hi1 : Integrable (fun u => atomFun g u * sharePayoff c s K u) stdGauss :=
          h1_mem.integrable_mul (memLp_sharePayoff' hK)
        have hi2 : Integrable (fun u => (gs.map fun x => atomFun x u).sum * sharePayoff c s K u) stdGauss :=
          h2_mem.integrable_mul (memLp_sharePayoff' hK)
        simp only [List.map_cons, List.sum_cons]
        rw [hsp, integral_add hi1 hi2, ih hgs]
        congr 1
        rw [callPrice_gaussian_eq_sharePayoff hg.1 hs hK]
        simp only [atomFun, shareAtom]
        have heq : (fun u => g.w * Real.exp (g.m + g.v / 2) *
            (gaussianPDFReal ((g.m + g.v - c) / s) (g.v / s ^ 2).toNNReal u / stdPhi u) *
            sharePayoff c s K u) =
            fun u => (g.w * Real.exp (g.m + g.v / 2)) *
              (sharePayoff c s K u * (gaussianPDFReal ((g.m + g.v - c) / s) (g.v / s ^ 2).toNNReal u / stdPhi u)) := by
          ext u; ring
        rw [heq, integral_const_mul]; ring
    exact hsum atoms hvalid
  -- 2. Evaluate `⟪H, heBasisVec k⟫` = `hermiteCoeff atoms c s k / √(k!)`
  have hHk_eq (k : ℕ) : ⟪H, heBasisVec k⟫_ℝ = hermiteCoeff atoms c s k / Real.sqrt (k.factorial : ℝ) := by
    unfold heBasisVec
    rw [inner_smul_right, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    have hae : (fun u => (memLp_He_stdGauss k).toLp (He k) u * H u) =ᵐ[stdGauss]
        fun u => hfun u * He k u := by
      filter_upwards [(memLp_He_stdGauss k).coeFn_toLp, hh_mem.coeFn_toLp] with u hu1 hu2
      rw [hu1, hu2, mul_comm]
    rw [integral_congr_ae hae, div_eq_inv_mul]
    congr 1
    have hsum : ∀ L : List GaussComp, (∀ g ∈ L, 0 < g.v ∧ g.v / s ^ 2 < 2) →
        ∫ u, (L.map fun g => atomFun g u).sum * He k u ∂stdGauss = hermiteCoeff L c s k := by
      intro L; induction L with
      | nil => intro _; simp [hermiteCoeff]
      | cons g gs ih =>
        intro hL
        have hg := hL g List.mem_cons_self
        have hgs := fun x hx => hL x (List.mem_cons_of_mem _ hx)
        have h1_mem : MemLp (atomFun g) 2 stdGauss :=
          (memLp_gaussRatio (div_pos hg.1 (sq_pos_of_pos hs)) hg.2).const_mul _
        have h2_mem : MemLp (fun u => (gs.map fun x => atomFun x u).sum) 2 stdGauss := hlist_mem gs hgs
        have hsp : (fun u => (atomFun g u + (gs.map fun x => atomFun x u).sum) * He k u) =
            fun u => atomFun g u * He k u + (gs.map fun x => atomFun x u).sum * He k u := by ext u; ring
        have hi1 : Integrable (fun u => atomFun g u * He k u) stdGauss :=
          h1_mem.integrable_mul (memLp_He_stdGauss k)
        have hi2 : Integrable (fun u => (gs.map fun x => atomFun x u).sum * He k u) stdGauss :=
          h2_mem.integrable_mul (memLp_He_stdGauss k)
        simp only [List.map_cons, List.sum_cons, hermiteCoeff]
        rw [hsp, integral_add hi1 hi2, ih hgs]
        congr 1
        simp only [atomFun, shareAtom]
        have ht : 0 < g.v / s ^ 2 := div_pos hg.1 (sq_pos_of_pos hs)
        have ht_ne : (g.v / s ^ 2).toNNReal ≠ 0 := by
          intro h; have := congrArg NNReal.toReal h
          rw [Real.coe_toNNReal _ ht.le, NNReal.coe_zero] at this; exact ht.ne' this
        rw [integral_stdGauss_eq_stdPhi]
        have heq : (fun u => g.w * Real.exp (g.m + g.v / 2) *
            (gaussianPDFReal ((g.m + g.v - c) / s) (g.v / s ^ 2).toNNReal u / stdPhi u) *
            He k u * stdPhi u) =
            fun u => (g.w * Real.exp (g.m + g.v / 2)) *
              (gaussianPDFReal ((g.m + g.v - c) / s) (g.v / s ^ 2).toNNReal u • He k u) := by
          ext u; have hsp := (stdPhi_pos u).ne'; simp only [smul_eq_mul]; field_simp [hsp]
        rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul ht_ne,
          integral_He_gaussianReal _ ht k]
    exact hsum atoms hvalid
  -- 3. `⟪H, heBasisVec 0⟫ = 0` from balance `hbal`
  have hH0 : ⟪H, heBasisVec 0⟫_ℝ = 0 := by
    rw [hHk_eq 0]; simp [hermiteCoeff, shareAtom, heMom, hbal]
  -- 4. Evaluate `‖H‖² = hermiteChi atoms c s`
  have hHnorm : ‖H‖ ^ 2 = hermiteChi atoms c s := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    have hae : (fun u => H u * H u) =ᵐ[stdGauss] fun u => hfun u * hfun u := by
      filter_upwards [hh_mem.coeFn_toLp] with u hu; rw [hu]
    rw [integral_congr_ae hae]
    have hbilin : ∀ L1 L2 : List GaussComp,
        (∀ g ∈ L1, 0 < g.v ∧ g.v / s ^ 2 < 2) →
        (∀ g ∈ L2, 0 < g.v ∧ g.v / s ^ 2 < 2) →
        ∫ u, (L1.map fun g => atomFun g u).sum * (L2.map fun g => atomFun g u).sum ∂stdGauss =
        (L1.map fun g1 =>
          let a1 := shareAtom c s g1
          (L2.map fun g2 =>
            let a2 := shareAtom c s g2
            a1.1 * a2.1 * gaussKernel a1.2.1 a1.2.2 a2.2.1 a2.2.2).sum).sum := by
      intro L1; induction L1 with
      | nil => intro _ _ _; simp
      | cons g1 gs1 ih1 =>
        intro L2 hL1 hL2
        have hg1 := hL1 g1 List.mem_cons_self
        have hgs1 := fun x hx => hL1 x (List.mem_cons_of_mem _ hx)
        have h1_mem : MemLp (atomFun g1) 2 stdGauss :=
          (memLp_gaussRatio (div_pos hg1.1 (sq_pos_of_pos hs)) hg1.2).const_mul _
        have h2_mem : MemLp (fun u => (gs1.map fun x => atomFun x u).sum) 2 stdGauss := hlist_mem gs1 hgs1
        have hL2_mem : MemLp (fun u => (L2.map fun x => atomFun x u).sum) 2 stdGauss := hlist_mem L2 hL2
        have hsp : (fun u => (atomFun g1 u + (gs1.map fun x => atomFun x u).sum) *
            (L2.map fun x => atomFun x u).sum) =
            fun u => atomFun g1 u * (L2.map fun x => atomFun x u).sum +
                     (gs1.map fun x => atomFun x u).sum * (L2.map fun x => atomFun x u).sum := by
          ext u; ring
        have hi1 : Integrable (fun u => atomFun g1 u * (L2.map fun x => atomFun x u).sum) stdGauss :=
          h1_mem.integrable_mul hL2_mem
        have hi2 : Integrable (fun u => (gs1.map fun x => atomFun x u).sum *
            (L2.map fun x => atomFun x u).sum) stdGauss := h2_mem.integrable_mul hL2_mem
        simp only [List.map_cons, List.sum_cons]
        rw [hsp, integral_add hi1 hi2, ih1 L2 hgs1 hL2]
        congr 1
        -- Induct on `L2`
        clear ih1 h2_mem hL2_mem hgs1 hsp hi1 hi2
        induction L2 with
        | nil => simp
        | cons g2 gs2 ih2 =>
          have hg2 := hL2 g2 List.mem_cons_self
          have hgs2 := fun x hx => hL2 x (List.mem_cons_of_mem _ hx)
          have h2a : MemLp (atomFun g2) 2 stdGauss :=
            (memLp_gaussRatio (div_pos hg2.1 (sq_pos_of_pos hs)) hg2.2).const_mul _
          have h2b : MemLp (fun u => (gs2.map fun x => atomFun x u).sum) 2 stdGauss := hlist_mem gs2 hgs2
          have hsp2 : (fun u => atomFun g1 u * (atomFun g2 u + (gs2.map fun x => atomFun x u).sum)) =
              fun u => atomFun g1 u * atomFun g2 u + atomFun g1 u * (gs2.map fun x => atomFun x u).sum := by
            ext u; ring
          have hi1 : Integrable (fun u => atomFun g1 u * atomFun g2 u) stdGauss := h1_mem.integrable_mul h2a
          have hi2 : Integrable (fun u => atomFun g1 u * (gs2.map fun x => atomFun x u).sum) stdGauss :=
            h1_mem.integrable_mul h2b
          simp only [List.map_cons, List.sum_cons]
          rw [hsp2, integral_add hi1 hi2, ih2 hgs2]
          congr 1
          simp only [atomFun]
          set a1 := shareAtom c s g1
          set a2 := shareAtom c s g2
          have ht1 : 0 < a1.2.2 := div_pos hg1.1 (sq_pos_of_pos hs)
          have ht2 : 0 < a2.2.2 := div_pos hg2.1 (sq_pos_of_pos hs)
          have hdet : 0 < a1.2.2 + a2.2.2 - a1.2.2 * a2.2.2 := by
            have h12 : a1.2.2 < 2 := hg1.2
            have h22 : a2.2.2 < 2 := hg2.2
            nlinarith
          have heq : (fun u => (a1.1 * (gaussianPDFReal a1.2.1 a1.2.2.toNNReal u / stdPhi u)) *
              (a2.1 * (gaussianPDFReal a2.2.1 a2.2.2.toNNReal u / stdPhi u))) =
              fun u => (a1.1 * a2.1) * ((gaussianPDFReal a1.2.1 a1.2.2.toNNReal u / stdPhi u) *
                (gaussianPDFReal a2.2.1 a2.2.2.toNNReal u / stdPhi u)) := by ext u; ring
          rw [heq, integral_const_mul, integral_gaussRatio_mul ht1 ht2 hdet]
    exact hbilin atoms atoms hvalid hvalid
  -- 5. Verify IBP `⟪F, heBasisVec (k+1)⟫ = ⟪F', heBasisVec k⟫ / √(k+1)`
  have hIBP (k : ℕ) : ⟪F, heBasisVec (k + 1)⟫_ℝ = ⟪F', heBasisVec k⟫_ℝ / Real.sqrt (k + 1 : ℝ) := by
    unfold heBasisVec
    rw [inner_smul_right, inner_smul_right, L2.inner_def, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    have hae1 : (fun u => (memLp_He_stdGauss (k + 1)).toLp (He (k + 1)) u * F u) =ᵐ[stdGauss]
        fun u => sharePayoff c s K u * He (k + 1) u := by
      filter_upwards [(memLp_He_stdGauss (k + 1)).coeFn_toLp, (memLp_sharePayoff' hK).coeFn_toLp] with u h1 h2
      rw [h1, h2, mul_comm]
    have hae2 : (fun u => (memLp_He_stdGauss k).toLp (He k) u * F' u) =ᵐ[stdGauss]
        fun u => sharePayoffDeriv c s K u * He k u := by
      filter_upwards [(memLp_He_stdGauss k).coeFn_toLp, (memLp_sharePayoffDeriv hs hK).coeFn_toLp] with u h1 h2
      rw [h1, h2, mul_comm]
    rw [integral_congr_ae hae1, integral_congr_ae hae2, sharePayoff_ibp_He hs hK k]
    have hfac : Real.sqrt ((k + 1).factorial : ℝ) = Real.sqrt (k + 1 : ℝ) * Real.sqrt (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity)]
    rw [hfac]
    have h1 : Real.sqrt (k + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))).ne'
    field_simp [h1, h2]
  -- 6. Bound `‖F'‖²`
  have hF'_norm : ‖F'‖ ^ 2 ≤ s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s)) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    have hae : (fun u => F' u * F' u) =ᵐ[stdGauss] fun u => (sharePayoffDeriv c s K u) ^ 2 := by
      filter_upwards [(memLp_sharePayoffDeriv hs hK).coeFn_toLp] with u hu; rw [hu, pow_two]
    rw [integral_congr_ae hae]
    exact sharePayoffDeriv_norm_sq_le hs hK
  -- 7. Apply `hermite_sobolev_bound`!
  have hsob := hermite_sobolev_bound F F' H n hH0 hIBP
  rw [hFH_eq, hHnorm] at hsob
  have herr_eq :
      hermiteChi atoms c s / (n + 1 : ℝ) +
        ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ) - 1 / (n + 1 : ℝ)) * ⟪H, heBasisVec k⟫_ℝ ^ 2 =
      hermiteErr atoms c s n := by
    unfold hermiteErr
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hHk_eq k, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [herr_eq] at hsob
  have herr_nn : 0 ≤ hermiteErr atoms c s n := by
    rw [← herr_eq]
    have hchi_nn : 0 ≤ hermiteChi atoms c s := by rw [← hHnorm]; exact sq_nonneg _
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ) - 1 / (n + 1 : ℝ)) * ⟪H, heBasisVec k⟫_ℝ ^ 2 := by
      refine Finset.sum_nonneg fun k hk => mul_nonneg ?_ (sq_nonneg _)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have : 1 / (n + 1 : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    positivity
  exact hsob.trans (mul_le_mul_of_nonneg_right hF'_norm herr_nn)

end FourMomentOptionPricing.HermiteBound
