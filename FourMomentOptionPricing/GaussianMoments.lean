/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
set_option maxHeartbeats 1000000
namespace FourMomentOptionPricing
lemma integrable_pow_sub_gaussianReal (m : ℝ) (s : NNReal) (c : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => (x - c) ^ n) (gaussianReal m s) := by
  have h1 : MemLp (fun x : ℝ => x - c) (n : NNReal) (gaussianReal m s) :=
    (memLp_id_gaussianReal (μ := m) (v := s) n).sub (memLp_const c)
  have h2 : Integrable (fun x : ℝ => ‖x - c‖ ^ n) (gaussianReal m s) := by
    cases n with
    | zero => simp
    | succ k => simpa using h1.integrable_norm_pow (by positivity)
  refine Integrable.mono' h2 (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp [norm_pow]

/-- Raw moments of `gaussianReal d s` of orders one to four. -/
lemma integral_pow_gaussianReal (d : ℝ) (s : NNReal) :
    (∫ x, x ∂(gaussianReal d s) = d) ∧
    (∫ x, x ^ 2 ∂(gaussianReal d s) = d ^ 2 + s) ∧
    (∫ x, x ^ 3 ∂(gaussianReal d s) = d ^ 3 + 3 * d * s) ∧
    (∫ x, x ^ 4 ∂(gaussianReal d s) = d ^ 4 + 6 * d ^ 2 * s + 3 * (s : ℝ) ^ 2) := by
  set σ : ℝ := (s : ℝ) with hσ
  set E : ℝ → ℝ := fun t => Real.exp (d * t + σ * t ^ 2 / 2) with hE
  have hmgf : mgf (fun x : ℝ => x) (gaussianReal d s) = E := mgf_fun_id_gaussianReal
  have hG : ∀ t : ℝ, HasDerivAt (fun t => d + σ * t) σ t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul σ).const_add d
  have hE' : ∀ t, HasDerivAt E ((d + σ * t) * E t) t := fun t => by
    have h : HasDerivAt (fun t => d * t + σ * t ^ 2 / 2) (d + σ * t) t :=
      (((hasDerivAt_id' t).const_mul d).add
        (((hasDerivAt_pow 2 t).const_mul σ).div_const 2)).congr_deriv
        (by simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring)
    convert h.exp using 1
    simp only [hE]; ring
  -- one differentiation step for `P * E` with `P' + P * (d + σ t)`
  have step : ∀ (P P' : ℝ → ℝ), (∀ t, HasDerivAt P (P' t) t) →
      deriv (fun t => P t * E t) = fun t => (P' t + P t * (d + σ * t)) * E t :=
    fun P P' hP => funext fun t => by
      rw [show (fun t => P t * E t) = P * E from rfl, ((hP t).mul (hE' t)).deriv]; ring
  have hP2 : ∀ t, HasDerivAt (fun t => (d + σ * t) ^ 2 + σ) (2 * (d + σ * t) * σ) t :=
    fun t => by simpa using ((hG t).pow 2).add_const σ
  have hP3 : ∀ t, HasDerivAt (fun t => (d + σ * t) ^ 3 + 3 * σ * (d + σ * t))
      (3 * (d + σ * t) ^ 2 * σ + 3 * σ * σ) t := fun t =>
    (((hG t).pow 3).add ((hG t).const_mul (3 * σ))).congr_deriv
      (by simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl])
  have e1 : deriv E = fun t => (d + σ * t) * E t := funext fun t => (hE' t).deriv
  have e2 : deriv (fun t => (d + σ * t) * E t) = fun t => ((d + σ * t) ^ 2 + σ) * E t := by
    rw [step _ _ hG]; funext t; ring
  have e3 : deriv (fun t => ((d + σ * t) ^ 2 + σ) * E t) =
      fun t => ((d + σ * t) ^ 3 + 3 * σ * (d + σ * t)) * E t := by
    rw [step _ _ hP2]; funext t; ring
  have e4 : deriv (fun t => ((d + σ * t) ^ 3 + 3 * σ * (d + σ * t)) * E t) =
      fun t => ((d + σ * t) ^ 4 + 6 * σ * (d + σ * t) ^ 2 + 3 * σ ^ 2) * E t := by
    rw [step _ _ hP3]; funext t; ring
  have hmom : ∀ n : ℕ, ∫ x, x ^ n ∂(gaussianReal d s) = iteratedDeriv n E 0 := by
    intro n
    have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal d s) (by simp) n
    simp only [Pi.pow_apply] at h
    rw [← hmgf, h]
  have hE0 : E 0 = 1 := by simp [hE]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [hmom, iteratedDeriv_succ, iteratedDeriv_one, e1, e2]
    simp only [hE0, mul_zero, add_zero, mul_one] <;> ring
  · rw [hmom, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e1, e2, e3]
    simp only [hE0, mul_zero, add_zero, mul_one] <;> ring
  · rw [hmom, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      e1, e2, e3, e4]
    simp only [hE0, mul_zero, add_zero, mul_one] <;> ring

lemma integral_sub_pow_eq (m c : ℝ) (s : NNReal) (n : ℕ) :
    ∫ x, (x - c) ^ n ∂(gaussianReal m s) = ∫ y, y ^ n ∂(gaussianReal (m - c) s) := by
  rw [← gaussianReal_map_sub_const c, integral_map (by fun_prop) (by fun_prop)]

/-- Shifted moments of `gaussianReal m s` about `c`, with `d = m - c`. -/
theorem integral_sub_pow_gaussianReal (m c : ℝ) (s : NNReal) :
    (∫ x, (x - c) ∂(gaussianReal m s) = m - c) ∧
    (∫ x, (x - c) ^ 2 ∂(gaussianReal m s) = (m - c) ^ 2 + s) ∧
    (∫ x, (x - c) ^ 3 ∂(gaussianReal m s) = (m - c) ^ 3 + 3 * (m - c) * s) ∧
    (∫ x, (x - c) ^ 4 ∂(gaussianReal m s) =
      (m - c) ^ 4 + 6 * (m - c) ^ 2 * s + 3 * (s : ℝ) ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := integral_pow_gaussianReal (m - c) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := integral_sub_pow_eq m c s 1
    simp only [pow_one] at h
    rw [h, h1]
  · exact (integral_sub_pow_eq m c s 2).trans h2
  · exact (integral_sub_pow_eq m c s 3).trans h3
  · exact (integral_sub_pow_eq m c s 4).trans h4

lemma integrable_self_gaussianReal (m : ℝ) (s : NNReal) :
    Integrable (fun x : ℝ => x) (gaussianReal m s) := by
  simpa using integrable_pow_sub_gaussianReal m s 0 1

/-! ### Weighted mixtures -/

section Mixture
variable {f : ℝ → ℝ} {μ₁ μ₂ μ₃ : Measure ℝ} {w₁ w₂ w₃ : ℝ}

lemma integrable_mix2 (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) :
    Integrable f (ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂) :=
  (h₁.smul_measure ENNReal.ofReal_ne_top).add_measure (h₂.smul_measure ENNReal.ofReal_ne_top)

lemma integral_mix2 (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (h₁ : Integrable f μ₁)
    (h₂ : Integrable f μ₂) :
    ∫ x, f x ∂(ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂) =
      w₁ * ∫ x, f x ∂μ₁ + w₂ * ∫ x, f x ∂μ₂ := by
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
      (h₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂, smul_eq_mul, smul_eq_mul]

lemma integrable_mix3 (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) (h₃ : Integrable f μ₃) :
    Integrable f (ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂ + ENNReal.ofReal w₃ • μ₃) :=
  (integrable_mix2 h₁ h₂).add_measure (h₃.smul_measure ENNReal.ofReal_ne_top)

lemma integral_mix3 (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (h₁ : Integrable f μ₁)
    (h₂ : Integrable f μ₂) (h₃ : Integrable f μ₃) :
    ∫ x, f x ∂(ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂ + ENNReal.ofReal w₃ • μ₃) =
      w₁ * ∫ x, f x ∂μ₁ + w₂ * ∫ x, f x ∂μ₂ + w₃ * ∫ x, f x ∂μ₃ := by
  rw [integral_add_measure (integrable_mix2 h₁ h₂) (h₃.smul_measure ENNReal.ofReal_ne_top),
    integral_mix2 hw₁ hw₂ h₁ h₂, integral_smul_measure, ENNReal.toReal_ofReal hw₃, smul_eq_mul]

end Mixture

/-! ### Three-regime multi-scale mixture (`x = -J`, `u = v η`) -/
end FourMomentOptionPricing
