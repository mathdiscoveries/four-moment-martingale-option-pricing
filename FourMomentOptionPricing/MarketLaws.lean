/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.CallAxioms
public import FourMomentOptionPricing.MomentBands

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace FourMomentOptionPricing
lemma integrable_exp_gaussianReal (m : ℝ) (v : NNReal) :
    Integrable (fun x => Real.exp x) (gaussianReal m v) := by
  simpa using integrable_exp_mul_gaussianReal (μ := m) (v := v) 1

lemma integral_exp_gaussianReal (m : ℝ) (v : NNReal) :
    ∫ x, Real.exp x ∂(gaussianReal m v) = Real.exp (m + (v : ℝ) / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) 1
  simpa [mgf] using h

lemma bsMeasure_isMartingaleLaw (v : NNReal) : IsMartingaleLaw (bsMeasure v) where
  prob := inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))
  integrable_exp := integrable_exp_gaussianReal _ _
  integral_exp := by
    unfold bsMeasure
    rw [integral_exp_gaussianReal]
    have h : -(v : ℝ) / 2 + (v : ℝ) / 2 = 0 := by ring
    rw [h, Real.exp_zero]

lemma isProbabilityMeasure_add_smul {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) :
    IsProbabilityMeasure (ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂) := by
  refine ⟨?_⟩
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hw₁ hw₂, hsum, ENNReal.ofReal_one]

lemma isProbabilityMeasure_add3_smul {μ₁ μ₂ μ₃ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂ + ENNReal.ofReal w₃ • μ₃) := by
  refine ⟨?_⟩
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hw₁ hw₂, ← ENNReal.ofReal_add (add_nonneg hw₁ hw₂) hw₃, hsum,
    ENNReal.ofReal_one]

lemma integrable_add_smul {f : ℝ → ℝ} {μ₁ μ₂ : Measure ℝ} {w₁ w₂ : ℝ}
    (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) :
    Integrable f (ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂) :=
  (h₁.smul_measure ENNReal.ofReal_ne_top).add_measure (h₂.smul_measure ENNReal.ofReal_ne_top)

lemma integral_add_smul {f : ℝ → ℝ} {μ₁ μ₂ : Measure ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) :
    ∫ x, f x ∂(ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂) =
      w₁ * ∫ x, f x ∂μ₁ + w₂ * ∫ x, f x ∂μ₂ := by
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
        (h₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂, smul_eq_mul, smul_eq_mul]

lemma integrable_add3_smul {f : ℝ → ℝ} {μ₁ μ₂ μ₃ : Measure ℝ} {w₁ w₂ w₃ : ℝ}
    (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) (h₃ : Integrable f μ₃) :
    Integrable f (ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂ + ENNReal.ofReal w₃ • μ₃) :=
  (integrable_add_smul h₁ h₂).add_measure (h₃.smul_measure ENNReal.ofReal_ne_top)

lemma integral_add3_smul {f : ℝ → ℝ} {μ₁ μ₂ μ₃ : Measure ℝ} {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) (h₃ : Integrable f μ₃) :
    ∫ x, f x ∂(ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂ + ENNReal.ofReal w₃ • μ₃) =
      w₁ * ∫ x, f x ∂μ₁ + w₂ * ∫ x, f x ∂μ₂ + w₃ * ∫ x, f x ∂μ₃ := by
  rw [integral_add_measure (integrable_add_smul h₁ h₂) (h₃.smul_measure ENNReal.ofReal_ne_top),
      integral_add_smul hw₁ hw₂ h₁ h₂, integral_smul_measure,
      ENNReal.toReal_ofReal hw₃, smul_eq_mul]

lemma mix_isMartingaleLaw {μ₁ μ₂ : Measure ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1)
    (h₁ : IsMartingaleLaw μ₁) (h₂ : IsMartingaleLaw μ₂) :
    IsMartingaleLaw (ENNReal.ofReal w₁ • μ₁ + ENNReal.ofReal w₂ • μ₂) where
  prob :=
    have := h₁.prob
    have := h₂.prob
    isProbabilityMeasure_add_smul hw₁ hw₂ hsum
  integrable_exp := integrable_add_smul h₁.integrable_exp h₂.integrable_exp
  integral_exp := by
    rw [integral_add_smul hw₁ hw₂ h₁.integrable_exp h₂.integrable_exp,
      h₁.integral_exp, h₂.integral_exp]
    linarith

lemma svMeasure_isMartingaleLaw (v η : ℝ) : IsMartingaleLaw (svMeasure v η) :=
  mix_isMartingaleLaw (by norm_num) (by norm_num) (by norm_num)
    (bsMeasure_isMartingaleLaw _) (bsMeasure_isMartingaleLaw _)

lemma jumpMeasure_isMartingaleLaw {v0 p J : ℝ} (hv0 : 0 ≤ v0) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsMartingaleLaw (jumpMeasure v0 p J) where
  prob := isProbabilityMeasure_add_smul (by linarith) hp0 (by ring)
  integrable_exp := integrable_add_smul (integrable_exp_gaussianReal _ _)
    (integrable_exp_gaussianReal _ _)
  integral_exp := by
    unfold jumpMeasure jumpDrift
    rw [integral_add_smul (by linarith) hp0 (integrable_exp_gaussianReal _ _)
          (integrable_exp_gaussianReal _ _),
        integral_exp_gaussianReal, integral_exp_gaussianReal, Real.coe_toNNReal v0 hv0]
    have hpos : 0 < (1 - p) + p * Real.exp J := by
      have : 0 ≤ p * Real.exp J := mul_nonneg hp0 (Real.exp_pos J).le
      linarith
    have h1 : -(v0 / 2) - Real.log (1 - p + p * Real.exp J) + v0 / 2 =
        -Real.log (1 - p + p * Real.exp J) := by ring
    have h2 : -(v0 / 2) - Real.log (1 - p + p * Real.exp J) + J + v0 / 2 =
        -Real.log (1 - p + p * Real.exp J) + J := by ring
    rw [h1, h2, Real.exp_add, Real.exp_neg, Real.exp_log hpos]
    field_simp [hpos.ne']

lemma multiScaleMeasure_isMartingaleLaw {v η J : ℝ} (hv : 0 ≤ v) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    IsMartingaleLaw (multiScaleMeasure v η J) where
  prob := isProbabilityMeasure_add3_smul (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  integrable_exp := integrable_add3_smul (integrable_exp_gaussianReal _ _)
    (integrable_exp_gaussianReal _ _) (integrable_exp_gaussianReal _ _)
  integral_exp := by
    unfold multiScaleMeasure multiScaleDrift
    have hv1 : 0 ≤ v * (1 + η) := mul_nonneg hv (by linarith)
    have hv2 : 0 ≤ v * (1 - η / 2) := mul_nonneg hv (by linarith)
    rw [integral_add3_smul (by norm_num) (by norm_num) (by norm_num)
          (integrable_exp_gaussianReal _ _) (integrable_exp_gaussianReal _ _)
          (integrable_exp_gaussianReal _ _),
        integral_exp_gaussianReal, integral_exp_gaussianReal, integral_exp_gaussianReal,
        Real.coe_toNNReal v hv, Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2]
    set S := (1 / 2 : ℝ) * Real.exp (v / 2) +
      (1 / 4 : ℝ) * Real.exp (J + v * (1 + η) / 2) +
      (1 / 4 : ℝ) * Real.exp (-(J / 2) + v * (1 - η / 2) / 2)
    have hS : 0 < S := by positivity
    have e1 : -Real.log S + v / 2 = -Real.log S + v / 2 := rfl
    have e2 : -Real.log S + J + v * (1 + η) / 2 = -Real.log S + (J + v * (1 + η) / 2) := by ring
    have e3 : -Real.log S - J / 2 + v * (1 - η / 2) / 2 =
        -Real.log S + (-(J / 2) + v * (1 - η / 2) / 2) := by ring
    rw [e2, e3, Real.exp_add (-Real.log S), Real.exp_add (-Real.log S),
      Real.exp_add (-Real.log S), Real.exp_neg, Real.exp_log hS]
    have hfact :
        1 / 2 * (S⁻¹ * Real.exp (v / 2)) +
        1 / 4 * (S⁻¹ * Real.exp (J + v * (1 + η) / 2)) +
        1 / 4 * (S⁻¹ * Real.exp (-(J / 2) + v * (1 - η / 2) / 2)) = S⁻¹ * S := by
      simp only [S]; ring
    rw [hfact, inv_mul_cancel₀ hS.ne']


theorem market_martingale {μ : Measure ℝ} (hm : InMarketClass μ) : IsMartingaleLaw μ := by
  rcases hm with ⟨v,η,_,_,_,_,rfl⟩ | ⟨v,p,J,hv,_,hp,hp',_,_,rfl⟩ |
    ⟨v,η,J,hv,_,hη,hη',_,_,rfl⟩
  · exact svMeasure_isMartingaleLaw _ _
  · exact jumpMeasure_isMartingaleLaw (by linarith) (by linarith) (by linarith)
  · exact multiScaleMeasure_isMartingaleLaw (by linarith) (by linarith) (by linarith)

end FourMomentOptionPricing
