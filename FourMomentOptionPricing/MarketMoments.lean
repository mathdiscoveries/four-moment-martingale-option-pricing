/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.GaussianMoments
public import FourMomentOptionPricing.Identifiability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
set_option maxHeartbeats 1000000
namespace FourMomentOptionPricing

theorem multiScaleMeasure_moments {v η J : ℝ} (hv : 0 ≤ v) (hη0 : -1 ≤ η) (hη1 : η ≤ 2) :
    logMean (multiScaleMeasure v η J) = multiScaleDrift v η J + J / 8 ∧
    logVar (multiScaleMeasure v η J) = v + v * η / 8 + 19 * (-J) ^ 2 / 64 ∧
    logM3 (multiScaleMeasure v η J) = -(27 * (-J) ^ 3 + 228 * (-J) * (v * η)) / 256 ∧
    logM4 (multiScaleMeasure v η J) = 3 * (v + v * η / 8 + 19 * (-J) ^ 2 / 64) ^ 2 +
      (-163 * (-J) ^ 4 + 1296 * (-J) ^ 2 * (v * η) + 1824 * (v * η) ^ 2) / 2048 := by
  have hv1 : 0 ≤ v * (1 + η) := mul_nonneg hv (by linarith)
  have hv2 : 0 ≤ v * (1 - η / 2) := mul_nonneg hv (by linarith)
  have hmean : logMean (multiScaleMeasure v η J) = multiScaleDrift v η J + J / 8 := by
    unfold logMean multiScaleMeasure
    dsimp only
    rw [integral_mix3 (by norm_num) (by norm_num) (by norm_num)
        (integrable_self_gaussianReal _ _) (integrable_self_gaussianReal _ _)
        (integrable_self_gaussianReal _ _), integral_id_gaussianReal, integral_id_gaussianReal,
      integral_id_gaussianReal]
    ring
  have key : ∀ n : ℕ,
      ∫ x, (x - logMean (multiScaleMeasure v η J)) ^ n ∂(multiScaleMeasure v η J) =
      1 / 2 * ∫ x, (x - (multiScaleDrift v η J + J / 8)) ^ n ∂(gaussianReal (multiScaleDrift v η J) v.toNNReal)
      + 1 / 4 * ∫ x, (x - (multiScaleDrift v η J + J / 8)) ^ n ∂(gaussianReal (multiScaleDrift v η J + J) (v * (1 + η)).toNNReal)
      + 1 / 4 * ∫ x, (x - (multiScaleDrift v η J + J / 8)) ^ n
          ∂(gaussianReal (multiScaleDrift v η J - J / 2) (v * (1 - η / 2)).toNNReal) := by
    intro n
    rw [hmean]
    unfold multiScaleMeasure
    dsimp only
    rw [integral_mix3 (by norm_num) (by norm_num) (by norm_num)
      (integrable_pow_sub_gaussianReal _ _ _ n) (integrable_pow_sub_gaussianReal _ _ _ n)
      (integrable_pow_sub_gaussianReal _ _ _ n)]
  have hvar : logVar (multiScaleMeasure v η J) = v + v * η / 8 + 19 * (-J) ^ 2 / 64 := by
    unfold logVar
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.1, (integral_sub_pow_gaussianReal _ _ _).2.1,
      (integral_sub_pow_gaussianReal _ _ _).2.1, Real.coe_toNNReal _ hv,
      Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2]
    ring
  refine ⟨hmean, hvar, ?_, ?_⟩
  · unfold logM3
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.2.1,
      (integral_sub_pow_gaussianReal _ _ _).2.2.1, (integral_sub_pow_gaussianReal _ _ _).2.2.1,
      Real.coe_toNNReal _ hv, Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2]
    ring
  · unfold logM4
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.2.2,
      (integral_sub_pow_gaussianReal _ _ _).2.2.2, (integral_sub_pow_gaussianReal _ _ _).2.2.2,
      Real.coe_toNNReal _ hv, Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2]
    ring

/-- In the parameter box the multi-scale law has strictly negative third central moment. -/
theorem multiScaleMeasure_logM3_neg {v η J : ℝ} (hv : 1 / 25 ≤ v) (hv' : v ≤ 1)
    (hη : 1 / 5 ≤ η) (hη' : η ≤ 4 / 5) (hJ : -1 / 2 ≤ J) (hJ' : J ≤ -1 / 10) :
    logM3 (multiScaleMeasure v η J) < 0 := by
  rw [(multiScaleMeasure_moments (by linarith) (by linarith) (by linarith)).2.2.1]
  have hx : 0 < -J := by linarith
  have hu : 0 < v * η := mul_pos (by linarith) (by linarith)
  have h3 := pow_pos hx 3
  have h4 := mul_pos hx hu
  linarith

end FourMomentOptionPricing
namespace FourMomentOptionPricing
/-! ### Two-regime stochastic-volatility mixture -/

theorem svMeasure_moments {v η : ℝ} (hv : 0 ≤ v) (hη0 : -1 ≤ η) (hη1 : η ≤ 1) :
    logMean (svMeasure v η) = -v / 2 ∧
    logVar (svMeasure v η) = v + (v * η) ^ 2 / 4 ∧
    logM3 (svMeasure v η) = -(3 / 2 : ℝ) * (v * η) ^ 2 ∧
    logM4 (svMeasure v η) =
      3 * (v + (v * η) ^ 2 / 4) ^ 2 + 3 * (v * η) ^ 2 - (v * η) ^ 4 / 8 := by
  have hv1 : 0 ≤ v * (1 - η) := mul_nonneg hv (by linarith)
  have hv2 : 0 ≤ v * (1 + η) := mul_nonneg hv (by linarith)
  have hmean : logMean (svMeasure v η) = -v / 2 := by
    unfold logMean svMeasure bsMeasure
    rw [integral_mix2 (by norm_num) (by norm_num) (integrable_self_gaussianReal _ _)
        (integrable_self_gaussianReal _ _), integral_id_gaussianReal, integral_id_gaussianReal,
      Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2]
    ring
  have key : ∀ n : ℕ, ∫ x, (x - logMean (svMeasure v η)) ^ n ∂(svMeasure v η) =
      1 / 2 * ∫ x, (x - -v / 2) ^ n ∂(gaussianReal (-(v * (1 - η)) / 2) (v * (1 - η)).toNNReal)
      + 1 / 2 * ∫ x, (x - -v / 2) ^ n ∂(gaussianReal (-(v * (1 + η)) / 2)
          (v * (1 + η)).toNNReal) := by
    intro n
    rw [hmean]
    unfold svMeasure bsMeasure
    rw [integral_mix2 (by norm_num) (by norm_num) (integrable_pow_sub_gaussianReal _ _ _ n)
      (integrable_pow_sub_gaussianReal _ _ _ n), Real.coe_toNNReal _ hv1,
      Real.coe_toNNReal _ hv2]
  have hvar : logVar (svMeasure v η) = v + (v * η) ^ 2 / 4 := by
    unfold logVar
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.1, (integral_sub_pow_gaussianReal _ _ _).2.1,
      Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2]
    ring
  refine ⟨hmean, hvar, ?_, ?_⟩
  · unfold logM3
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.2.1,
      (integral_sub_pow_gaussianReal _ _ _).2.2.1, Real.coe_toNNReal _ hv1,
      Real.coe_toNNReal _ hv2]
    ring
  · unfold logM4
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.2.2,
      (integral_sub_pow_gaussianReal _ _ _).2.2.2, Real.coe_toNNReal _ hv1,
      Real.coe_toNNReal _ hv2]
    ring

/-! ### Crash-jump mixture (`L = -J`, `q = p (1 - p)`) -/

theorem jumpMeasure_moments {v0 p J : ℝ} (hv0 : 0 ≤ v0) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    logMean (jumpMeasure v0 p J) = jumpDrift v0 p J + p * J ∧
    logVar (jumpMeasure v0 p J) = v0 + p * (1 - p) * (-J) ^ 2 ∧
    logM3 (jumpMeasure v0 p J) = -(p * (1 - p)) * (1 - 2 * p) * (-J) ^ 3 ∧
    logM4 (jumpMeasure v0 p J) = 3 * (v0 + p * (1 - p) * (-J) ^ 2) ^ 2 +
      p * (1 - p) * (1 - 6 * (p * (1 - p))) * (-J) ^ 4 := by
  have hq : 0 ≤ 1 - p := by linarith
  have hmean : logMean (jumpMeasure v0 p J) = jumpDrift v0 p J + p * J := by
    unfold logMean jumpMeasure
    dsimp only
    rw [integral_mix2 hq hp0 (integrable_self_gaussianReal _ _)
        (integrable_self_gaussianReal _ _), integral_id_gaussianReal, integral_id_gaussianReal]
    ring
  have key : ∀ n : ℕ, ∫ x, (x - logMean (jumpMeasure v0 p J)) ^ n ∂(jumpMeasure v0 p J) =
      (1 - p) * ∫ x, (x - (jumpDrift v0 p J + p * J)) ^ n
          ∂(gaussianReal (jumpDrift v0 p J) v0.toNNReal)
      + p * ∫ x, (x - (jumpDrift v0 p J + p * J)) ^ n
          ∂(gaussianReal (jumpDrift v0 p J + J) v0.toNNReal) := by
    intro n
    rw [hmean]
    unfold jumpMeasure
    dsimp only
    rw [integral_mix2 hq hp0 (integrable_pow_sub_gaussianReal _ _ _ n)
      (integrable_pow_sub_gaussianReal _ _ _ n)]
  have hvar : logVar (jumpMeasure v0 p J) = v0 + p * (1 - p) * (-J) ^ 2 := by
    unfold logVar
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.1, (integral_sub_pow_gaussianReal _ _ _).2.1,
      Real.coe_toNNReal _ hv0]
    ring
  refine ⟨hmean, hvar, ?_, ?_⟩
  · unfold logM3
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.2.1,
      (integral_sub_pow_gaussianReal _ _ _).2.2.1, Real.coe_toNNReal _ hv0]
    ring
  · unfold logM4
    rw [key, (integral_sub_pow_gaussianReal _ _ _).2.2.2,
      (integral_sub_pow_gaussianReal _ _ _).2.2.2, Real.coe_toNNReal _ hv0]
    ring

/-- In the parameter box both families have strictly negative third central moment. -/
theorem svMeasure_logM3_neg {v η : ℝ} (hv : 1 / 25 ≤ v) (hv' : v ≤ 1) (hη : 1 / 5 ≤ η)
    (hη' : η ≤ 4 / 5) : logM3 (svMeasure v η) < 0 := by
  rw [(svMeasure_moments (by linarith) (by linarith) (by linarith)).2.2.1]
  have : 0 < v * η := mul_pos (by linarith) (by linarith)
  have : 0 < (v * η) ^ 2 := by positivity
  linarith

theorem jumpMeasure_logM3_neg {v0 p J : ℝ} (hv : 1 / 25 ≤ v0) (hv' : v0 ≤ 1) (hp : 1 / 20 ≤ p)
    (hp' : p ≤ 1 / 5) (hJ : -1 / 2 ≤ J) (hJ' : J ≤ -1 / 10) :
    logM3 (jumpMeasure v0 p J) < 0 := by
  rw [(jumpMeasure_moments (by linarith) (by linarith) (by linarith)).2.2.1]
  have h1 : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < 1 - 2 * p := by linarith
  have h3 : 0 < (-J) ^ 3 := pow_pos (by linarith) 3
  have := mul_pos (mul_pos h1 h2) h3
  linarith

end FourMomentOptionPricing
