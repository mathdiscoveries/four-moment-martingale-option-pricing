/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.lemmas_02

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace FourMomentOptionPricing

/-- Every absolutely integrable signed portfolio of positive-strike calls gives
a lower witness for the uniform error, with cost equal to its total variation. -/
theorem signed_strike_witness {μ : Measure ℝ} (hm : InMarketClass μ)
    {C : ℝ → ℝ → ℝ} (hc : IsArbitrageFreeCall C) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioi 0)) :
    |∫ k in Ioi (0:ℝ), w k * (C 1 k - callPrice μ 1 k)| ≤
      (∫ k in Ioi (0:ℝ), |w k|) * supPricingError C μ := by
  let E := supPricingError C μ
  have h (k : ℝ) (hk : 0 < k) : |C 1 k - callPrice μ 1 k| ≤ E :=
    le_csSup (error_values_bounded hm hc) ⟨k,hk,rfl⟩
  calc |∫ k in Ioi (0:ℝ), w k*(C 1 k-callPrice μ 1 k)| ≤
        ∫ k in Ioi (0:ℝ), |w k*(C 1 k-callPrice μ 1 k)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun k => w k*(C 1 k-callPrice μ 1 k))
       _ ≤ ∫ k in Ioi (0:ℝ), |w k| * E := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
            (hw.abs.mul_const E)
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with k hk
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (h k hk) (abs_nonneg _)
       _ = _ := integral_mul_const E _

/-- The replication kernel of a twice differentiable normalized payoff on [0,y]. -/
theorem replicate_second_derivative {f d dd : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hf : ∀ k ∈ Icc 0 y, HasDerivAt f (d k) k)
    (hd : ∀ k ∈ Icc 0 y, HasDerivAt d (dd k) k)
    (hc : ContinuousOn dd (Icc 0 y)) :
    ∫ k in (0:ℝ)..y, (y-k)*dd k = f y - f 0 - y*d 0 := by
  let G := fun k => (y-k)*d k+f k
  have hg (k : ℝ) (hk : k ∈ Icc 0 y) : HasDerivAt G ((y-k)*dd k) k := by
    apply ((((hasDerivAt_id k).const_sub y).mul (hd k hk)).add (hf k hk)).congr_deriv
    simp
  have hi : IntervalIntegrable (fun k => (y-k)*dd k) volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    exact (continuous_const.sub continuous_id).continuousOn.mul hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k hk => hg k (by
    rwa [uIcc_of_le hy] at hk)) hi]
  dsimp [G]; ring

end FourMomentOptionPricing
