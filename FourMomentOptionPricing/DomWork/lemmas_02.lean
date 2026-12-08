/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.MarketLaws
public import FourMomentOptionPricing.DomWork.lemmas_01

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace FourMomentOptionPricing

theorem error_values_bounded {μ : Measure ℝ} (hμ : InMarketClass μ)
    {C : ℝ → ℝ → ℝ} (hC : IsArbitrageFreeCall C) :
    BddAbove {e : ℝ | ∃ K : ℝ, 0 < K ∧ e = |C 1 K - callPrice μ 1 K|} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k,hk,rfl⟩
  have hm := (callPrice_arbitrageFree (market_martingale hμ)).1 1 k zero_lt_one hk
  have hc := hC.1 1 k zero_lt_one hk
  have h0 : 0 ≤ max (1-k) 0 := le_max_right _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem radius_nonneg {μ : Measure ℝ} (hμ : InMarketClass μ) : 0 ≤ radius μ := by
  let v := (logVar μ).toNNReal
  have hC := callPrice_arbitrageFree (bsMeasure_isMartingaleLaw v)
  have h := le_csSup (error_values_bounded hμ hC)
    (show |callPrice (bsMeasure v) 1 1 - callPrice μ 1 1| ∈ _ from ⟨1,zero_lt_one,rfl⟩)
  exact mul_nonneg (by norm_num) ((abs_nonneg _).trans h)

theorem compatible_self {μ : Measure ℝ} (h : InMarketClass μ) : compatible μ μ := by
  intro k _
  simp only [sub_self, abs_zero]
  exact add_nonneg (radius_nonneg h) (radius_nonneg h)

theorem compatible_symm {μ ν : Measure ℝ} (h : compatible μ ν) : compatible ν μ := by
  intro k hk
  simpa only [abs_sub_comm (callPrice ν 1 k), add_comm (radius ν)] using h k hk

/-- Only the two cross-family parameter boxes can have different prices at equal moments. -/
theorem compatible_of_cross
    (sv : ∀ (a : VolatilityParams) (b : MultiParams),
      signature a.law = signature b.law → compatible a.law b.law)
    (jump : ∀ (a : JumpParams) (b : MultiParams),
      signature a.law = signature b.law → compatible a.law b.law)
    {μ ν : Measure ℝ} (hm : InMarketClass μ) (hn : InMarketClass ν)
    (h : signature μ = signature ν) : compatible μ ν := by
  rcases market_cases hm with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases market_cases hn with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩
  · rw [VolatilityParams.identified h]; exact compatible_self hn
  · exact False.elim (volatility_jump_disjoint a b h)
  · exact sv a b h
  · exact False.elim (volatility_jump_disjoint b a h.symm)
  · rw [JumpParams.identified h]; exact compatible_self hn
  · exact jump a b h
  · exact compatible_symm (sv b a h.symm)
  · exact compatible_symm (jump b a h.symm)
  · rw [MultiParams.identified h]; exact compatible_self hn

theorem market_skew_negative {μ : Measure ℝ} (hm : InMarketClass μ) : logM3 μ < 0 := by
  rcases hm with ⟨_,_,h1,h2,h3,h4,rfl⟩ | ⟨_,_,_,h1,h2,h3,h4,h5,h6,rfl⟩ |
    ⟨_,_,_,h1,h2,h3,h4,h5,h6,rfl⟩
  · exact svMeasure_logM3_neg h1 h2 h3 h4
  · exact jumpMeasure_logM3_neg h1 h2 h3 h4 h5 h6
  · exact multiScaleMeasure_logM3_neg h1 h2 h3 h4 h5 h6

end FourMomentOptionPricing
