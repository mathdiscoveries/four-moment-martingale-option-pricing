/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.MarketMoments

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace FourMomentOptionPricing

theorem market_cases {μ : Measure ℝ} (h : InMarketClass μ) :
    (∃ a : VolatilityParams, μ = a.law) ∨ (∃ a : JumpParams, μ = a.law) ∨
      (∃ a : MultiParams, μ = a.law) := by
  rcases h with ⟨v,e,hv,hv',he,he',rfl⟩ | ⟨v,p,j,hv,hv',hp,hp',hj,hj',rfl⟩ |
    ⟨v,e,j,hv,hv',he,he',hj,hj',rfl⟩
  · exact Or.inl ⟨⟨⟨v,hv,hv'⟩,⟨e,he,he'⟩⟩, rfl⟩
  · exact Or.inr (Or.inl ⟨⟨⟨v,hv,hv'⟩,⟨p,hp,hp'⟩,⟨j,hj,hj'⟩⟩, rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨⟨v,hv,hv'⟩,⟨e,he,he'⟩,⟨j,hj,hj'⟩⟩, rfl⟩)

open Fiber

private theorem vsig (a : VolatilityParams) :
    signature a.law = (a.v + ((a.v:ℝ)*a.η)^2/4,
      svThird (a.v*a.η), svFourth (a.v*a.η)) := by
  have h := svMeasure_moments (v := (a.v:ℝ)) (η := a.η) (by linarith [a.v.2.1])
    (by linarith [a.η.2.1]) (by linarith [a.η.2.2])
  simp only [signature, VolatilityParams.law, h.2.1, h.2.2.1, h.2.2.2, svThird, svFourth]
  congr 2 <;> ring

private theorem jsig (a : JumpParams) :
    signature a.law = (a.v + pq a.p * (-(a.J:ℝ))^2,
      jumpThird a.p (-a.J.val), jumpFourth a.p (-a.J.val)) := by
  have h := jumpMeasure_moments (v0 := (a.v:ℝ)) (p := a.p) (J := a.J)
    (by linarith [a.v.2.1]) (by linarith [a.p.2.1]) (by linarith [a.p.2.2])
  simp [signature, JumpParams.law, h.2.1, h.2.2.1, h.2.2.2, jumpThird, jumpFourth, pq]

private theorem msig (a : MultiParams) :
    signature a.law = (multiVar a.v (-a.J.val) (a.v*a.η),
      -multiSkew (-a.J.val) (a.v*a.η)/256, multiFourth (-a.J.val) (a.v*a.η)/2048) := by
  have h := multiScaleMeasure_moments (v := (a.v:ℝ)) (η := a.η) (J := a.J)
    (by linarith [a.v.2.1]) (by linarith [a.η.2.1]) (by linarith [a.η.2.2])
  simp [signature, MultiParams.law, h.2.1, h.2.2.1, h.2.2.2, multiVar, multiSkew, multiFourth]

theorem VolatilityParams.identified {a b : VolatilityParams}
    (h : signature a.law = signature b.law) : a.law = b.law := by
  rw [vsig, vsig, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨hv,he⟩ := sv_identified (by linarith [a.v.2.1]) (by linarith [a.η.2.1])
    (by linarith [b.v.2.1]) (by linarith [b.η.2.1]) h.1 h.2.1
  simp [law, hv, he]

theorem JumpParams.identified {a b : JumpParams}
    (h : signature a.law = signature b.law) : a.law = b.law := by
  rw [jsig, jsig, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨hp,hj⟩ := jump_identified (by linarith [a.p.2.1]) a.p.2.2
    (by linarith [b.p.2.1]) b.p.2.2 (by linarith [a.J.2.2]) (by linarith [b.J.2.2])
    h.2.1 h.2.2
  have hj' : a.J.val = b.J.val := neg_inj.mp hj
  have hv := h.1
  rw [hp,hj'] at hv
  simp [law, hp, hj', add_right_cancel hv]

theorem MultiParams.identified {a b : MultiParams}
    (h : signature a.law = signature b.law) : a.law = b.law := by
  rw [msig, msig, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨hv,hj,hu⟩ := multi_injective (by linarith [a.J.2.2]) (by linarith [b.J.2.2])
    (mul_nonneg (by linarith [a.v.2.1]) (by linarith [a.η.2.1]))
    (mul_nonneg (by linarith [b.v.2.1]) (by linarith [b.η.2.1])) h.1
    (by linarith only [h.2.1]) (by linarith only [h.2.2])
  rw [hv] at hu
  have he := mul_left_cancel₀ (show b.v.val ≠ 0 by linarith [b.v.2.1]) hu
  simp [law, hv, neg_inj.mp hj, he]

theorem volatility_jump_disjoint (a : VolatilityParams) (b : JumpParams) :
    signature a.law ≠ signature b.law := by
  intro h
  rw [vsig, jsig, Prod.mk.injEq, Prod.mk.injEq] at h
  have hupper : a.v.val*a.η.val ≤ 1 := by
    calc _ ≤ 1*1 := mul_le_mul a.v.2.2 (by linarith [a.η.2.2]) (by linarith [a.η.2.1]) (by norm_num)
         _ = _ := by ring
  obtain ⟨hs,hj⟩ := sv_jump_separated (x := -b.J.val)
    (mul_pos (by linarith [a.v.2.1]) (by linarith [a.η.2.1])) hupper
    (by linarith [b.p.2.1]) b.p.2.2 (by linarith [b.J.2.2]) (by linarith [b.J.2.1])
  linarith only [hs,hj,h.2.1,h.2.2]

theorem volatilityParams_identified {a b : VolatilityParams}
    (h : signature a.law = signature b.law) : a.law = b.law :=
  VolatilityParams.identified h

theorem jumpParams_identified {a b : JumpParams}
    (h : signature a.law = signature b.law) : a.law = b.law :=
  JumpParams.identified h

theorem multiParams_identified {a b : MultiParams}
    (h : signature a.law = signature b.law) : a.law = b.law :=
  MultiParams.identified h

end FourMomentOptionPricing
