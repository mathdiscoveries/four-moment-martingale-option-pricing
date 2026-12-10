/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.lemmas_02

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace FourMomentOptionPricing

def UniversalPricing : Prop :=
    ∃ P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      -- 1. Exact Black-Scholes correspondence at Gaussian moments (m3 = 0, m4 = 3 v^2)
      (∀ (S K v : ℝ) (hv : 0 < v), 0 < S → 0 < K →
        P S K v 0 (3 * v ^ 2) = bsCall S K ⟨v, hv.le⟩) ∧
      -- 2. Four weak one-maturity call-surface axioms IsArbitrageFreeCall on the Hamburger cone
      (∀ (v m3 m4 : ℝ), 0 < v → m3 ^ 2 / v + v ^ 2 ≤ m4 →
        IsArbitrageFreeCall (fun S K => P S K v m3 m4)) ∧
      -- 3. Uniform <= 3/4 worst-case error bound over Black-Scholes on the closed InMarketClass boxes
      (∀ μ : Measure ℝ, InMarketClass μ →
        let v := logVar μ
        let m3 := logM3 μ
        let m4 := logM4 μ
        ∃ hv : 0 ≤ v,
          supPricingError (fun S K => P S K v m3 m4) μ ≤
            (3 / 4 : ℝ) * supPricingError (fun S K => bsCall S K ⟨v, hv⟩) μ)


private abbrev Matching (v m k : ℝ) :=
  {μ : Measure ℝ // InMarketClass μ ∧ signature μ = (v,m,k-3*v^2)}

open Classical in
private noncomputable def allowance {v m k : ℝ} (i : Matching v m k) : ℝ :=
  if Subsingleton (Matching v m k) then 0 else radius i.val

private theorem allowance_nonneg {v m k : ℝ} (i : Matching v m k) :
    0 ≤ allowance i := by
  unfold allowance
  split <;> first | exact le_rfl | exact radius_nonneg i.2.1

private theorem allowance_le {v m k : ℝ} (i : Matching v m k) :
    allowance i ≤ radius i.val := by
  unfold allowance
  split <;> first | exact le_rfl | exact radius_nonneg i.2.1

open Classical in
private noncomputable def envelope (S K v m k : ℝ) : ℝ :=
  if m = 0 ∨ IsEmpty (Matching v m k) then bsCall S K v.toNNReal else
    MomentBands.surface (fun i : Matching v m k => callPrice i.val)
      allowance S K

theorem universal_of_cross_bounds
    (sv : ∀ (a : VolatilityParams) (b : MultiParams),
      signature a.law = signature b.law → compatible a.law b.law)
    (jump : ∀ (a : JumpParams) (b : MultiParams),
      signature a.law = signature b.law → compatible a.law b.law) : UniversalPricing := by
  classical
  refine ⟨envelope, ?_, ?_, ?_⟩
  · intro S K v hv _ _
    have he : v.toNNReal = ⟨v,hv.le⟩ := Subtype.ext (Real.coe_toNNReal _ hv.le)
    simp [envelope, he]
  · intro v m k hv _
    by_cases hm : m = 0
    · simpa [envelope, hm, bsCall] using
        callPrice_arbitrageFree (bsMeasure_isMartingaleLaw v.toNNReal)
    · by_cases empty : IsEmpty (Matching v m k)
      · simpa [envelope, empty, bsCall] using
          callPrice_arbitrageFree (bsMeasure_isMartingaleLaw v.toNNReal)
      · simpa only [envelope, if_neg (not_or_intro hm empty)] using
          MomentBands.surface_free
            (fun i : Matching v m k => callPrice_arbitrageFree (market_martingale i.2.1))
            (fun i : Matching v m k => allowance_nonneg i)
  · intro μ hμ
    have hv : 0 ≤ logVar μ := integral_nonneg (fun x => sq_nonneg _)
    have he : (logVar μ).toNNReal = ⟨logVar μ,hv⟩ := Subtype.ext (Real.coe_toNNReal _ hv)
    refine ⟨hv, ?_⟩
    let I := Matching (logVar μ) (logM3 μ) (logM4 μ)
    let C := fun i : I => callPrice i.val
    let r := fun i : I => allowance i
    let member : I := ⟨μ, hμ, rfl⟩
    have hbranch : ¬ (logM3 μ = 0 ∨ IsEmpty I) :=
      not_or_intro (market_skew_negative hμ).ne (fun e => e.false member)
    have hf (i : I) : IsArbitrageFreeCall (C i) :=
      callPrice_arbitrageFree (market_martingale i.2.1)
    have hb (i j : I) (k : ℝ) (hk : 0 < k) : C i 1 k - C j 1 k ≤ r i + r j := by
      by_cases one : Subsingleton I
      · have e : i = j := one.elim _ _
        subst j
        simpa only [sub_self] using add_nonneg (allowance_nonneg i) (allowance_nonneg i)
      · change ¬ Subsingleton (Matching (logVar μ) (logM3 μ) (logM4 μ)) at one
        simpa only [r, allowance, if_neg one] using
          (le_abs_self _).trans (compatible_of_cross sv jump i.2.1 j.2.1
            (i.2.2.trans j.2.2.symm) k hk)
    have hh := MomentBands.surface_fits hf (fun i : I => allowance_nonneg i) hb member
    apply csSup_le
    · exact ⟨_, 1, zero_lt_one, rfl⟩
    · rintro _ ⟨k,hk,rfl⟩
      simpa only [envelope, if_neg hbranch, I, C, r, member,
        radius, he] using (hh k hk).trans (allowance_le member)

end FourMomentOptionPricing
