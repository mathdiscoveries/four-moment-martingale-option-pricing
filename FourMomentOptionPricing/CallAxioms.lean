/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Set
namespace FourMomentOptionPricing

lemma callPrice_homog' (μ : Measure ℝ) {lam S K : ℝ} (hlam : 0 < lam) :
    callPrice μ (lam * S) (lam * K) = lam * callPrice μ S K := by
  unfold callPrice
  rw [← integral_const_mul]
  congr 1
  ext x
  have h0 : lam * (0 : ℝ) = 0 := mul_zero lam
  have hsub : lam * (S * Real.exp x - K) = lam * S * Real.exp x - lam * K := by ring
  rw [mul_max_of_nonneg _ _ hlam.le, h0, hsub]

section
variable {μ : Measure ℝ}

lemma integrable_payoff (h : IsMartingaleLaw μ) (S K : ℝ) :
    Integrable (fun x => max (S * Real.exp x - K) 0) μ := by
  have := h.prob
  have hlin : Integrable (fun x => S * Real.exp x - K) μ :=
    (h.integrable_exp.const_mul S).sub (integrable_const K)
  exact hlin.sup (integrable_const 0)

lemma callPrice_nonneg (S K : ℝ) : 0 ≤ callPrice μ S K :=
  integral_nonneg fun _ => le_max_right _ _

lemma callPrice_ge_forward (h : IsMartingaleLaw μ) (S K : ℝ) :
    S - K ≤ callPrice μ S K := by
  have := h.prob
  have hlin : Integrable (fun x => S * Real.exp x - K) μ :=
    (h.integrable_exp.const_mul S).sub (integrable_const K)
  have : ∫ x, (S * Real.exp x - K) ∂μ = S - K := by
    rw [integral_sub (h.integrable_exp.const_mul S) (integrable_const K),
      integral_const_mul, h.integral_exp]
    simp
  rw [← this]
  exact integral_mono hlin (integrable_payoff h S K) fun _ => le_max_left _ _

lemma callPrice_le_spot (h : IsMartingaleLaw μ) {S K : ℝ} (hS0 : 0 ≤ S)
    (hK : 0 ≤ K) : callPrice μ S K ≤ S := by
  have hS : ∫ x, S * Real.exp x ∂μ = S := by
    rw [integral_const_mul, h.integral_exp, mul_one]
  refine le_trans (integral_mono (integrable_payoff h S K)
    (h.integrable_exp.const_mul S) fun x => ?_) hS.le
  exact max_le (by linarith) (mul_nonneg hS0 (Real.exp_pos x).le)

lemma callPrice_antitone (h : IsMartingaleLaw μ) {S K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    callPrice μ S K₂ ≤ callPrice μ S K₁ :=
  integral_mono (integrable_payoff h S K₂) (integrable_payoff h S K₁) fun x =>
    max_le_max (by linarith) le_rfl

lemma callPrice_convex (h : IsMartingaleLaw μ) (S : ℝ) :
    ConvexOn ℝ Set.univ (fun K => callPrice μ S K) := by
  refine ⟨convex_univ, ?_⟩
  intro K₁ _ K₂ _ a b ha hb hab
  simp only [callPrice, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_payoff h S K₁).const_mul a)
      ((integrable_payoff h S K₂).const_mul b)]
  refine integral_mono (integrable_payoff h S _)
    (((integrable_payoff h S K₁).const_mul a).add
      ((integrable_payoff h S K₂).const_mul b)) ?_
  intro x
  have e : S * Real.exp x - (a * K₁ + b * K₂)
      = a * (S * Real.exp x - K₁) + b * (S * Real.exp x - K₂) := by
    have : S * Real.exp x = (a + b) * (S * Real.exp x) := by rw [hab, one_mul]
    linear_combination this
  simp only
  rw [e]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

/-- Every martingale log-return law prices calls without static arbitrage. -/
theorem callPrice_arbitrageFree (h : IsMartingaleLaw μ) :
    IsArbitrageFreeCall (fun S K => callPrice μ S K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S K hS hK
    exact ⟨max_le (callPrice_ge_forward h S K) (callPrice_nonneg S K),
      callPrice_le_spot h hS.le hK.le⟩
  · intro lam S K hlam _ _
    exact callPrice_homog' μ hlam
  · intro S K₁ K₂ _ _ hK
    exact callPrice_antitone h hK
  · intro S _
    exact (callPrice_convex h S).subset (Set.subset_univ _) (convex_Ioi 0)
end

end FourMomentOptionPricing
