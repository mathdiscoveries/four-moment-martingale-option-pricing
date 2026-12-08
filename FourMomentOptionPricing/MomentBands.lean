/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.Defs

@[expose] public section

namespace FourMomentOptionPricing
namespace MomentBands

variable {ι : Type*} {C : ι → ℝ → ℝ → ℝ} {r : ι → ℝ}
variable (hC : ∀ i, IsArbitrageFreeCall (C i)) (hr : ∀ i, 0 ≤ r i)

private lemma nonemptyPrices (k : ℝ) : (lowerPrices C r k).Nonempty :=
  ⟨_, Set.mem_insert _ _⟩

private lemma prices_le {k b : ℝ} (hf : max (1-k) 0 ≤ b)
    (h : ∀ i, C i 1 k - r i ≤ b) : lowerPrice C r k ≤ b := by
  apply csSup_le (nonemptyPrices _)
  rintro x (hx | ⟨i, rfl⟩)
  · simpa only [hx] using hf
  · exact h i

include hC hr

private lemma prices_bdd {k : ℝ} (hk : 0 < k) : BddAbove (lowerPrices C r k) := by
  refine ⟨1, ?_⟩
  rintro x (rfl | ⟨i,rfl⟩)
  · exact max_le (by linarith) zero_le_one
  · exact (sub_le_self _ (hr i)).trans ((hC i).1 1 k zero_lt_one hk).2

lemma intrinsic_le_lowerPrice {k : ℝ} (hk : 0 < k) :
    max (1-k) 0 ≤ lowerPrice C r k :=
  le_csSup (prices_bdd hC hr hk) (Set.mem_insert _ _)

lemma band_le_lowerPrice (i : ι) {k : ℝ} (hk : 0 < k) :
    C i 1 k - r i ≤ lowerPrice C r k :=
  le_csSup (prices_bdd hC hr hk) (Set.mem_insert_of_mem _ ⟨i,rfl⟩)

lemma lowerPrice_le_one {k : ℝ} (hk : 0 < k) : lowerPrice C r k ≤ 1 :=
  prices_le (max_le (by linarith) zero_le_one)
    (fun i => (sub_le_self _ (hr i)).trans ((hC i).1 1 k zero_lt_one hk).2)

lemma lowerPrice_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    lowerPrice C r b ≤ lowerPrice C r a := by
  apply prices_le
  · exact (max_le_max_right 0 (sub_le_sub_left hab 1)).trans (intrinsic_le_lowerPrice hC hr ha)
  · intro i
    exact (sub_le_sub_right ((hC i).2.2.1 1 a b zero_lt_one ha hab) _).trans
      (band_le_lowerPrice hC hr i ha)

lemma lowerPrice_convex : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (lowerPrice C r) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have fx := intrinsic_le_lowerPrice hC hr hx
  have fy := intrinsic_le_lowerPrice hC hr hy
  have aux {u v : ℝ} (hu : u ≤ lowerPrice C r x) (hv : v ≤ lowerPrice C r y) :=
    add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  apply prices_le
  · apply max_le
    · calc 1 - (a*x+b*y) = a*(1-x)+b*(1-y) := by linear_combination -hab
           _ ≤ _ := aux ((le_max_left _ _).trans fx) ((le_max_left _ _).trans fy)
    · simpa using aux ((le_max_right _ _).trans fx) ((le_max_right _ _).trans fy)
  · intro i
    have hc := ((hC i).2.2.2 1 zero_lt_one).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hc
    calc C i 1 (a*x+b*y) - r i ≤ a*C i 1 x+b*C i 1 y-r i := sub_le_sub_right hc _
         _ = a*(C i 1 x-r i)+b*(C i 1 y-r i) := by linear_combination r i * hab
         _ ≤ _ := aux (band_le_lowerPrice hC hr i hx) (band_le_lowerPrice hC hr i hy)

theorem surface_free : IsArbitrageFreeCall (surface C r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S K hS hK
    have hk := div_pos hK hS
    constructor
    · have h := mul_le_mul_of_nonneg_left (intrinsic_le_lowerPrice hC hr hk) hS.le
      rwa [mul_max_of_nonneg _ _ hS.le, mul_zero, mul_sub, mul_one,
        mul_comm S (K/S), div_mul_cancel₀ K hS.ne'] at h
    · simpa [surface] using mul_le_mul_of_nonneg_left (lowerPrice_le_one hC hr hk) hS.le
  · intro l S K hl hS hK
    simp [surface, mul_div_mul_left _ _ hl.ne', mul_assoc]
  · intro S K L hS hK hKL
    exact mul_le_mul_of_nonneg_left (lowerPrice_anti hC hr (div_pos hK hS)
      (div_le_div_of_nonneg_right hKL hS.le)) hS.le
  · intro S hS
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := (lowerPrice_convex hC hr).2 (div_pos hx hS) (div_pos hy hS) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    unfold surface
    calc S * lowerPrice C r ((a*x+b*y)/S) = S * lowerPrice C r (a*(x/S)+b*(y/S)) := by
           congr 2; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left h hS.le
         _ = _ := by ring

theorem surface_fits (h : ∀ i j k, 0 < k → C i 1 k - C j 1 k ≤ r i + r j) :
    ∀ i k, 0 < k → |surface C r 1 k - C i 1 k| ≤ r i := by
  intro i k hk
  simp only [surface, div_one, one_mul]
  apply abs_le.mpr
  constructor
  · linarith only [band_le_lowerPrice hC hr i hk]
  · have hu : lowerPrice C r k ≤ C i 1 k + r i := by
      apply prices_le (((hC i).1 1 k zero_lt_one hk).1.trans (le_add_of_nonneg_right (hr i)))
      intro j
      linarith only [h j i k hk]
    linarith

/-- Pairwise compatibility is necessary and sufficient for any collection
of error bands, even an empty or infinite family, to admit a common surface. -/
theorem common_surface_iff :
    (∃ P, IsArbitrageFreeCall P ∧ ∀ i k, 0 < k → |P 1 k - C i 1 k| ≤ r i) ↔
      ∀ i j k, 0 < k → C i 1 k - C j 1 k ≤ r i + r j := by
  constructor
  · rintro ⟨P, _, h⟩ i j k hk
    have hi := (abs_le.mp (h i k hk)).1
    have hj := (abs_le.mp (h j k hk)).2
    linarith
  · intro h
    exact ⟨surface C r, surface_free hC hr, surface_fits hC hr h⟩

end MomentBands
end FourMomentOptionPricing
