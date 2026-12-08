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
namespace FourMomentOptionPricing.Fiber

/-! ## Pure algebraic identifiability (transported from verified ledger) -/

def multiSkew (x u : ℝ) := 27 * x ^ 3 + 228 * x * u
def multiFourth (x u : ℝ) := -163 * x ^ 4 + 1296 * x ^ 2 * u + 1824 * u ^ 2
def multiVar (v x u : ℝ) := v + u / 8 + 19 * x ^ 2 / 64

theorem fourth_lt_on_skew_level {x y u t : ℝ} (hx : 0 < x) (hxy : x < y)
    (ht : 0 ≤ t) (hs : multiSkew x u = multiSkew y t) :
    multiFourth y t < multiFourth x u := by
  let d := y - x
  have hd : 0 < d := sub_pos.mpr hxy
  have hy : y = x + d := by dsimp [d]; ring
  rw [hy] at hs ⊢
  let b := 486 * d ^ 5 + 2916 * d ^ 4 * x + d ^ 3 * (8208 * t + 10387 * x ^ 2) +
    d ^ 2 * (32832 * t * x + 24052 * x ^ 3) +
    d * (34656 * t ^ 2 + 24624 * t * x ^ 2 + 31704 * x ^ 4) + 69312 * t ^ 2 * x + 21136 * x ^ 5
  have hb : 0 < b := by dsimp [b]; positivity
  have hid : 19 * x ^ 2 * (multiFourth x u - multiFourth (x + d) t) = d * b := by
    unfold multiFourth
    unfold multiSkew at hs
    dsimp only [b]
    linear_combination (152 * x * u + (2 / 3 : ℝ) * (27 * ((x + d) ^ 3 - x ^ 3) + 228 * (x + d) * t) +
      108 * x ^ 3) * hs
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < 19 * x ^ 2)).1
    (hid ▸ mul_pos hd hb))

theorem multi_injective {v w x y u t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hV : multiVar v x u = multiVar w y t)
    (hs : multiSkew x u = multiSkew y t)
    (hk : multiFourth x u = multiFourth y t) : v = w ∧ x = y ∧ u = t := by
  have heq : x = y := by
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim ((fourth_lt_on_skew_level hx h ht hs).ne hk.symm)
    · exact h
    · exact False.elim ((fourth_lt_on_skew_level hy h hu hs.symm).ne hk)
  subst y
  have hut : u = t := by
    unfold multiSkew at hs
    exact mul_left_cancel₀ (by positivity : (228 : ℝ) * x ≠ 0) (add_left_cancel hs)
  subst t
  exact ⟨by simpa [multiVar] using hV, rfl, rfl⟩

def svThird (a : ℝ) := -(3 / 2 : ℝ) * a ^ 2
def svFourth (a : ℝ) := 3 * a ^ 2 - a ^ 4 / 8
def pq (p : ℝ) := p * (1 - p)
def jumpThird (p x : ℝ) := -pq p * (1 - 2 * p) * x ^ 3
def jumpFourth (p x : ℝ) := pq p * (1 - 6 * pq p) * x ^ 4

theorem sv_jump_separated {a p x : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1 / 5) (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    0 < svFourth a + svThird a ∧ jumpFourth p x + jumpThird p x < 0 := by
  have hq : 0 < pq p := mul_pos hp (by linarith)
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (by linarith : 0 ≤ 1 + a)]
  constructor
  · have hid : svFourth a + svThird a = a ^ 2 * ((12 - a ^ 2) / 8) := by
      unfold svFourth svThird; ring
    rw [hid]; exact mul_pos (by positivity) (by linarith)
  · have hid : jumpFourth p x + jumpThird p x =
        pq p * x ^ 3 * (x - 6 * pq p * x - (1 - 2 * p)) := by
      unfold jumpFourth jumpThird; ring
    rw [hid]
    exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [mul_pos hq hx])

private def jumpInvariant (q : ℝ) := ((1 - 6 * q) / (1 - 4 * q)) ^ 3 * ((1 - 4 * q) / q)

private theorem invariant_anti {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 6) :
    jumpInvariant b < jumpInvariant a := by
  have hb0 : 0 < b := lt_trans ha hab
  have h1 : 0 < 1 - 4 * b := by linarith
  have h2 : 0 < 1 - 4 * a := by linarith
  have h3 : 0 < 1 - 6 * b := by linarith
  have hrat : (1 - 6 * b) / (1 - 4 * b) < (1 - 6 * a) / (1 - 4 * a) := by
    apply (div_lt_div_iff₀ h1 h2).2; nlinarith
  have hlin : (1 - 4 * b) / b < (1 - 4 * a) / a := by
    apply (div_lt_div_iff₀ hb0 ha).2; nlinarith
  unfold jumpInvariant
  have hrat0 : 0 < (1 - 6 * b) / (1 - 4 * b) := div_pos h3 h1
  have hc : ((1 - 6 * b) / (1 - 4 * b)) ^ 3 < ((1 - 6 * a) / (1 - 4 * a)) ^ 3 := by gcongr
  exact (mul_lt_mul_of_pos_right hc (div_pos h1 hb0)).trans
    (mul_lt_mul_of_pos_left hlin (pow_pos (hrat0.trans hrat) _))

private theorem invariant_eq (p x : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 5) (hx : 0 < x) :
    jumpInvariant (pq p) = jumpFourth p x ^ 3 / (-jumpThird p x) ^ 4 := by
  have hn : p ≠ 0 := ne_of_gt hp
  have h1 : 1 - p ≠ 0 := by linarith
  have h2 : 1 - 2 * p ≠ 0 := by linarith
  have h4 : 1 - 4 * (p * (1 - p)) ≠ 0 := by
    rw [show 1 - 4 * (p * (1 - p)) = (1 - 2 * p) ^ 2 by ring]
    positivity
  unfold jumpInvariant jumpFourth jumpThird pq
  field_simp
  ring

theorem jump_identified {p b x y : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 5)
    (hb : 0 < b) (hb' : b ≤ 1 / 5) (hx : 0 < x) (hy : 0 < y)
    (hs : jumpThird p x = jumpThird b y)
    (hk : jumpFourth p x = jumpFourth b y) : p = b ∧ x = y := by
  have hlo {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1 / 5) : 0 < pq z := mul_pos hz (by linarith)
  have hhi {z : ℝ} (hz : z ≤ 1 / 5) : pq z < 1 / 6 := by
    unfold pq
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 4 / 5 - z by linarith)]
  have hi : jumpInvariant (pq p) = jumpInvariant (pq b) := by
    rw [invariant_eq p x hp hp' hx, invariant_eq b y hb hb' hy, hs, hk]
  have hq : pq p = pq b := by
    rcases lt_trichotomy (pq p) (pq b) with h | h | h
    · exact False.elim ((invariant_anti (hlo hp hp') h (hhi hb')).ne hi.symm)
    · exact h
    · exact False.elim ((invariant_anti (hlo hb hb') h (hhi hp')).ne hi)
  have hpb : p = b := by
    have hprod : (p - b) * (1 - p - b) = 0 := by unfold pq at hq; linarith only [hq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by linarith))
  subst b
  unfold jumpThird at hs
  have h3 := mul_left_cancel₀ (show -pq p * (1 - 2 * p) ≠ 0 from
    mul_ne_zero (neg_ne_zero.mpr (hlo hp hp').ne') (by linarith)) hs
  have hprod : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linarith only [h3]
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by positivity))⟩

theorem sv_identified {v₁ η₁ v₂ η₂ : ℝ} (hv₁ : 0 < v₁) (hη₁ : 0 < η₁)
    (hv₂ : 0 < v₂) (hη₂ : 0 < η₂)
    (hV : v₁ + (v₁ * η₁) ^ 2 / 4 = v₂ + (v₂ * η₂) ^ 2 / 4)
    (hm3 : -(3 / 2 : ℝ) * (v₁ * η₁) ^ 2 = -(3 / 2 : ℝ) * (v₂ * η₂) ^ 2) :
    v₁ = v₂ ∧ η₁ = η₂ := by
  have ha2 : (v₁ * η₁) ^ 2 = (v₂ * η₂) ^ 2 := by linarith
  have ha : v₁ * η₁ = v₂ * η₂ := by
    have h1 : 0 < v₁ * η₁ := mul_pos hv₁ hη₁
    have h2 : 0 < v₂ * η₂ := mul_pos hv₂ hη₂
    nlinarith
  have hv : v₁ = v₂ := by linarith
  subst hv
  exact ⟨rfl, mul_left_cancel₀ hv₁.ne' ha⟩

end FourMomentOptionPricing.Fiber
