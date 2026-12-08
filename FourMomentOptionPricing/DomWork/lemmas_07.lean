/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.OverlapAlgebra

@[expose] public section

namespace FourMomentOptionPricing.RadicalJump

def A (t : ℝ) := 51984-58368*t
def B (t : ℝ) := 41472*t-12312
def C (t : ℝ) := 131072*t^3-5216*t-729
noncomputable def spread (t : ℝ) :=
  (B t+Real.sqrt ((B t)^2+4*A t*C t))/(2*A t)
noncomputable def asymmetry (t : ℝ) := (27+228*spread t)/(256*t)
noncomputable def magnitude (t : ℝ) := Real.sqrt ((asymmetry t)^2+4*t)
noncomputable def weight (t : ℝ) := (1-asymmetry t/magnitude t)/2

/-- Rescale by the three-regime crash magnitude. The normalized latent crash variance t
eliminates the implicit inverse of the skew-kurtosis ratio. -/
theorem quadratic {t d r : ℝ} (h3 : 256*t*d = 27+228*r)
    (h4 : 2048*t*(d^2-2*t) = -163+1296*r+1824*r^2) :
    A t*r^2-B t*r-C t = 0 := by
  unfold A B C
  linear_combination -(256*t*d+(27+228*r))*h3 + 32*t*h4

private theorem C_pos_of_large {t : ℝ} (ht : 29/100 ≤ t) : 0 < C t := by
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le ht
  unfold C
  ring_nf
  positivity

theorem coefficient_signs {r t : ℝ} (hr : 0 < r)
    (h : A t*r^2-B t*r-C t=0) : 0 < A t ∧ 0 < C t := by
  by_cases ht : 29/100 ≤ t
  · have hc := C_pos_of_large ht
    refine ⟨?_,hc⟩
    by_contra! ha
    have hb : 0 < B t := by unfold A at ha; unfold B; linarith
    linarith only [h, hc, mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg r), mul_pos hb hr]
  · have ha : 0 < A t := by unfold A; linarith
    have hb : B t < 0 := by unfold B; linarith
    exact ⟨ha, by linarith only [h,mul_pos ha (sq_pos_of_pos hr),mul_neg_of_neg_of_pos hb hr]⟩

theorem chart {p y r : ℝ} (hp : 0 < p) (hp' : p < 1/2) (hy : 0 < y) (hr : 0 < r)
    (h3 : 256*(p*(1-p))*((1-2*p)*y^3) = 27+228*r)
    (h4 : 2048*(p*(1-p))*(1-6*(p*(1-p)))*y^4 = -163+1296*r+1824*r^2) :
    let t := p*(1-p)*y^2
    1/5 < t ∧ t < 9/10 ∧ r = spread t ∧ y = magnitude t ∧ p = weight t := by
  let t := p*(1-p)*y^2
  let d := (1-2*p)*y
  have ht : 0 < t := mul_pos (mul_pos hp (by linarith)) (sq_pos_of_pos hy)
  have skew : 256*t*d = 27+228*r := by dsimp [t,d]; linear_combination h3
  have kurt : 2048*t*(d^2-2*t) = -163+1296*r+1824*r^2 := by
    dsimp [t,d]; linear_combination h4
  have eq := quadratic skew kurt
  obtain ⟨ha,hc⟩ := coefficient_signs hr eq
  have hlow : 1/5 < t := by
    by_contra! hsmall
    have hpow : t^2 ≤ (1/5:ℝ)^2 := pow_le_pow_left₀ ht.le hsmall 2
    unfold C at hc
    nlinarith only [hc,hsmall,mul_le_mul_of_nonneg_right hpow ht.le]
  have htop : t < 9/10 := by unfold A at ha; linarith
  have hs : r = spread t := positive_quadratic_root ha hc hr eq
  have hd : d = asymmetry t := by
    unfold asymmetry
    rw [← hs]
    exact (eq_div_iff (by positivity : 256*t ≠ 0)).mpr (by linarith only [skew])
  have mag : y = magnitude t := by
    unfold magnitude
    rw [← hd, show d^2+4*t = y^2 by dsimp [d,t]; ring, Real.sqrt_sq hy.le]
  refine ⟨hlow,htop,hs,mag,?_⟩
  unfold weight
  rw [← mag,← hd]
  dsimp [d]
  field_simp
  <;> ring

end FourMomentOptionPricing.RadicalJump
