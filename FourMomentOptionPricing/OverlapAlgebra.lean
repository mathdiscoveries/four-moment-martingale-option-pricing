/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.Defs

@[expose] public section

noncomputable section
namespace FourMomentOptionPricing

def volatilityA (x : ℝ) := 116736 + 5776*x^2
def volatilityB (x : ℝ) := 233472*x - 82944*x^2 - 1368*x^4
def volatilityC (x : ℝ) := 27648*x^3 + 10432*x^4 - 81*x^6

/-- Elimination of the volatility spread from both cumulant equalities. -/
theorem shared_volatility_quadratic {a x u : ℝ}
    (hs : 3*a^2/2 = (27*x^3+228*x*u)/256)
    (hk : 3*a^2-a^4/8 = (-163*x^4+1296*x^2*u+1824*u^2)/2048) :
    volatilityA x*u^2-volatilityB x*u-volatilityC x = 0 := by
  have h : a^2 = (27*x^3+228*x*u)/384 := by linarith
  rw [show a^4 = (a^2)^2 by ring, h] at hk
  dsimp [volatilityA, volatilityB, volatilityC]
  linear_combination -131072 * hk

theorem positive_quadratic_root {A B C u : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hu : 0 < u) (he : A*u^2-B*u-C = 0) :
    u = (B+Real.sqrt (B^2+4*A*C))/(2*A) := by
  have hc : u*(A*u-B) = C := by linear_combination he
  have h1 : 0 < A*u-B := (mul_pos_iff_of_pos_left hu).mp (hc ▸ hC)
  have h2 : 0 ≤ 2*A*u-B := by nlinarith [mul_pos hA hu]
  have hs : (2*A*u-B)^2 = B^2+4*A*C := by linear_combination 4*A*he
  rw [← hs, Real.sqrt_sq h2]
  field_simp
  ring

/-- The coefficients have the signs needed for the unique positive branch
throughout the crash-magnitude interval of the pricing problem. -/
theorem volatility_coefficients_pos {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < volatilityA x ∧ 0 < volatilityB x ∧ 0 < volatilityC x := by
  have h3 : x^3 ≤ 1 := by simpa using pow_le_pow_left₀ hx.le hx1 3
  constructor
  · dsimp [volatilityA]; positivity
  constructor
  · have eq : volatilityB x = x*(233472-82944*x-1368*x^3) := by
      unfold volatilityB; ring
    rw [eq]; exact mul_pos hx (by linarith)
  · have eq : volatilityC x = x^3*(27648+10432*x-81*x^3) := by
      unfold volatilityC; ring
    rw [eq]; exact mul_pos (by positivity) (by linarith)

theorem shared_volatility_spread {a x u : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hu : 0 < u) (hs : 3*a^2/2 = (27*x^3+228*x*u)/256)
    (hk : 3*a^2-a^4/8 = (-163*x^4+1296*x^2*u+1824*u^2)/2048) :
    u = (volatilityB x + Real.sqrt ((volatilityB x)^2+
      4*volatilityA x*volatilityC x))/(2*volatilityA x) :=
  positive_quadratic_root (volatility_coefficients_pos hx hx1).1
    (volatility_coefficients_pos hx hx1).2.2 hu (shared_volatility_quadratic hs hk)

end FourMomentOptionPricing
namespace FourMomentOptionPricing.JumpChart

def A (r : ℝ) := 27 + 228*r
def B (r : ℝ) := -163 + 1296*r + 1824*r^2
noncomputable def multiRatio (r : ℝ) := B r ^ 3 / (2*A r ^ 4)
noncomputable def jumpRatio (q : ℝ) := (1-6*q)^3 / (q*(1-4*q)^2)

/-- Equal third and fourth cumulants eliminate both crash scales.
Here x and y are the positive multi-scale and jump crash magnitudes. -/
theorem invariant_eq {x y p r : ℝ} (hx : 0 < x)
    (hp : 0 < p) (hp' : p < 1/2) (hr : 0 ≤ r)
    (h₃ : p*(1-p)*(1-2*p)*y^3 = (27*x^3+228*x*(r*x^2))/256)
    (h₄ : p*(1-p)*(1-6*(p*(1-p)))*y^4 =
      (-163*x^4+1296*x^2*(r*x^2)+1824*(r*x^2)^2)/2048) :
    multiRatio r = jumpRatio (p*(1-p)) := by
  let q := p*(1-p)
  have hq : 0 < q := mul_pos hp (by linarith)
  have hA : 0 < A r := by unfold A; positivity
  have h4q : 1-4*q = (1-2*p)^2 := by dsimp [q]; ring
  have h3 : A r * x^3 = 256*q*(1-2*p)*y^3 := by
    dsimp [A,q]; linarith only [show (27+228*r)*x^3 = 256*(p*(1-p)*(1-2*p)*y^3) by
      rw [h₃]; ring]
  have h4 : B r * x^4 = 2048*q*(1-6*q)*y^4 := by
    dsimp [B,q]; linarith only [show (-163+1296*r+1824*r^2)*x^4 =
      2048*(p*(1-p)*(1-6*(p*(1-p)))*y^4) by rw [h₄]; ring]
  change B r^3 / (2*A r^4) = (1-6*q)^3/(q*(1-4*q)^2)
  rw [h4q]
  have hn : 1-2*p ≠ 0 := by linarith
  field_simp [hA.ne',hq.ne',hn]
  apply mul_right_cancel₀ (pow_ne_zero 12 hx.ne')
  linear_combination (norm := ring_nf) q*(1-2*p)^4 * congrArg (fun z : ℝ => z^3) h4 -
    2*(1-6*q)^3 * congrArg (fun z : ℝ => z^4) h3

/-- Numerator of the derivative after canceling the positive denominator. -/
theorem multi_derivative_numerator (r : ℝ) :
    3*(1296+3648*r)*A r-4*228*B r = 253632+831744*r^2 := by
  unfold A B; ring

theorem multiRatio_deriv {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt multiRatio
      (B r^2*(253632+831744*r^2)/(2*A r^5)) r := by
  have ha : HasDerivAt A 228 r := by
    change HasDerivAt (fun t : ℝ => 27+228*t) 228 r
    convert (((hasDerivAt_id r).const_mul 228).const_add 27) using 1 <;> first | rfl | norm_num
  have hb : HasDerivAt B (1296+3648*r) r := by
    change HasDerivAt (fun t : ℝ => -163+1296*t+1824*t^2) _ r
    convert (((hasDerivAt_id r).const_mul 1296).const_add (-163)).add
      (((hasDerivAt_id r).pow 2).const_mul 1824) using 1 <;> first | rfl | (simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hA : 0 < A r := by unfold A; positivity
  convert (hb.pow 3).div ((ha.pow 4).const_mul 2) (show 2*(A^4) r ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hA.ne')) using 1 <;> try rfl
  rw [← multi_derivative_numerator]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp

theorem jumpRatio_deriv {q : ℝ} (hq : 0 < q) (hq' : q < 1/4) :
    HasDerivAt jumpRatio
      (-((1-6*q)^2)/(q^2*(1-4*q)^3)) q := by
  have h4 : 0 < 1-4*q := by linarith
  have hn (c : ℝ) : HasDerivAt (fun t : ℝ => 1-c*t) (-c) q := by
    simpa using (((hasDerivAt_id q).const_mul c).const_sub 1)
  convert ((hn 6).pow 3).div ((hasDerivAt_id q).mul ((hn 4).pow 2)) (show q*(1-4*q)^2 ≠ 0 from mul_ne_zero hq.ne' (pow_ne_zero _ h4.ne')) using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.mul_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

end FourMomentOptionPricing.JumpChart
