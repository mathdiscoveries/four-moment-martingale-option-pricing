/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.lemmas_01
public import FourMomentOptionPricing.DomWork.lemmas_07

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace FourMomentOptionPricing

theorem jump_overlap_radicals {a : JumpParams} {b : MultiParams}
    (h : signature a.law = signature b.law) :
    let x := -b.J.val
    let y := -a.J.val / x
    let r := b.v.val*b.η.val/x^2
    let t := a.p.val*(1-a.p.val)*y^2
    1/5 < t ∧ t < 9/10 ∧ r = RadicalJump.spread t ∧
      y = RadicalJump.magnitude t ∧ a.p.val = RadicalJump.weight t ∧
      a.v.val = b.v.val+(b.v.val*b.η.val)/8+19*x^2/64-t*x^2 := by
  let x := -b.J.val
  let y := -a.J.val/x
  let u := b.v.val*b.η.val
  let r := u/x^2
  let p := a.p.val
  let t := p*(1-p)*y^2
  have hx : 0 < x := by dsimp [x]; linarith [b.J.2.2]
  have hy : 0 < y := div_pos (by linarith [a.J.2.2]) hx
  have hu : 0 < u := mul_pos (by linarith [b.v.2.1]) (by linarith [b.η.2.1])
  have hr : 0 < r := div_pos hu (sq_pos_of_pos hx)
  have hp : 0 < p := by dsimp [p]; linarith [a.p.2.1]
  have hp' : p < 1/2 := by dsimp [p]; linarith [a.p.2.2]
  have hj := jumpMeasure_moments (v0:=a.v.val) (p:=a.p.val) (J:=a.J.val)
    (by linarith [a.v.2.1]) (by linarith [a.p.2.1]) (by linarith [a.p.2.2])
  have hm := multiScaleMeasure_moments (v:=b.v.val) (η:=b.η.val) (J:=b.J.val)
    (by linarith [b.v.2.1]) (by linarith [b.η.2.1]) (by linarith [b.η.2.2])
  simp only [signature, JumpParams.law, MultiParams.law, hj.2.1, hj.2.2.1, hj.2.2.2,
    hm.2.1, hm.2.2.1, hm.2.2.2, Prod.mk.injEq] at h
  obtain ⟨hv,h3,h4⟩ := h
  have ha : -a.J.val = y*x := (div_mul_cancel₀ _ hx.ne').symm
  have hb : u = r*x^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne')).symm
  change a.v.val+p*(1-p)*(-a.J.val)^2 = b.v.val+u/8+19*x^2/64 at hv
  change -(p*(1-p))*(1-2*p)*(-a.J.val)^3 = -(27*x^3+228*x*u)/256 at h3
  have h4' : (p*(1-p))*(1-6*(p*(1-p)))*(-a.J.val)^4 =
      (-163*x^4+1296*x^2*u+1824*u^2)/2048 := by linarith only [h4]
  rw [ha,hb] at h3 h4'
  have h3' : 256*(p*(1-p))*((1-2*p)*y^3) = 27+228*r := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hx.ne')
    linear_combination -256*h3
  have h4'' : 2048*(p*(1-p))*(1-6*(p*(1-p)))*y^4 =
      -163+1296*r+1824*r^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hx.ne')
    linear_combination 2048*h4'
  obtain ⟨hl,hh,hs,hy',hp''⟩ := RadicalJump.chart hp hp' hy hr h3' h4''
  refine ⟨hl,hh,hs,hy',hp'',?_⟩
  change a.v.val = b.v.val+u/8+19*x^2/64-t*x^2
  rw [ha] at hv
  dsimp [t]
  linarith only [hv]

end FourMomentOptionPricing
