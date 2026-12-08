/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace FourMomentOptionPricing

/-- The expectation of a Gaussian bump in log price only uses square roots and
exponentials. The parameter t is the squared width of the bump. -/
theorem gaussian_bump_expectation (m z : ℝ) (v : NNReal) {t : ℝ} (ht : 0 < t) :
    ∫ x, Real.exp (-(x-z)^2/(2*t)) ∂(gaussianReal m v) =
      Real.sqrt (t / (t+v)) * Real.exp (-(m-z)^2/(2*(t+v))) := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, ht.ne']
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs : 0 < t+v := by positivity
  let w : NNReal := ⟨t*v/(t+v), by positivity⟩
  let c : ℝ := (t*m+v*z)/(t+v)
  have wval : (w:ℝ) = t*v/(t+v) := rfl
  have hw : 0 < (w:ℝ) := wval.symm ▸ div_pos (mul_pos ht hv') hs
  have hw' : w ≠ 0 := (NNReal.coe_pos.mp hw).ne'
  let C := Real.sqrt (t/(t+v))*Real.exp (-(m-z)^2/(2*(t+v)))
  have expo (x : ℝ) :
      -(x-m)^2/(2*v) + -(x-z)^2/(2*t) =
      -(m-z)^2/(2*(t+v)) + -(x-c)^2/(2*w) := by
    rw [wval]
    dsimp [c]
    field_simp [hv'.ne',ht.ne',hs.ne']
    <;> ring
  have normalizer : (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ =
      Real.sqrt (t/(t+v)) * (Real.sqrt (2*Real.pi*(w:ℝ)))⁻¹ := by
    have e : 2*Real.pi*(w:ℝ) = (t/(t+v))*(2*Real.pi*v) := by
      rw [wval]; ring
    rw [e,Real.sqrt_mul (div_nonneg ht.le hs.le)]
    have hroot : Real.sqrt (t/(t+v)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hroot, mul_one]
  have ident (x : ℝ) : gaussianPDFReal m v x * Real.exp (-(x-z)^2/(2*t)) =
      C * gaussianPDFReal c w x := by
    unfold gaussianPDFReal C
    rw [mul_assoc, ← Real.exp_add, expo, Real.exp_add, normalizer]
    ring
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, ident, integral_const_mul, integral_gaussianPDFReal_eq_one c hw', mul_one, C]
  
end FourMomentOptionPricing
