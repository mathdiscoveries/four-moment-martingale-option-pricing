/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.M2GMCore

@[expose] public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

set_option maxHeartbeats 1000000

namespace FourMomentOptionPricing

/-! # Universal Hamburger-Cone Realizability for M2GM Operators

This module proves that BOTH `m2gmJumpMeasure` and `m2gmMeasure`:
1. Satisfy `IsMartingaleLaw` at EVERY point `(v, m3, m4)` of the Hamburger moment cone
   `0 < v ∧ m3 ^ 2 / v + v ^ 2 ≤ m4`;
2. Realize the EXACT central moments `logVar μ = v ∧ logM3 μ = m3 ∧ logM4 μ = m4`
   everywhere in the Hamburger cone (zero fallback to Black-Scholes).
-/

/-! ## Black-Scholes Gaussian Moments -/

lemma bsMeasure_moments {v : ℝ} (hv : 0 ≤ v) :
    logVar (bsMeasure (Real.toNNReal v)) = v ∧
    logM3 (bsMeasure (Real.toNNReal v)) = 0 ∧
    logM4 (bsMeasure (Real.toNNReal v)) = 3 * v ^ 2 := by
  have hmean : logMean (bsMeasure (Real.toNNReal v)) = -v / 2 := by
    unfold logMean bsMeasure
    rw [integral_id_gaussianReal, Real.coe_toNNReal v hv]
  refine ⟨?_, ?_, ?_⟩
  · unfold logVar
    rw [hmean]
    unfold bsMeasure
    rw [(integral_sub_pow_gaussianReal _ _ _).2.1, Real.coe_toNNReal v hv]
    ring
  · unfold logM3
    rw [hmean]
    unfold bsMeasure
    rw [(integral_sub_pow_gaussianReal _ _ _).2.2.1, Real.coe_toNNReal v hv]
    ring
  · unfold logM4
    rw [hmean]
    unfold bsMeasure
    rw [(integral_sub_pow_gaussianReal _ _ _).2.2.2, Real.coe_toNNReal v hv]
    ring

/-! ## Symmetric Leptokurtic Builder (`m3 = 0, k4 > 0`) -/

lemma symLeptoMeasure_isMartingaleLaw {v k4 p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMartingaleLaw (symLeptoMeasure v k4 p) :=
  mix2Martingale_isMartingaleLaw hp0 hp1 _ _ _ _

lemma symLeptoMeasure_half_eq (v k4 : ℝ) :
    symLeptoMeasure v k4 (1 / 2) =
      mix2Martingale (1 / 2) 0 0 (v - Real.sqrt (k4 / 3)) (v + Real.sqrt (k4 / 3)) := by
  unfold symLeptoMeasure
  dsimp only
  have hΔ : Real.sqrt (k4 / (3 * (1 / 2 : ℝ) * (1 - 1 / 2))) = 2 * Real.sqrt (k4 / 3) := by
    have hEq : k4 / (3 * (1 / 2 : ℝ) * (1 - 1 / 2)) = (2 : ℝ) ^ 2 * (k4 / 3) := by ring
    rw [hEq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hΔ]
  congr 1 <;> ring

lemma symLeptoMeasure_moments {v k4 p : ℝ} (hv : 0 < v) (hk4 : 0 < k4)
    (hp0 : 0 < p) (hp1 : p < 1) (hfeas : p * k4 ≤ 3 * (1 - p) * v ^ 2) :
    logVar (symLeptoMeasure v k4 p) = v ∧
    logM3 (symLeptoMeasure v k4 p) = 0 ∧
    logM4 (symLeptoMeasure v k4 p) = 3 * v ^ 2 + k4 := by
  unfold symLeptoMeasure
  dsimp only
  set Δ : ℝ := Real.sqrt (k4 / (3 * p * (1 - p)))
  have h1p : 0 < 1 - p := by linarith
  have hden : 0 < 3 * p * (1 - p) := by positivity
  have hΔ_nonneg : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔ_sq : Δ ^ 2 = k4 / (3 * p * (1 - p)) :=
    Real.sq_sqrt (div_nonneg hk4.le hden.le)
  have hv₁ : 0 ≤ v - p * Δ := by
    have hsq : (p * Δ) ^ 2 ≤ v ^ 2 := by
      have hid : (p * Δ) ^ 2 = (p * k4) / (3 * (1 - p)) := by
        rw [mul_pow, hΔ_sq]
        field_simp [hp0.ne', h1p.ne']
      rw [hid]
      exact (div_le_iff₀ (by linarith : 0 < 3 * (1 - p))).mpr (by linarith [hfeas])
    have hpΔ : 0 ≤ p * Δ := mul_nonneg hp0.le hΔ_nonneg
    nlinarith
  have hv₂ : 0 ≤ v + (1 - p) * Δ := by
    have : 0 ≤ (1 - p) * Δ := mul_nonneg h1p.le hΔ_nonneg
    linarith
  obtain ⟨_, hvar, hm3, hm4⟩ :=
    mix2Martingale_moments (μ₁ := 0) (μ₂ := 0) hp0.le hp1.le hv₁ hv₂ (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [hvar]; ring
  · rw [hm3]; ring
  · rw [hm4]
    have hsimp :
        (1 - p) * (0 ^ 4 + 6 * 0 ^ 2 * (v - p * Δ) + 3 * (v - p * Δ) ^ 2) +
        p * (0 ^ 4 + 6 * 0 ^ 2 * (v + (1 - p) * Δ) + 3 * (v + (1 - p) * Δ) ^ 2) =
          3 * v ^ 2 + 3 * p * (1 - p) * Δ ^ 2 := by ring
    rw [hsimp, hΔ_sq, mul_div_cancel₀ k4 hden.ne']

/-! ## Symmetric Platykurtic Builder (`m3 = 0, -2 v^2 ≤ k4 < 0`) -/

lemma symPlatyMeasure_isMartingaleLaw (v k4 : ℝ) :
    IsMartingaleLaw (symPlatyMeasure v k4) :=
  mix2Martingale_isMartingaleLaw (by norm_num) (by norm_num) _ _ _ _

lemma symPlatyMeasure_moments {v k4 : ℝ} (hv : 0 < v) (hk4_neg : k4 < 0)
    (hH : -2 * v ^ 2 ≤ k4) :
    logVar (symPlatyMeasure v k4) = v ∧
    logM3 (symPlatyMeasure v k4) = 0 ∧
    logM4 (symPlatyMeasure v k4) = 3 * v ^ 2 + k4 := by
  unfold symPlatyMeasure
  dsimp only
  set u : ℝ := Real.sqrt (-k4 / 2)
  set s : ℝ := Real.sqrt u
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = -k4 / 2 := Real.sq_sqrt (by linarith)
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_nonneg
  have hv0 : 0 ≤ v - u := by nlinarith
  obtain ⟨_, hvar, hm3, hm4⟩ :=
    mix2Martingale_moments (μ₁ := -s) (μ₂ := s) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      hv0 hv0 (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [hvar]
    have hsimp : (1 - (1 / 2 : ℝ)) * ((-s) ^ 2 + (v - u)) +
        (1 / 2 : ℝ) * (s ^ 2 + (v - u)) = s ^ 2 + (v - u) := by ring
    rw [hsimp, hs_sq]; ring
  · rw [hm3]; ring
  · rw [hm4]
    have hsimp :
        (1 - (1 / 2 : ℝ)) * ((-s) ^ 4 + 6 * (-s) ^ 2 * (v - u) + 3 * (v - u) ^ 2) +
        (1 / 2 : ℝ) * (s ^ 4 + 6 * s ^ 2 * (v - u) + 3 * (v - u) ^ 2) =
          (s ^ 2) ^ 2 + 6 * s ^ 2 * (v - u) + 3 * (v - u) ^ 2 := by ring
    rw [hsimp, hs_sq]
    linarith [hu_sq]

/-! ## Asymmetric Jump-Skew Builder (`m3 ≠ 0`) -/

lemma skewJumpMeasure_params {k4 m3 : ℝ} (hm3 : m3 ≠ 0) :
    let u := depressedCubicRoot 2 k4 (m3 ^ 2)
    let q := u ^ 3 / (4 * u ^ 3 + m3 ^ 2)
    let p := (1 - Real.sqrt (1 - 4 * q)) / 2
    0 < u ∧ 2 * u ^ 3 + k4 * u = m3 ^ 2 ∧
    0 < q ∧ q < 1 / 4 ∧ 1 - 4 * q = m3 ^ 2 / (4 * u ^ 3 + m3 ^ 2) ∧
    0 < p ∧ p < 1 / 2 ∧ p * (1 - p) = q ∧ 1 - 2 * p = Real.sqrt (1 - 4 * q) := by
  have hm3_sq : 0 < m3 ^ 2 := sq_pos_of_ne_zero hm3
  set u := depressedCubicRoot 2 k4 (m3 ^ 2)
  have hu_pos : 0 < u := depressedCubicRoot_pos (by norm_num) hm3_sq
  have hu_root : depressedCubic 2 k4 (m3 ^ 2) u = 0 := depressedCubicRoot_eq (by norm_num) hm3_sq
  have hu_eq : 2 * u ^ 3 + k4 * u = m3 ^ 2 := by
    unfold depressedCubic at hu_root; linarith
  have hden : 0 < 4 * u ^ 3 + m3 ^ 2 := by positivity
  set q := u ^ 3 / (4 * u ^ 3 + m3 ^ 2)
  have hq_pos : 0 < q := div_pos (by positivity) hden
  have h1m4q : 1 - 4 * q = m3 ^ 2 / (4 * u ^ 3 + m3 ^ 2) := by
    simp only [q]
    field_simp [hden.ne']
    ring
  have h1m4q_pos : 0 < 1 - 4 * q := by rw [h1m4q]; positivity
  have hq_lt : q < 1 / 4 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * q) := Real.sqrt_pos.mpr h1m4q_pos
  have hsqrt_sq : (Real.sqrt (1 - 4 * q)) ^ 2 = 1 - 4 * q := Real.sq_sqrt h1m4q_pos.le
  have hsqrt_lt : Real.sqrt (1 - 4 * q) < 1 := by nlinarith
  set p := (1 - Real.sqrt (1 - 4 * q)) / 2
  have hp_pos : 0 < p := by simp only [p]; linarith
  have hp_lt : p < 1 / 2 := by simp only [p]; linarith
  have hpq : p * (1 - p) = q := by
    have : p * (1 - p) = (1 - (Real.sqrt (1 - 4 * q)) ^ 2) / 4 := by simp only [p]; ring
    rw [this, hsqrt_sq]; ring
  have h1m2p : 1 - 2 * p = Real.sqrt (1 - 4 * q) := by simp only [p]; ring
  exact ⟨hu_pos, hu_eq, hq_pos, hq_lt, h1m4q, hp_pos, hp_lt, hpq, h1m2p⟩

lemma skewJumpMeasure_isMartingaleLaw {v k4 m3 : ℝ} (hm3 : m3 ≠ 0) :
    IsMartingaleLaw (skewJumpMeasure v k4 m3) := by
  unfold skewJumpMeasure
  obtain ⟨_, _, _, _, _, hp_pos, hp_lt, _, _⟩ := skewJumpMeasure_params (k4 := k4) hm3
  exact mix2Martingale_isMartingaleLaw hp_pos.le (by linarith) _ _ _ _

lemma skewJumpMeasure_moments {v k4 m3 : ℝ} (hv : 0 < v) (hm3 : m3 ≠ 0)
    (hH : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2)) :
    logVar (skewJumpMeasure v k4 m3) = v ∧
    logM3 (skewJumpMeasure v k4 m3) = m3 ∧
    logM4 (skewJumpMeasure v k4 m3) = 3 * v ^ 2 + k4 := by
  unfold skewJumpMeasure
  dsimp only
  have hm3_sq : 0 < m3 ^ 2 := sq_pos_of_ne_zero hm3
  obtain ⟨hu_pos, hu_eq, hq_pos, hq_lt, h1m4q, hp_pos, hp_lt, hpq, h1m2p⟩ :=
    skewJumpMeasure_params (k4 := k4) hm3
  set u := depressedCubicRoot 2 k4 (m3 ^ 2)
  set v0 := v - u
  set q := u ^ 3 / (4 * u ^ 3 + m3 ^ 2)
  set p := (1 - Real.sqrt (1 - 4 * q)) / 2
  set sgn : ℝ := if m3 < 0 then -1 else 1
  set d := sgn * Real.sqrt (u / q)
  have hu_le_v : u ≤ v := by
    apply depressedCubicRoot_le (by norm_num) hm3_sq hv
    unfold depressedCubic
    linarith
  have hv0 : 0 ≤ v0 := by simp only [v0]; linarith
  have hden : 0 < 4 * u ^ 3 + m3 ^ 2 := by positivity
  have hsgn_sq : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hsqrt_uq_pos : 0 < Real.sqrt (u / q) := Real.sqrt_pos.mpr (div_pos hu_pos hq_pos)
  have hd_sq : d ^ 2 = u / q := by
    simp only [d]
    rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt (div_nonneg hu_pos.le hq_pos.le)]
  obtain ⟨_, hvar, hm3_eq, hm4_eq⟩ :=
    mix2Martingale_moments (μ₁ := -p * d) (μ₂ := (1 - p) * d) hp_pos.le (by linarith) hv0 hv0
      (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [hvar]
    have hsimp : (1 - p) * ((-p * d) ^ 2 + v0) + p * (((1 - p) * d) ^ 2 + v0) =
        v0 + p * (1 - p) * d ^ 2 := by ring
    rw [hsimp, hpq, hd_sq, mul_div_cancel₀ u hq_pos.ne']
    simp only [v0]; ring
  · rw [hm3_eq]
    have hsimp :
        (1 - p) * ((-p * d) ^ 3 + 3 * (-p * d) * v0) +
        p * (((1 - p) * d) ^ 3 + 3 * ((1 - p) * d) * v0) =
          p * (1 - p) * (1 - 2 * p) * d ^ 3 := by ring
    rw [hsimp]
    set M := p * (1 - p) * (1 - 2 * p) * d ^ 3
    have h1m4q_pos : 0 < 1 - 4 * q := by linarith
    have hM_sq : M ^ 2 = m3 ^ 2 := by
      have h1 : M ^ 2 = (p * (1 - p)) ^ 2 * (1 - 2 * p) ^ 2 * (d ^ 2) ^ 3 := by
        simp only [M]; ring
      rw [h1, hpq, h1m2p, Real.sq_sqrt h1m4q_pos.le, hd_sq, h1m4q]
      have hq_def : q = u ^ 3 / (4 * u ^ 3 + m3 ^ 2) := rfl
      rw [hq_def]
      field_simp [hden.ne', hu_pos.ne']
    have h1m2p_pos : 0 < 1 - 2 * p := by linarith
    by_cases hneg : m3 < 0
    · have hsgn_val : sgn = -1 := if_pos hneg
      have hd_neg : d < 0 := by simp only [d, hsgn_val]; linarith
      have hd3_neg : d ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hd_neg
      have hM_neg : M < 0 := by
        simp only [M]
        rw [hpq]
        exact mul_neg_of_pos_of_neg (mul_pos hq_pos h1m2p_pos) hd3_neg
      nlinarith
    · have hm3_pos : 0 < m3 := lt_of_le_of_ne (le_of_not_gt hneg) hm3.symm
      have hsgn_val : sgn = 1 := if_neg hneg
      have hd_pos : 0 < d := by simp only [d, hsgn_val, one_mul]; exact hsqrt_uq_pos
      have hM_pos : 0 < M := by
        simp only [M]
        rw [hpq]
        exact mul_pos (mul_pos hq_pos h1m2p_pos) (pow_pos hd_pos 3)
      nlinarith
  · rw [hm4_eq]
    have hsimp :
        (1 - p) * ((-p * d) ^ 4 + 6 * (-p * d) ^ 2 * v0 + 3 * v0 ^ 2) +
        p * (((1 - p) * d) ^ 4 + 6 * ((1 - p) * d) ^ 2 * v0 + 3 * v0 ^ 2) =
          3 * v0 ^ 2 + 6 * v0 * (p * (1 - p) * d ^ 2) +
          p * (1 - p) * (1 - 3 * (p * (1 - p))) * (d ^ 2) ^ 2 := by ring
    rw [hsimp, hpq, hd_sq]
    have hq_def : q = u ^ 3 / (4 * u ^ 3 + m3 ^ 2) := rfl
    have halg :
        3 * v0 ^ 2 + 6 * v0 * (q * (u / q)) + q * (1 - 3 * q) * (u / q) ^ 2 =
          3 * v ^ 2 + (m3 ^ 2 - 2 * u ^ 3) / u := by
      simp only [v0]
      rw [hq_def]
      field_simp [hden.ne', hu_pos.ne']
      ring
    rw [halg]
    have hnum : m3 ^ 2 - 2 * u ^ 3 = k4 * u := by linarith
    rw [hnum, mul_div_cancel_right₀ k4 hu_pos.ne']

/-! ## Asymmetric Equal-Weight SV+Shift Builder (`m3 ≠ 0`) -/

lemma skewSVMeasure_isMartingaleLaw (v k4 m3 : ℝ) :
    IsMartingaleLaw (skewSVMeasure v k4 m3) :=
  mix2Martingale_isMartingaleLaw (by norm_num) (by norm_num) _ _ _ _

lemma skewSVMeasure_moments {v k4 m3 : ℝ} (hm3 : m3 ≠ 0)
    (hfeas : depressedCubicRoot 6 (3 * k4) (m3 ^ 2) +
      |m3 / (3 * Real.sqrt (depressedCubicRoot 6 (3 * k4) (m3 ^ 2)))| ≤ v) :
    logVar (skewSVMeasure v k4 m3) = v ∧
    logM3 (skewSVMeasure v k4 m3) = m3 ∧
    logM4 (skewSVMeasure v k4 m3) = 3 * v ^ 2 + k4 := by
  unfold skewSVMeasure
  dsimp only
  have hm3_sq : 0 < m3 ^ 2 := sq_pos_of_ne_zero hm3
  set u := depressedCubicRoot 6 (3 * k4) (m3 ^ 2)
  set s := Real.sqrt u
  set h := m3 / (3 * s)
  have hu_pos : 0 < u := depressedCubicRoot_pos (by norm_num) hm3_sq
  have hu_root : depressedCubic 6 (3 * k4) (m3 ^ 2) u = 0 :=
    depressedCubicRoot_eq (by norm_num) hm3_sq
  have hu_eq : 6 * u ^ 3 + 3 * k4 * u = m3 ^ 2 := by
    unfold depressedCubic at hu_root; linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hv₁ : 0 ≤ v - u - h := by
    have : h ≤ |h| := le_abs_self h
    linarith
  have hv₂ : 0 ≤ v - u + h := by
    have : -h ≤ |h| := neg_le_abs h
    linarith
  obtain ⟨_, hvar, hm3_eq, hm4_eq⟩ :=
    mix2Martingale_moments (μ₁ := -s) (μ₂ := s) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      hv₁ hv₂ (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [hvar]
    have hsimp :
        (1 - (1 / 2 : ℝ)) * ((-s) ^ 2 + (v - u - h)) +
        (1 / 2 : ℝ) * (s ^ 2 + (v - u + h)) = s ^ 2 + (v - u) := by ring
    rw [hsimp, hs_sq]; ring
  · rw [hm3_eq]
    have hsimp :
        (1 - (1 / 2 : ℝ)) * ((-s) ^ 3 + 3 * (-s) * (v - u - h)) +
        (1 / 2 : ℝ) * (s ^ 3 + 3 * s * (v - u + h)) = 3 * s * h := by ring
    rw [hsimp]
    simp only [h]
    field_simp [hs_pos.ne']
  · rw [hm4_eq]
    have hsimp :
        (1 - (1 / 2 : ℝ)) * ((-s) ^ 4 + 6 * (-s) ^ 2 * (v - u - h) + 3 * (v - u - h) ^ 2) +
        (1 / 2 : ℝ) * (s ^ 4 + 6 * s ^ 2 * (v - u + h) + 3 * (v - u + h) ^ 2) =
          (s ^ 2) ^ 2 + 6 * s ^ 2 * (v - u) + 3 * (v - u) ^ 2 + 3 * h ^ 2 := by ring
    rw [hsimp, hs_sq]
    have hh_sq : 3 * h ^ 2 = m3 ^ 2 / (3 * u) := by
      simp only [h]
      rw [div_pow, mul_pow, hs_sq]
      field_simp [hu_pos.ne']
    rw [hh_sq]
    have hnum : m3 ^ 2 - 6 * u ^ 3 = 3 * k4 * u := by linarith
    have halg :
        u ^ 2 + 6 * u * (v - u) + 3 * (v - u) ^ 2 + m3 ^ 2 / (3 * u) =
          3 * v ^ 2 + (m3 ^ 2 - 6 * u ^ 3) / (3 * u) := by
      field_simp [hu_pos.ne']
      ring
    rw [halg, hnum]
    field_simp [hu_pos.ne']

/-! ## Universal Hamburger-Cone Theorems -/

/-- Exact martingale law for `m2gmJumpMeasure` across the entire Hamburger moment cone. -/
theorem m2gmJumpMeasure_isMartingaleLaw {v m3 m4 : ℝ} (hv : 0 < v)
    (_hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    IsMartingaleLaw (m2gmJumpMeasure v m3 m4) := by
  unfold m2gmJumpMeasure
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  by_cases hm3 : m3 ≠ 0
  · rw [if_pos hm3]
    exact skewJumpMeasure_isMartingaleLaw hm3
  · rw [if_neg hm3]
    by_cases hk0 : k4 = 0
    · rw [if_pos hk0]
      exact bsMeasure_isMartingaleLaw _
    · rw [if_neg hk0]
      by_cases hkpos : 0 < k4
      · rw [if_pos hkpos]
        have hden : 0 < 3 * v ^ 2 + 2 * k4 := by positivity
        have hp0 : 0 ≤ 3 * v ^ 2 / (3 * v ^ 2 + 2 * k4) := by positivity
        have hp1 : 3 * v ^ 2 / (3 * v ^ 2 + 2 * k4) ≤ 1 := by
          rw [div_le_one hden]; linarith
        exact symLeptoMeasure_isMartingaleLaw hp0 hp1
      · rw [if_neg hkpos]
        exact symPlatyMeasure_isMartingaleLaw v k4

/-- Universal exact 4-moment realizability for `m2gmJumpMeasure` across the entire Hamburger cone. -/
theorem m2gmJumpMeasure_moments {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    logVar (m2gmJumpMeasure v m3 m4) = v ∧
    logM3 (m2gmJumpMeasure v m3 m4) = m3 ∧
    logM4 (m2gmJumpMeasure v m3 m4) = m4 := by
  unfold m2gmJumpMeasure
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  have hm4_eq : 3 * v ^ 2 + k4 = m4 := by simp only [k4]; ring
  by_cases hm3 : m3 ≠ 0
  · rw [if_pos hm3]
    have hH' : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hH hv.le
      have hcancel : v * (m3 ^ 2 / v + v ^ 2) = m3 ^ 2 + v ^ 3 := by
        field_simp [hv.ne']
      rw [hcancel] at hmul
      simp only [k4]; nlinarith
    obtain ⟨h1, h2, h3⟩ := skewJumpMeasure_moments hv hm3 hH'
    exact ⟨h1, h2, h3.trans hm4_eq⟩
  · rw [if_neg hm3]
    have hm3_zero : m3 = 0 := not_ne_iff.mp hm3
    by_cases hk0 : k4 = 0
    · rw [if_pos hk0]
      obtain ⟨h1, h2, h3⟩ := bsMeasure_moments hv.le
      refine ⟨h1, h2.trans hm3_zero.symm, ?_⟩
      rw [h3]; linarith [hm4_eq, hk0]
    · rw [if_neg hk0]
      by_cases hkpos : 0 < k4
      · rw [if_pos hkpos]
        set p := 3 * v ^ 2 / (3 * v ^ 2 + 2 * k4)
        have hden : 0 < 3 * v ^ 2 + 2 * k4 := by positivity
        have hp0 : 0 < p := by positivity
        have hp1 : p < 1 := by simp only [p]; rw [div_lt_one hden]; linarith
        have hfeas : p * k4 ≤ 3 * (1 - p) * v ^ 2 := by
          have h1mp : 1 - p = 2 * k4 / (3 * v ^ 2 + 2 * k4) := by
            simp only [p]; field_simp [hden.ne']; ring
          rw [h1mp]
          simp only [p]
          have hdiff :
              3 * (2 * k4 / (3 * v ^ 2 + 2 * k4)) * v ^ 2 -
              3 * v ^ 2 / (3 * v ^ 2 + 2 * k4) * k4 =
                3 * v ^ 2 * k4 / (3 * v ^ 2 + 2 * k4) := by
            field_simp [hden.ne']; ring
          have hpos : 0 ≤ 3 * v ^ 2 * k4 / (3 * v ^ 2 + 2 * k4) := by positivity
          linarith
        obtain ⟨h1, h2, h3⟩ := symLeptoMeasure_moments hv hkpos hp0 hp1 hfeas
        exact ⟨h1, h2.trans hm3_zero.symm, h3.trans hm4_eq⟩
      · rw [if_neg hkpos]
        have hk_neg : k4 < 0 := lt_of_le_of_ne (le_of_not_gt hkpos) hk0
        have hH_platy : -2 * v ^ 2 ≤ k4 := by
          rw [hm3_zero] at hH
          simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add] at hH
          simp only [k4]; linarith
        obtain ⟨h1, h2, h3⟩ := symPlatyMeasure_moments hv hk_neg hH_platy
        exact ⟨h1, h2.trans hm3_zero.symm, h3.trans hm4_eq⟩

/-- Exact martingale law for `m2gmMeasure` across the entire Hamburger moment cone. -/
theorem m2gmMeasure_isMartingaleLaw {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    IsMartingaleLaw (m2gmMeasure v m3 m4) := by
  unfold m2gmMeasure
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  by_cases hm3 : m3 ≠ 0
  · rw [if_pos hm3]
    by_cases hfeas : depressedCubicRoot 6 (3 * k4) (m3 ^ 2) +
        |m3 / (3 * Real.sqrt (depressedCubicRoot 6 (3 * k4) (m3 ^ 2)))| ≤ v
    · rw [if_pos hfeas]
      exact skewSVMeasure_isMartingaleLaw v k4 m3
    · rw [if_neg hfeas]
      exact m2gmJumpMeasure_isMartingaleLaw hv hH
  · rw [if_neg hm3]
    by_cases hsym : 0 < k4 ∧ k4 ≤ 3 * v ^ 2
    · rw [if_pos hsym]
      exact symLeptoMeasure_isMartingaleLaw (by norm_num) (by norm_num)
    · rw [if_neg hsym]
      exact m2gmJumpMeasure_isMartingaleLaw hv hH

/-- Universal exact 4-moment realizability for `m2gmMeasure` across the entire Hamburger cone. -/
theorem m2gmMeasure_moments {v m3 m4 : ℝ} (hv : 0 < v)
    (hH : m3 ^ 2 / v + v ^ 2 ≤ m4) :
    logVar (m2gmMeasure v m3 m4) = v ∧
    logM3 (m2gmMeasure v m3 m4) = m3 ∧
    logM4 (m2gmMeasure v m3 m4) = m4 := by
  unfold m2gmMeasure
  dsimp only
  set k4 := m4 - 3 * v ^ 2
  have hm4_eq : 3 * v ^ 2 + k4 = m4 := by simp only [k4]; ring
  by_cases hm3 : m3 ≠ 0
  · rw [if_pos hm3]
    by_cases hfeas : depressedCubicRoot 6 (3 * k4) (m3 ^ 2) +
        |m3 / (3 * Real.sqrt (depressedCubicRoot 6 (3 * k4) (m3 ^ 2)))| ≤ v
    · rw [if_pos hfeas]
      obtain ⟨h1, h2, h3⟩ := skewSVMeasure_moments hm3 hfeas
      exact ⟨h1, h2, h3.trans hm4_eq⟩
    · rw [if_neg hfeas]
      exact m2gmJumpMeasure_moments hv hH
  · rw [if_neg hm3]
    have hm3_zero : m3 = 0 := not_ne_iff.mp hm3
    by_cases hsym : 0 < k4 ∧ k4 ≤ 3 * v ^ 2
    · rw [if_pos hsym]
      have hfeas : (1 / 2 : ℝ) * k4 ≤ 3 * (1 - 1 / 2) * v ^ 2 := by linarith [hsym.2]
      obtain ⟨h1, h2, h3⟩ :=
        symLeptoMeasure_moments hv hsym.1 (by norm_num) (by norm_num) hfeas
      exact ⟨h1, h2.trans hm3_zero.symm, h3.trans hm4_eq⟩
    · rw [if_neg hsym]
      exact m2gmJumpMeasure_moments hv hH

/-! ## Construction 3: Globally Regularized Coupled-Cubic M2GM Realizability -/

lemma regS2_props {r : ℝ} (hr : 0 < r) :
    let s2 := regS2 r
    let s1 := 1 / s2
    let p := s1 / (s1 + s2)
    0 < s2 ∧ 0 < s1 ∧ s1 * s2 = 1 ∧ s2 - s1 = r ∧
    r < s2 ∧ s2 ≤ r + 1 ∧ s1 < 1 / r ∧
    0 < p ∧ p < 1 / 2 ∧ 1 - p = s2 / (s1 + s2) := by
  dsimp only
  set s2 := regS2 r
  set s1 := 1 / s2
  set p := s1 / (s1 + s2)
  have hrad_pos : 0 < r ^ 2 + 4 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (r ^ 2 + 4) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_sq : (Real.sqrt (r ^ 2 + 4)) ^ 2 = r ^ 2 + 4 := Real.sq_sqrt hrad_pos.le
  have hs2_pos : 0 < s2 := by simp only [s2, regS2]; linarith
  have hs1_pos : 0 < s1 := div_pos one_pos hs2_pos
  have hs1s2 : s1 * s2 = 1 := one_div_mul_cancel hs2_pos.ne'
  have hquad : s2 ^ 2 - r * s2 - 1 = 0 := by
    simp only [s2, regS2]
    linear_combination hsqrt_sq / 4
  have hs21 : s2 - s1 = r := by
    simp only [s1]
    field_simp [hs2_pos.ne']
    linarith
  have hr_lt_s2 : r < s2 := by linarith
  have hs2_le : s2 ≤ r + 1 := by
    have hsqrt_le : Real.sqrt (r ^ 2 + 4) ≤ r + 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    simp only [s2, regS2]; linarith
  have hs1_lt : s1 < 1 / r := one_div_lt_one_div_of_lt hr hr_lt_s2
  have hD : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hp_pos : 0 < p := div_pos hs1_pos hD
  have hp_lt : p < 1 / 2 := by
    simp only [p]
    rw [div_lt_iff₀ hD]
    linarith
  have h1mp : 1 - p = s2 / (s1 + s2) := by
    simp only [p]
    field_simp [hD.ne']
    ring
  exact ⟨hs2_pos, hs1_pos, hs1s2, hs21, hr_lt_s2, hs2_le, hs1_lt, hp_pos, hp_lt, h1mp⟩

lemma skewRegMeasure_params {v k4 m3 : ℝ} (hv : 0 < v) (hm3 : m3 ≠ 0)
    (hH : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2)) :
    let uStar := depressedCubicRoot 2 k4 (m3 ^ 2)
    let lam := regLam v k4 m3
    let u := regU v k4 m3
    let r := regR v k4 m3
    (0 < uStar ∧ uStar ≤ v ∧ 2 * uStar ^ 3 + k4 * uStar = m3 ^ 2) ∧
    (0 < lam ∧ lam ≤ 1 ∧ uStar / (3 * v - 2 * uStar) ≤ lam) ∧
    (0 < u ∧ u ≤ uStar ∧ uStar ≤ 3 * u ∧
      6 * u ^ 3 + 3 * k4 * u = (1 + 4 * lam - 2 * lam ^ 2) * m3 ^ 2) ∧
    0 < r ∧
    0 ≤ v - u - (1 / regS2 r) * ((1 - lam) * (|m3| / Real.sqrt u) / 3) ∧
    0 ≤ regV2 v k4 m3 := by
  dsimp only
  have hm3_sq : 0 < m3 ^ 2 := sq_pos_of_ne_zero hm3
  have hm3_abs : 0 < |m3| := abs_pos.mpr hm3
  set uStar := depressedCubicRoot 2 k4 (m3 ^ 2)
  have huStar_pos : 0 < uStar := depressedCubicRoot_pos (by norm_num) hm3_sq
  have huStar_root : depressedCubic 2 k4 (m3 ^ 2) uStar = 0 :=
    depressedCubicRoot_eq (by norm_num) hm3_sq
  have huStar_eq : 2 * uStar ^ 3 + k4 * uStar = m3 ^ 2 := by
    unfold depressedCubic at huStar_root; linarith
  have huStar_le_v : uStar ≤ v := by
    apply depressedCubicRoot_le (by norm_num) hm3_sq hv
    unfold depressedCubic
    linarith
  have hdenStar : 0 < 3 * v - 2 * uStar := by linarith
  set lamMin := uStar / (3 * v - 2 * uStar)
  have hlamMin_pos : 0 < lamMin := div_pos huStar_pos hdenStar
  have hlamMin_le : lamMin ≤ 1 := by
    simp only [lamMin]
    rw [div_le_one hdenStar]
    linarith
  set lam := regLam v k4 m3
  have hlamMin_le_lam : lamMin ≤ lam := by
    simp only [lam, regLam, lamMin]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlamMin_pos hlamMin_le_lam
  have hlam_le : lam ≤ 1 := by
    simp only [lam, regLam]
    split_ifs
    · refine max_le hlamMin_le (max_le (by norm_num) ?_)
      have hpos : 0 < 2 * uStar / |m3| := div_pos (by linarith) hm3_abs
      linarith
    · exact hlamMin_le
  have hpoly_lo : 1 ≤ 1 + 4 * lam - 2 * lam ^ 2 := by
    have : 1 + 4 * lam - 2 * lam ^ 2 - 1 = 2 * lam * (2 - lam) := by ring
    nlinarith
  have hpoly_hi : 1 + 4 * lam - 2 * lam ^ 2 ≤ 3 := by
    have : 3 - (1 + 4 * lam - 2 * lam ^ 2) = 2 * (1 - lam) ^ 2 := by ring
    nlinarith [sq_nonneg (1 - lam)]
  set rhs := (1 + 4 * lam - 2 * lam ^ 2) * m3 ^ 2
  have hrhs_ge : m3 ^ 2 ≤ rhs := by simp only [rhs]; nlinarith
  have hrhs_pos : 0 < rhs := lt_of_lt_of_le hm3_sq hrhs_ge
  have hrhs_le : rhs ≤ 3 * m3 ^ 2 := by simp only [rhs]; nlinarith
  set u := regU v k4 m3
  have hu_pos : 0 < u := depressedCubicRoot_pos (by norm_num) hrhs_pos
  have hu_root : depressedCubic 6 (3 * k4) rhs u = 0 :=
    depressedCubicRoot_eq (by norm_num) hrhs_pos
  have hu_eq : 6 * u ^ 3 + 3 * k4 * u = rhs := by
    unfold depressedCubic at hu_root; linarith
  have hu_le_uStar : u ≤ uStar := by
    apply depressedCubicRoot_le (by norm_num) hrhs_pos huStar_pos
    unfold depressedCubic
    linarith
  have huStar_le_3u : uStar ≤ 3 * u := by
    apply depressedCubicRoot_le (by norm_num) hm3_sq (by linarith : 0 < 3 * u)
    unfold depressedCubic
    have h48 : 0 < 48 * u ^ 3 := by positivity
    have hEq : 2 * (3 * u) ^ 3 + k4 * (3 * u) - m3 ^ 2 =
        48 * u ^ 3 + (6 * u ^ 3 + 3 * k4 * u) - m3 ^ 2 := by ring
    linarith
  have hsqrt_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  set A := |m3| / Real.sqrt u
  have hA_pos : 0 < A := div_pos hm3_abs hsqrt_u
  set r := regR v k4 m3
  have hr_pos : 0 < r := by
    simp only [r, regR]
    exact div_pos (mul_pos hlam_pos hA_pos) hu_pos
  obtain ⟨hs2_pos, _, _, _, _, _, hs1_lt, _, _, _⟩ := regS2_props hr_pos
  set y := (1 - lam) * A / 3
  have hy_nonneg : 0 ≤ y := by
    have : 0 ≤ 1 - lam := by linarith
    simp only [y]; positivity
  have hv1_nonneg : 0 ≤ v - u - (1 / regS2 r) * y := by
    have h1 : (1 / regS2 r) * y ≤ (1 / r) * y :=
      mul_le_mul_of_nonneg_right hs1_lt.le hy_nonneg
    have h2 : (1 / r) * y = (1 - lam) / (3 * lam) * u := by
      have hr_def : r = lam * A / u := rfl
      rw [hr_def]
      simp only [y]
      field_simp [hlam_pos.ne', hA_pos.ne', hu_pos.ne']
    have hdenU : 0 < 3 * v - 2 * u := by linarith
    have hfrac : u / (3 * v - 2 * u) ≤ lamMin := by
      simp only [lamMin]
      rw [div_le_div_iff₀ hdenU hdenStar]
      nlinarith
    have hu_le_lam : u ≤ lam * (3 * v - 2 * u) :=
      (div_le_iff₀ hdenU).mp (hfrac.trans hlamMin_le_lam)
    have h3 : (1 - lam) / (3 * lam) * u ≤ v - u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 3 * lam)]
      linarith
    linarith
  have hv2_nonneg : 0 ≤ regV2 v k4 m3 := by
    unfold regV2
    dsimp only
    have hprod : 0 ≤ regS2 r * y := mul_nonneg hs2_pos.le hy_nonneg
    change 0 ≤ v - u + regS2 r * y
    linarith
  exact ⟨⟨huStar_pos, huStar_le_v, huStar_eq⟩,
    ⟨hlam_pos, hlam_le, hlamMin_le_lam⟩,
    ⟨hu_pos, hu_le_uStar, huStar_le_3u, hu_eq⟩,
    hr_pos, hv1_nonneg, hv2_nonneg⟩

lemma skewRegMeasure_isMartingaleLaw {v k4 m3 : ℝ} (hv : 0 < v) (hm3 : m3 ≠ 0)
    (hH : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2)) :
    IsMartingaleLaw (skewRegMeasure v k4 m3) := by
  unfold skewRegMeasure
  dsimp only
  obtain ⟨_, _, _, hr_pos, _, _⟩ := skewRegMeasure_params hv hm3 hH
  obtain ⟨_, _, _, _, _, _, _, hp_pos, hp_lt, _⟩ := regS2_props hr_pos
  exact mix2Martingale_isMartingaleLaw hp_pos.le (by linarith) _ _ _ _

lemma skewRegMeasure_moments {v k4 m3 : ℝ} (hv : 0 < v) (hm3 : m3 ≠ 0)
    (hH : m3 ^ 2 ≤ v * (k4 + 2 * v ^ 2)) :
    logVar (skewRegMeasure v k4 m3) = v ∧
    logM3 (skewRegMeasure v k4 m3) = m3 ∧
    logM4 (skewRegMeasure v k4 m3) = 3 * v ^ 2 + k4 := by
  unfold skewRegMeasure
  dsimp only
  obtain ⟨_, ⟨hlam_pos, _, _⟩, ⟨hu_pos, _, _, hu_eq⟩, hr_pos, hv1_nonneg, hv2_nonneg⟩ :=
    skewRegMeasure_params hv hm3 hH
  obtain ⟨hs2_pos, hs1_pos, hs1s2, hs21, _, _, _, hp_pos, hp_lt, h1mp⟩ := regS2_props hr_pos
  set lam := regLam v k4 m3
  set u := regU v k4 m3
  set r := regR v k4 m3
  set s2 := regS2 r
  set s1 := 1 / s2
  set p := s1 / (s1 + s2)
  set sgn : ℝ := if m3 < 0 then -1 else 1
  set x := sgn * Real.sqrt u
  set A := |m3| / Real.sqrt u
  set y := (1 - lam) * A / 3
  have hD : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hsqrt_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsqrt_sq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu_pos.le
  have hsgn_sq : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hx_sq : x ^ 2 = u := by
    simp only [x]
    rw [mul_pow, hsgn_sq, one_mul, hsqrt_sq]
  have hA_sq : A ^ 2 = m3 ^ 2 / u := by
    simp only [A]
    rw [div_pow, sq_abs, hsqrt_sq]
  have hru : r * u = lam * A := by
    simp only [r, regR, A]
    exact div_mul_cancel₀ _ hu_pos.ne'
  have hmu2_eq : regMu2 v k4 m3 = s2 * x := rfl
  have hv2_eq : regV2 v k4 m3 = v - u + s2 * y := rfl
  rw [hmu2_eq, hv2_eq]
  have hv2_nn : 0 ≤ v - u + s2 * y := hv2_nonneg
  have hcenter : (1 - p) * (-s1 * x) + p * (s2 * x) = 0 := by
    rw [h1mp]
    simp only [p]
    field_simp [hD.ne']
    ring
  obtain ⟨_, hvar, hm3_eq, hm4_eq⟩ :=
    mix2Martingale_moments (μ₁ := -s1 * x) (μ₂ := s2 * x) hp_pos.le (by linarith)
      hv1_nonneg hv2_nn hcenter
  refine ⟨?_, ?_, ?_⟩
  · rw [hvar, h1mp]
    simp only [p]
    have hcomb :
        s2 / (s1 + s2) * ((-s1 * x) ^ 2 + (v - u - s1 * y)) +
        s1 / (s1 + s2) * ((s2 * x) ^ 2 + (v - u + s2 * y)) =
          (s2 * ((-s1 * x) ^ 2 + (v - u - s1 * y)) +
            s1 * ((s2 * x) ^ 2 + (v - u + s2 * y))) / (s1 + s2) := by ring
    have hfact :
        s2 * ((-s1 * x) ^ 2 + (v - u - s1 * y)) + s1 * ((s2 * x) ^ 2 + (v - u + s2 * y)) =
          (s1 + s2) * ((s1 * s2) * x ^ 2 + (v - u)) := by ring
    rw [hcomb, hfact, hs1s2, hx_sq, mul_div_cancel_left₀ _ hD.ne']
    ring
  · rw [hm3_eq, h1mp]
    simp only [p]
    have h3 :
        s2 / (s1 + s2) * ((-s1 * x) ^ 3 + 3 * (-s1 * x) * (v - u - s1 * y)) +
        s1 / (s1 + s2) * ((s2 * x) ^ 3 + 3 * (s2 * x) * (v - u + s2 * y)) =
          x * (r * u + 3 * y) := by
      have hcomb :
          s2 / (s1 + s2) * ((-s1 * x) ^ 3 + 3 * (-s1 * x) * (v - u - s1 * y)) +
          s1 / (s1 + s2) * ((s2 * x) ^ 3 + 3 * (s2 * x) * (v - u + s2 * y)) =
            (s2 * ((-s1 * x) ^ 3 + 3 * (-s1 * x) * (v - u - s1 * y)) +
              s1 * ((s2 * x) ^ 3 + 3 * (s2 * x) * (v - u + s2 * y))) / (s1 + s2) := by ring
      have hfact :
          s2 * ((-s1 * x) ^ 3 + 3 * (-s1 * x) * (v - u - s1 * y)) +
          s1 * ((s2 * x) ^ 3 + 3 * (s2 * x) * (v - u + s2 * y)) =
            (s1 + s2) * ((s1 * s2) * x * ((s2 - s1) * x ^ 2 + 3 * y)) := by ring
      rw [hcomb, hfact, hs1s2, hs21, hx_sq, mul_div_cancel_left₀ _ hD.ne']
      ring
    rw [h3, hru]
    have hsum : lam * A + 3 * y = A := by simp only [y]; ring
    rw [hsum]
    have hxA : x * A = sgn * |m3| := by
      simp only [x, A]
      field_simp [hsqrt_u.ne']
    rw [hxA]
    simp only [sgn]
    split_ifs with hneg
    · rw [abs_of_neg hneg]; ring
    · rw [abs_of_nonneg (le_of_not_gt hneg)]; ring
  · rw [hm4_eq, h1mp]
    simp only [p]
    have h4 :
        s2 / (s1 + s2) * ((-s1 * x) ^ 4 + 6 * (-s1 * x) ^ 2 * (v - u - s1 * y) +
          3 * (v - u - s1 * y) ^ 2) +
        s1 / (s1 + s2) * ((s2 * x) ^ 4 + 6 * (s2 * x) ^ 2 * (v - u + s2 * y) +
          3 * (v - u + s2 * y) ^ 2) =
          3 * v ^ 2 + (r * u) ^ 2 + 6 * (r * u) * y + 3 * y ^ 2 - 2 * u ^ 2 := by
      have hcomb :
          s2 / (s1 + s2) * ((-s1 * x) ^ 4 + 6 * (-s1 * x) ^ 2 * (v - u - s1 * y) +
            3 * (v - u - s1 * y) ^ 2) +
          s1 / (s1 + s2) * ((s2 * x) ^ 4 + 6 * (s2 * x) ^ 2 * (v - u + s2 * y) +
            3 * (v - u + s2 * y) ^ 2) =
            (s2 * ((-s1 * x) ^ 4 + 6 * (-s1 * x) ^ 2 * (v - u - s1 * y) +
              3 * (v - u - s1 * y) ^ 2) +
            s1 * ((s2 * x) ^ 4 + 6 * (s2 * x) ^ 2 * (v - u + s2 * y) +
              3 * (v - u + s2 * y) ^ 2)) / (s1 + s2) := by ring
      have hfact :
          s2 * ((-s1 * x) ^ 4 + 6 * (-s1 * x) ^ 2 * (v - u - s1 * y) +
            3 * (v - u - s1 * y) ^ 2) +
          s1 * ((s2 * x) ^ 4 + 6 * (s2 * x) ^ 2 * (v - u + s2 * y) +
            3 * (v - u + s2 * y) ^ 2) =
            (s1 + s2) * ((s1 * s2) * ((s2 - s1) ^ 2 + s1 * s2) * (x ^ 2) ^ 2 +
              6 * (s1 * s2) * (v - u) * x ^ 2 +
              6 * (s1 * s2) * (s2 - s1) * y * x ^ 2 +
              3 * (v - u) ^ 2 + 3 * (s1 * s2) * y ^ 2) := by ring
      rw [hcomb, hfact, hs1s2, hs21, hx_sq, mul_div_cancel_left₀ _ hD.ne']
      ring
    rw [h4, hru]
    have hpoly :
        3 * v ^ 2 + (lam * A) ^ 2 + 6 * (lam * A) * y + 3 * y ^ 2 - 2 * u ^ 2 =
          3 * v ^ 2 + (1 + 4 * lam - 2 * lam ^ 2) * A ^ 2 / 3 - 2 * u ^ 2 := by
      simp only [y]; ring
    rw [hpoly, hA_sq]
    have hnum : (1 + 4 * lam - 2 * lam ^ 2) * (m3 ^ 2 / u) / 3 - 2 * u ^ 2 =
        ((1 + 4 * lam - 2 * lam ^ 2) * m3 ^ 2 - 6 * u ^ 3) / (3 * u) := by
      field_simp [hu_pos.ne']
      ring
    have hcubic : (1 + 4 * lam - 2 * lam ^ 2) * m3 ^ 2 - 6 * u ^ 3 = 3 * k4 * u := by
      linarith
    have htail :
        3 * v ^ 2 + (1 + 4 * lam - 2 * lam ^ 2) * (m3 ^ 2 / u) / 3 - 2 * u ^ 2 =
          3 * v ^ 2 + ((1 + 4 * lam - 2 * lam ^ 2) * m3 ^ 2 - 6 * u ^ 3) / (3 * u) := by
      linarith [hnum]
    rw [htail, hcubic]
    have hcancel : 3 * k4 * u / (3 * u) = k4 := by
      field_simp [hu_pos.ne']
    rw [hcancel]

lemma skewRegMeasure_strictInterior_pos {v k4 m3 : ℝ} (hv : 0 < v) (hm3 : m3 ≠ 0)
    (hH : m3 ^ 2 < v * (k4 + 2 * v ^ 2)) :
    let lam := regLam v k4 m3
    let u := regU v k4 m3
    let r := regR v k4 m3
    let s2 := regS2 r
    let s1 := 1 / s2
    let p := s1 / (s1 + s2)
    let y := (1 - lam) * (|m3| / Real.sqrt u) / 3
    0 < p ∧ p < 1 ∧ 0 < v - u - s1 * y ∧ 0 < regV2 v k4 m3 := by
  dsimp only
  have hm3_abs : 0 < |m3| := abs_pos.mpr hm3
  obtain ⟨⟨huStar_pos, huStar_le_v, huStar_eq⟩,
      ⟨hlam_pos, _, hlamMin_le_lam⟩,
      ⟨hu_pos, hu_le_uStar, _, _⟩,
      hr_pos, _, _⟩ := skewRegMeasure_params hv hm3 hH.le
  obtain ⟨hs2_pos, _, _, _, _, _, hs1_lt, hp_pos, hp_lt, _⟩ := regS2_props hr_pos
  set uStar := depressedCubicRoot 2 k4 (m3 ^ 2)
  set lam := regLam v k4 m3
  set u := regU v k4 m3
  set r := regR v k4 m3
  set A := |m3| / Real.sqrt u
  set y := (1 - lam) * A / 3
  have hsqrt_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hA_pos : 0 < A := div_pos hm3_abs hsqrt_u
  have huStar_lt_v : uStar < v := by
    apply lt_of_le_of_ne huStar_le_v
    intro heq
    rw [heq] at huStar_eq
    nlinarith
  have hdenStar : 0 < 3 * v - 2 * uStar := by linarith
  have hlamMin_lt : uStar / (3 * v - 2 * uStar) < 1 := by
    rw [div_lt_one hdenStar]
    linarith
  have hlam_lt : lam < 1 := by
    simp only [lam, regLam]
    split_ifs
    · refine max_lt hlamMin_lt (max_lt (by norm_num) ?_)
      have hpos : 0 < 2 * uStar / |m3| := div_pos (by linarith) hm3_abs
      linarith
    · exact hlamMin_lt
  have h1mlam_pos : 0 < 1 - lam := by linarith
  have hy_pos : 0 < y := by
    simp only [y]
    positivity
  have hv1_pos : 0 < v - u - (1 / regS2 r) * y := by
    have h1 : (1 / regS2 r) * y < (1 / r) * y :=
      mul_lt_mul_of_pos_right hs1_lt hy_pos
    have h2 : (1 / r) * y = (1 - lam) / (3 * lam) * u := by
      have hr_def : r = lam * A / u := rfl
      rw [hr_def]
      simp only [y]
      field_simp [hlam_pos.ne', hA_pos.ne', hu_pos.ne']
    have hdenU : 0 < 3 * v - 2 * u := by linarith
    have hfrac : u / (3 * v - 2 * u) ≤ uStar / (3 * v - 2 * uStar) := by
      rw [div_le_div_iff₀ hdenU hdenStar]
      nlinarith
    have hu_le_lam : u ≤ lam * (3 * v - 2 * u) :=
      (div_le_iff₀ hdenU).mp (hfrac.trans hlamMin_le_lam)
    have h3 : (1 - lam) / (3 * lam) * u ≤ v - u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 3 * lam)]
      linarith
    linarith
  have hv2_pos : 0 < regV2 v k4 m3 := by
    unfold regV2
    dsimp only
    have hprod : 0 < regS2 r * y := mul_pos hs2_pos hy_pos
    change 0 < v - u + regS2 r * y
    linarith
  exact ⟨hp_pos, by linarith, hv1_pos, hv2_pos⟩

lemma skewRegMeasure_boundary_zero_var {v k4 m3 : ℝ} (hv : 0 < v) (hm3 : m3 ≠ 0)
    (hB : m3 ^ 2 = v * (k4 + 2 * v ^ 2)) :
    let lam := regLam v k4 m3
    let u := regU v k4 m3
    let r := regR v k4 m3
    let y := (1 - lam) * (|m3| / Real.sqrt u) / 3
    v - u - (1 / regS2 r) * y = 0 ∧ regV2 v k4 m3 = 0 := by
  dsimp only
  have hm3_sq : 0 < m3 ^ 2 := sq_pos_of_ne_zero hm3
  obtain ⟨_, ⟨_, hlam_le, hlamMin_le_lam⟩, _, _, _, _⟩ :=
    skewRegMeasure_params hv hm3 hB.le
  have huStar_eq : depressedCubicRoot 2 k4 (m3 ^ 2) = v := by
    apply depressedCubicRoot_eq_of_root (by norm_num) hm3_sq hv
    unfold depressedCubic
    linarith
  have hlamMin_eq : depressedCubicRoot 2 k4 (m3 ^ 2) / (3 * v - 2 * depressedCubicRoot 2 k4 (m3 ^ 2)) = 1 := by
    rw [huStar_eq]
    have hden : 3 * v - 2 * v = v := by ring
    rw [hden, div_self hv.ne']
  have hlam_eq : regLam v k4 m3 = 1 := le_antisymm hlam_le (hlamMin_eq ▸ hlamMin_le_lam)
  have hu_eq : regU v k4 m3 = v := by
    unfold regU
    dsimp only
    rw [hlam_eq]
    have hrhs : (1 + 4 * (1 : ℝ) - 2 * 1 ^ 2) * m3 ^ 2 = 3 * m3 ^ 2 := by ring
    rw [hrhs]
    apply depressedCubicRoot_eq_of_root (by norm_num) (by positivity) hv
    unfold depressedCubic
    linarith
  constructor
  · rw [hlam_eq, hu_eq]; ring
  · unfold regV2; dsimp only; rw [hlam_eq, hu_eq]; ring

end FourMomentOptionPricing
