/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.CertCore
public import FourMomentOptionPricing.OverlapAlgebra
public import FourMomentOptionPricing.DomWork.lemmas_01
public import FourMomentOptionPricing.DomWork.lemmas_02
public import FourMomentOptionPricing.DomWork.lemmas_07
public import FourMomentOptionPricing.DomWork.lemmas_08

@[expose] public section

/-!
# Verified Jump-MS Overlap Certificate Engine (`JumpCore`)

1. Proves `jump_overlap_t_bounds`: `7 / 25 ≤ t ∧ t ≤ 7 / 10` on the entire Jump-MS overlap
   (where `A t ≥ 11126 > 0` and `C t ≥ 687 > 0` uniformly — singularity-free!).
2. Defines `JumpTree`, the exact pure-kernel computable checker `checkJumpTree` (using adaptive
   Hermite order `n` at corners, Gaussian bump lower bounds at `v1`, variance contraction across `v`,
   and `lerp_error_2d` + uniform-in-`K` call curvature in `t` and `x`).
3. Proves `checkJumpTree_sound`: any verified `JumpTree` covering `[t0, t1] × [X0_J, X1_J] × [V0_J, V1_J]`
   proves `compatible a.law b.law` for all overlap pairs with `t ∈ [toReal t0, toReal t1]`.
-/

open MeasureTheory ProbabilityTheory Set

namespace FourMomentOptionPricing.JumpCore

open FourMomentOptionPricing.IntervalJet
open FourMomentOptionPricing.BumpWitness
open FourMomentOptionPricing.CallCurvature
open FourMomentOptionPricing.HermiteBound
open FourMomentOptionPricing.CertCore

/-! ### 1. Exact Singularity-Free Domain Bound `7 / 25 ≤ t ≤ 7 / 10` -/

theorem jump_overlap_t_bounds {a : JumpParams} {b : MultiParams}
    (h : signature a.law = signature b.law) :
    let x := -b.J.val
    let y := -a.J.val / x
    let r := b.v.val * b.η.val / x ^ 2
    let t := a.p.val * (1 - a.p.val) * y ^ 2
    7 / 25 ≤ t ∧ t ≤ 7 / 10 ∧
      1 / 10 ≤ x ∧ x ≤ 1 / 2 ∧ 1 / 25 ≤ b.v.val ∧ b.v.val ≤ 1 ∧
      r = RadicalJump.spread t ∧ y = RadicalJump.magnitude t ∧
      a.p.val = RadicalJump.weight t ∧
      logVar a.law = b.v.val + (r * x ^ 2) / 8 + 19 * x ^ 2 / 64 ∧
      logVar b.law = b.v.val + (r * x ^ 2) / 8 + 19 * x ^ 2 / 64 ∧
      a.v.val = b.v.val + (r * x ^ 2) / 8 + 19 * x ^ 2 / 64 - t * x ^ 2 := by
  intro x y r t
  have hrad := jump_overlap_radicals h
  dsimp only at hrad
  obtain ⟨ht_lo0, ht_hi0, hr_eq, hy_eq, hp_eq, hav_eq⟩ := hrad
  have hx0 : 1 / 10 ≤ x := by dsimp [x]; linarith [b.J.2.2]
  have hx1 : x ≤ 1 / 2 := by dsimp [x]; linarith [b.J.2.1]
  have hv0 : 1 / 25 ≤ b.v.val := b.v.2.1
  have hv1 : b.v.val ≤ 1 := b.v.2.2
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := div_pos (by linarith [a.J.2.2]) hx_pos
  have hu_pos : 0 < b.v.val * b.η.val := mul_pos (by linarith) (by linarith [b.η.2.1])
  have hr_pos : 0 < r := div_pos hu_pos (sq_pos_of_pos hx_pos)
  have hp0 : 1 / 20 ≤ a.p.val := a.p.2.1
  have hp1 : a.p.val ≤ 1 / 5 := a.p.2.2
  set q := a.p.val * (1 - a.p.val)
  have hq0 : 19 / 400 ≤ q := by dsimp [q]; nlinarith
  have hq1 : q ≤ 4 / 25 := by dsimp [q]; nlinarith
  -- Equal cumulants give `JumpChart.multiRatio r = JumpChart.jumpRatio q`
  have hj := jumpMeasure_moments (v0 := a.v.val) (p := a.p.val) (J := a.J.val)
    (by linarith [a.v.2.1]) (by linarith) (by linarith)
  have hm := multiScaleMeasure_moments (v := b.v.val) (η := b.η.val) (J := b.J.val)
    (by linarith) (by linarith [b.η.2.1]) (by linarith [b.η.2.2])
  have hsig := h
  simp only [signature, JumpParams.law, MultiParams.law, hj.2.1, hj.2.2.1, hj.2.2.2,
    hm.2.1, hm.2.2.1, hm.2.2.2, Prod.mk.injEq] at hsig
  obtain ⟨hv_eq, h3_eq, h4_eq⟩ := hsig
  have hrx2 : r * x ^ 2 = b.v.val * b.η.val := div_mul_cancel₀ _ (pow_ne_zero 2 hx_pos.ne')
  have hay : -a.J.val = y * x := (div_mul_cancel₀ _ hx_pos.ne').symm
  have h3_jc : a.p.val * (1 - a.p.val) * (1 - 2 * a.p.val) * (-a.J.val) ^ 3 =
      (27 * x ^ 3 + 228 * x * (r * x ^ 2)) / 256 := by
    rw [hrx2]; dsimp [x]; linarith only [h3_eq]
  have h4_jc : a.p.val * (1 - a.p.val) * (1 - 6 * (a.p.val * (1 - a.p.val))) * (-a.J.val) ^ 4 =
      (-163 * x ^ 4 + 1296 * x ^ 2 * (r * x ^ 2) + 1824 * (r * x ^ 2) ^ 2) / 2048 := by
    rw [hrx2]; dsimp [x]; linarith only [h4_eq]
  have hinv : JumpChart.multiRatio r = JumpChart.jumpRatio q :=
    JumpChart.invariant_eq hx_pos (by linarith) (by linarith) hr_pos.le h3_jc h4_jc
  -- Antitonicity of `jumpRatio` on `[19/400, 4/25]`
  have hj_anti : AntitoneOn JumpChart.jumpRatio (Icc (19 / 400 : ℝ) (4 / 25)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (JumpChart.jumpRatio_deriv (by linarith [hs.1]) (by linarith [hs.2])).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact (JumpChart.jumpRatio_deriv (by linarith [hs.1]) (by linarith [hs.2])).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have hs0 : 0 < s := by linarith [hs.1]
        have h4s : 0 < 1 - 4 * s := by linarith [hs.2]
        have hnum : 0 ≤ (1 - 6 * s) ^ 2 := sq_nonneg _
        have hden : 0 < s ^ 2 * (1 - 4 * s) ^ 3 := by positivity
        rw [neg_div]
        exact neg_nonpos.mpr (div_nonneg hnum hden.le))
  have hj_lo : JumpChart.jumpRatio (4 / 25) ≤ JumpChart.jumpRatio q :=
    hj_anti ⟨hq0, hq1⟩ ⟨by norm_num, le_rfl⟩ hq1
  have hj_hi : JumpChart.jumpRatio q ≤ JumpChart.jumpRatio (19 / 400) :=
    hj_anti ⟨le_rfl, by norm_num⟩ ⟨hq0, hq1⟩ hq0
  -- Monotonicity of `multiRatio` on `[0, ∞)`
  have hm_mono : MonotoneOn JumpChart.multiRatio (Ici (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => (JumpChart.multiRatio_deriv hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        exact (JumpChart.multiRatio_deriv (le_of_lt hs)).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        have hs0 : 0 ≤ s := le_of_lt hs
        have hA : 0 < JumpChart.A s := by unfold JumpChart.A; linarith
        positivity)
  -- Deduce `13 / 100 < r < 5 / 2`!
  have hr_gt : (13 / 100 : ℝ) < r := by
    by_contra! hle
    have h1 : JumpChart.multiRatio r ≤ JumpChart.multiRatio (13 / 100) :=
      hm_mono hr_pos.le (by norm_num) hle
    have hnum : JumpChart.multiRatio (13 / 100) < JumpChart.jumpRatio (4 / 25) := by
      unfold JumpChart.multiRatio JumpChart.jumpRatio JumpChart.A JumpChart.B; norm_num
    linarith only [hinv, hj_lo, h1, hnum]
  have hr_lt : r < 5 / 2 := by
    by_contra! hge
    have h1 : JumpChart.multiRatio (5 / 2) ≤ JumpChart.multiRatio r :=
      hm_mono (by norm_num) hr_pos.le hge
    have hnum : JumpChart.jumpRatio (19 / 400) < JumpChart.multiRatio (5 / 2) := by
      unfold JumpChart.multiRatio JumpChart.jumpRatio JumpChart.A JumpChart.B; norm_num
    linarith only [hinv, hj_hi, h1, hnum]
  -- Quadratic equation `A t * r^2 - B t * r - C t = 0` and signs `A t > 0, C t > 0`
  have hquad : RadicalJump.A t * r ^ 2 - RadicalJump.B t * r - RadicalJump.C t = 0 := by
    have hd : 256 * t * ((1 - 2 * a.p.val) * y) = 27 + 228 * r := by
      apply mul_right_cancel₀ (pow_ne_zero 3 hx_pos.ne')
      rw [hay] at h3_jc
      dsimp [t]; linear_combination 256 * h3_jc
    have hk : 2048 * t * (((1 - 2 * a.p.val) * y) ^ 2 - 2 * t) = -163 + 1296 * r + 1824 * r ^ 2 := by
      apply mul_right_cancel₀ (pow_ne_zero 4 hx_pos.ne')
      rw [hay] at h4_jc
      dsimp [t]; linear_combination 2048 * h4_jc
    exact RadicalJump.quadratic hd hk
  obtain ⟨hAt_pos, hCt_pos⟩ := RadicalJump.coefficient_signs hr_pos hquad
  -- Lower bound `7 / 25 ≤ t`
  have ht_lo : 7 / 25 ≤ t := by
    by_contra! hlt
    set s := 7 / 25 - t with hs_def
    have hs_pos : 0 < s := by linarith only [hlt, hs_def]
    have ht_eq : t = 7 / 25 - s := by linarith only [hs_def]
    have hBt_neg : RadicalJump.B t < 0 := by unfold RadicalJump.B; linarith only [hlt]
    have hqr_gt : RadicalJump.A t * (13 / 100 : ℝ) ^ 2 - RadicalJump.B t * (13 / 100) - RadicalJump.C t < 0 := by
      have h1 : (13 / 100 : ℝ) ^ 2 < r ^ 2 := by nlinarith only [hr_gt]
      have h2 : RadicalJump.A t * (13 / 100 : ℝ) ^ 2 < RadicalJump.A t * r ^ 2 :=
        mul_lt_mul_of_pos_left h1 hAt_pos
      have h3 : RadicalJump.B t * r < RadicalJump.B t * (13 / 100 : ℝ) :=
        mul_lt_mul_of_neg_left hr_gt hBt_neg
      linarith only [hquad, h2, h3]
    have hpoly_pos : 0 < RadicalJump.A (7 / 25 - s) * (13 / 100 : ℝ) ^ 2 -
        RadicalJump.B (7 / 25 - s) * (13 / 100) - RadicalJump.C (7 / 25 - s) := by
      unfold RadicalJump.A RadicalJump.B RadicalJump.C
      have hquad_pos : 0 < 31989.9136 - 110100.48 * s + 131072 * s ^ 2 := by
        nlinarith only [sq_nonneg (s - 11010048 / 26214400 : ℝ)]
      have hexpand :
          (51984 - 58368 * (7 / 25 - s)) * (13 / 100 : ℝ) ^ 2 -
          (41472 * (7 / 25 - s) - 12312) * (13 / 100) -
          (131072 * (7 / 25 - s) ^ 3 - 5216 * (7 / 25 - s) - 729) =
          5.49888 + s * (31989.9136 - 110100.48 * s + 131072 * s ^ 2) := by ring
      rw [hexpand]
      nlinarith only [hs_pos, hquad_pos]
    rw [ht_eq] at hqr_gt
    linarith only [hqr_gt, hpoly_pos]
  -- Upper bound `t ≤ 7 / 10`
  have ht_hi : t ≤ 7 / 10 := by
    by_contra! hgt
    set s := t - 7 / 10 with hs_def
    have hs_pos : 0 < s := by linarith only [hgt, hs_def]
    have ht_eq : t = 7 / 10 + s := by linarith only [hs_def]
    have hQ52_neg : RadicalJump.A (7 / 10 + s) * (5 / 2 : ℝ) ^ 2 -
        RadicalJump.B (7 / 10 + s) * (5 / 2) - RadicalJump.C (7 / 10 + s) < 0 := by
      unfold RadicalJump.A RadicalJump.B RadicalJump.C
      have hexpand :
          -((51984 - 58368 * (7 / 10 + s)) * (5 / 2 : ℝ) ^ 2 -
            (41472 * (7 / 10 + s) - 12312) * (5 / 2) -
            (131072 * (7 / 10 + s) ^ 3 - 5216 * (7 / 10 + s) - 729)) =
          12833.496 + 655939.84 * s + 275251.2 * s ^ 2 + 131072 * s ^ 3 := by ring
      have hpos : 0 < 12833.496 + 655939.84 * s + 275251.2 * s ^ 2 + 131072 * s ^ 3 := by positivity
      linarith only [hexpand, hpos]
    rw [← ht_eq] at hQ52_neg
    have hconv : RadicalJump.A t * r ^ 2 - RadicalJump.B t * r - RadicalJump.C t =
        (1 - 2 * r / 5) * (-RadicalJump.C t) +
        (2 * r / 5) * (RadicalJump.A t * (5 / 2 : ℝ) ^ 2 - RadicalJump.B t * (5 / 2) - RadicalJump.C t) -
        RadicalJump.A t * r * (5 / 2 - r) := by ring
    have hterm1 : (1 - 2 * r / 5) * (-RadicalJump.C t) < 0 :=
      mul_neg_of_pos_of_neg (by linarith only [hr_lt]) (neg_lt_zero.mpr hCt_pos)
    have hterm2 : (2 * r / 5) * (RadicalJump.A t * (5 / 2 : ℝ) ^ 2 -
        RadicalJump.B t * (5 / 2) - RadicalJump.C t) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hQ52_neg
    have hterm3 : 0 < RadicalJump.A t * r * (5 / 2 - r) := by
      have : 0 < 5 / 2 - r := by linarith only [hr_lt]
      positivity
    linarith only [hquad, hconv, hterm1, hterm2, hterm3]
  have hVb : logVar b.law = b.v.val + (r * x ^ 2) / 8 + 19 * x ^ 2 / 64 := by
    unfold MultiParams.law; rw [hm.2.1, hrx2]
  have hVa : logVar a.law = b.v.val + (r * x ^ 2) / 8 + 19 * x ^ 2 / 64 := by
    unfold JumpParams.law; rw [hj.2.1, hv_eq, hrx2]
  have hav' : a.v.val = b.v.val + (r * x ^ 2) / 8 + 19 * x ^ 2 / 64 - t * x ^ 2 := by
    rw [hrx2]; exact hav_eq
  exact ⟨ht_lo, ht_hi, hx0, hx1, hv0, hv1, hr_eq, hy_eq, hp_eq, hVa, hVb, hav'⟩

/-! ### 2. Exact Real Jump-MS Overlap Derived Functions -/

noncomputable def jU (t x : ℝ) : ℝ := RadicalJump.spread t * x ^ 2
noncomputable def jTotVar (t x v : ℝ) : ℝ := v + jU t x / 8 + 19 * x ^ 2 / 64
noncomputable def jBaseVar (t x v : ℝ) : ℝ := jTotVar t x v - t * x ^ 2
noncomputable def jMag (t x : ℝ) : ℝ := RadicalJump.magnitude t * x

/-! ### 3. Computable `Ival` & `Jet2` Jump-MS Overlap Evaluators -/

def jumpSpreadIval (tI : Ival) : Option Ival := do
  let A := (Ival.ofInt 51984).sub (Ival.smulInt 58368 tI)
  let B := (Ival.smulInt 41472 tI).sub (Ival.ofInt 12312)
  let t3 := tI.sq.mul tI
  let C := ((Ival.smulInt 131072 t3).sub (Ival.smulInt 5216 tI)).sub (Ival.ofInt 729)
  let disc := B.sq.add (Ival.smulInt 4 (A.mul C))
  let r ← ssqrtPos disc
  sdiv (B.add r) (Ival.smulInt 2 A)

def jumpParamsIval (tI : Ival) : Option (Ival × Ival × Ival × Ival) := do
  let rI ← jumpSpreadIval tI
  let dI ← sdiv ((Ival.ofInt 27).add (Ival.smulInt 228 rI)) (Ival.smulInt 256 tI)
  let yI ← ssqrtPos (dI.sq.add (Ival.smulInt 4 tI))
  let pI ← sdiv (Ival.smulInt 2 tI) (yI.mul (yI.add dI))
  return (rI, dI, yI, pI)

def jumpLawIval (vjI pI JjI : Ival) : Option (List (Ival × Ival × Ival)) := do
  let qI := Ival.one.sub pI
  let eJ ← sexp JjI.neg
  let S := qI.add (pI.mul eJ)
  let lS ← slog S
  let dr := (vjI.divInt 2).neg.sub lS
  return [(qI, dr, vjI), (pI, dr.sub JjI, vjI)]

/-- Single-pass `jumpLawIval` for both `v0` and `v1` (reuses `sexp` and `slog`!). -/
def jumpLawIvalPair (vj0I vj1I pI JjI : Ival) :
    Option (List (Ival × Ival × Ival) × List (Ival × Ival × Ival)) := do
  let qI := Ival.one.sub pI
  let eJ ← sexp JjI.neg
  let S := qI.add (pI.mul eJ)
  let lS ← slog S
  let dr0 := (vj0I.divInt 2).neg.sub lS
  let dr1 := (vj1I.divInt 2).neg.sub lS
  return (
    [(qI, dr0, vj0I), (pI, dr0.sub JjI, vj0I)],
    [(qI, dr1, vj1I), (pI, dr1.sub JjI, vj1I)]
  )

def jumpSpreadJet (tJ : Jet2) : Option Jet2 := do
  let A := (Jet2.const (Ival.ofInt 51984)).sub (jsmul 58368 tJ)
  let B := (jsmul 41472 tJ).sub (Jet2.const (Ival.ofInt 12312))
  let t3 := tJ.sq.mul tJ
  let C := ((jsmul 131072 t3).sub (jsmul 5216 tJ)).sub (Jet2.const (Ival.ofInt 729))
  let disc := B.sq.add (jsmul 4 (A.mul C))
  let r ← jsqrt disc
  jdiv (B.add r) (jsmul 2 A)

/-- Cancellation-free `jumpParamsJet`: uses exact identities `p = 2t/(y(y+d))`,
    `p' = (d - 2 t d') / y^3`, `p'' = (-d' - 2 t d'') / y^3 - 3 (d - 2 t d')(d d' + 2) / y^5`,
    eliminating the ~85× wrapping blowup from `d/y` differentiation. -/
def jumpParamsJet (tJ : Jet2) : Option (Jet2 × Jet2 × Jet2 × Jet2) := do
  let rJ ← jumpSpreadJet tJ
  let dJ ← jdiv ((Jet2.const (Ival.ofInt 27)).add (jsmul 228 rJ)) (jsmul 256 tJ)
  let yJ ← jsqrt (dJ.sq.add (jsmul 4 tJ))
  let yInv ← sinv yJ.v
  let yInv2 := yInv.sq
  let yInv3 := yInv2.mul yInv
  let yInv5 := yInv3.mul yInv2
  let pV ← sdiv (Ival.smulInt 2 tJ.v) (yJ.v.mul (yJ.v.add dJ.v))
  let num1 := dJ.v.sub (Ival.smulInt 2 (tJ.v.mul dJ.d1))
  let p1 := num1.mul yInv3
  let num2 := dJ.d1.neg.sub (Ival.smulInt 2 (tJ.v.mul dJ.d2))
  let ddp2 := (dJ.v.mul dJ.d1).add (Ival.ofInt 2)
  let p2 := (num2.mul yInv3).sub ((Ival.smulInt 3 (num1.mul ddp2)).mul yInv5)
  return (rJ, dJ, yJ, ⟨pV, p1, p2⟩)

/-- Single-pass `jumpLawJet` computing BOTH `wfs0` (at `vj0`) AND `atoms1` (at `vj1`) with
    ONE `jexp`, ONE `jlog`, ONE `jsqrt`, and ONE `jinv`! -/
def jumpLawJetPair (vj0J vj1J pJ JjJ : Jet2) :
    Option (List (Jet2 × Jet2 × Jet2) × List (Jet2 × Jet2 × Jet2)) := do
  let qJ := (Jet2.const Ival.one).sub pJ
  let eJ ← jexp JjJ.neg
  let S := qJ.add (pJ.mul eJ)
  let lS ← jlog S
  let dr1 := (jdivInt vj1J 2).neg.sub lS
  let s0J ← jsqrt vj0J
  let invS ← jinv S
  let F2 := eJ.mul invS
  return (
    [(qJ, invS, s0J), (pJ, F2, s0J)],
    [(qJ, dr1, vj1J), (pJ, dr1.sub JjJ, vj1J)]
  )

lemma jumpSpreadIval_sound {tI rI : Ival} {t : ℝ} (h : jumpSpreadIval tI = some rI) (ht : tI.mem t) :
    rI.mem (RadicalJump.spread t) := by
  unfold jumpSpreadIval at h
  set A := (Ival.ofInt 51984).sub (Ival.smulInt 58368 tI)
  set B := (Ival.smulInt 41472 tI).sub (Ival.ofInt 12312)
  set C := ((Ival.smulInt 131072 (tI.sq.mul tI)).sub (Ival.smulInt 5216 tI)).sub (Ival.ofInt 729)
  set disc := B.sq.add (Ival.smulInt 4 (A.mul C))
  cases hr : ssqrtPos disc with
  | none => simp [A, B, C, disc, hr] at h
  | some r =>
    simp [A, B, C, disc, hr] at h
    have ht3 : (tI.sq.mul tI).mem (t ^ 3) := by simpa [pow_succ] using Ival.mul_mem (Ival.sq_mem ht) ht
    have hA : A.mem (RadicalJump.A t) :=
      Ival.sub_mem (by simpa using Ival.ofInt_mem 51984) (by simpa using Ival.smulInt_mem 58368 ht)
    have hB : B.mem (RadicalJump.B t) :=
      Ival.sub_mem (by simpa using Ival.smulInt_mem 41472 ht) (by simpa using Ival.ofInt_mem 12312)
    have hC : C.mem (RadicalJump.C t) :=
      Ival.sub_mem (Ival.sub_mem (by simpa using Ival.smulInt_mem 131072 ht3)
        (by simpa using Ival.smulInt_mem 5216 ht)) (by simpa using Ival.ofInt_mem 729)
    have hdisc : disc.mem ((RadicalJump.B t) ^ 2 + 4 * RadicalJump.A t * RadicalJump.C t) := by
      simpa [mul_assoc] using Ival.add_mem (Ival.sq_mem hB) (Ival.smulInt_mem 4 (Ival.mul_mem hA hC))
    exact sdiv_sound h (Ival.add_mem hB (ssqrtPos_sound hr hdisc).1) (by simpa using Ival.smulInt_mem 2 hA)

private lemma sdiv_sound_ne {I J R : Ival} {x y : ℝ}
    (h : CertCore.sdiv I J = some R) (hx : I.mem x) (hy : J.mem y) :
    R.mem (x / y) ∧ y ≠ 0 := by
  unfold CertCore.sdiv at h
  cases hj : sinv J with
  | none => simp [hj] at h
  | some jv =>
    simp [hj] at h; subst h
    obtain ⟨hinv, hpos⟩ := sinv_sound hj hy
    refine ⟨by rw [div_eq_mul_inv]; exact Ival.mul_mem hx hinv, ?_⟩
    rcases hpos with hp | hn
    · exact (mem_pos_of_lo_pos hy hp).ne'
    · have : y < 0 := lt_of_le_of_lt hy.2 (by rw [← toReal_zero]; exact toReal_lt hn)
      exact this.ne

private lemma weight_eq_two_t_div {t d y : ℝ} (hy_sq : y ^ 2 = d ^ 2 + 4 * t)
    (hy_ne : y ≠ 0) (hyd_ne : y + d ≠ 0) :
    (1 - d / y) / 2 = 2 * t / (y * (y + d)) := by
  field_simp [hy_ne, hyd_ne]
  nlinarith only [hy_sq]

lemma jumpParamsIval_sound {tI rI dI yI pI : Ival} {t : ℝ}
    (h : jumpParamsIval tI = some (rI, dI, yI, pI)) (ht : tI.mem t) :
    rI.mem (RadicalJump.spread t) ∧ dI.mem (RadicalJump.asymmetry t) ∧
    yI.mem (RadicalJump.magnitude t) ∧ pI.mem (RadicalJump.weight t) := by
  unfold jumpParamsIval at h
  cases hr : jumpSpreadIval tI with
  | none => simp [hr] at h
  | some rI' =>
    simp [hr] at h
    cases hd : sdiv ((Ival.ofInt 27).add (Ival.smulInt 228 rI')) (Ival.smulInt 256 tI) with
    | none => simp [hd] at h
    | some dI' =>
      simp [hd] at h
      cases hy : ssqrtPos (dI'.sq.add (Ival.smulInt 4 tI)) with
      | none => simp [hy] at h
      | some yI' =>
        simp [hy] at h
        cases hp : sdiv (Ival.smulInt 2 tI) (yI'.mul (yI'.add dI')) with
        | none => simp [hp] at h
        | some pI' =>
          simp [hp] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hr_m := jumpSpreadIval_sound hr ht
          have hd_m : dI'.mem (RadicalJump.asymmetry t) :=
            sdiv_sound hd (Ival.add_mem (by simpa using Ival.ofInt_mem 27) (by simpa using Ival.smulInt_mem 228 hr_m))
              (by simpa using Ival.smulInt_mem 256 ht)
          have harg_m : (dI'.sq.add (Ival.smulInt 4 tI)).mem ((RadicalJump.asymmetry t) ^ 2 + 4 * t) :=
            Ival.add_mem (Ival.sq_mem hd_m) (by simpa using Ival.smulInt_mem 4 ht)
          obtain ⟨hy_m, _, hy_lo, _⟩ := ssqrtPos_sound hy harg_m
          have hy_pos : 0 < RadicalJump.magnitude t := mem_pos_of_lo_pos hy_m hy_lo
          have h4t_pos : 0 < (RadicalJump.asymmetry t) ^ 2 + 4 * t := Real.sqrt_pos.mp hy_pos
          have hy_sq : (RadicalJump.magnitude t) ^ 2 = (RadicalJump.asymmetry t) ^ 2 + 4 * t :=
            Real.sq_sqrt h4t_pos.le
          obtain ⟨hp_div, hyyd_ne⟩ := sdiv_sound_ne hp (by simpa using Ival.smulInt_mem 2 ht)
            (Ival.mul_mem hy_m (Ival.add_mem hy_m hd_m))
          have hyd_ne : RadicalJump.magnitude t + RadicalJump.asymmetry t ≠ 0 :=
            (mul_ne_zero_iff.mp hyyd_ne).2
          have hp_m : pI'.mem (RadicalJump.weight t) := by
            unfold RadicalJump.weight
            rwa [weight_eq_two_t_div hy_sq hy_pos.ne' hyd_ne]
          exact ⟨hr_m, hd_m, hy_m, hp_m⟩

lemma jumpLawIval_sound {vjI pI JjI : Ival} {lawI : List (Ival × Ival × Ival)} {vj p Jj : ℝ}
    (h : jumpLawIval vjI pI JjI = some lawI)
    (hv : vjI.mem vj) (hp : pI.mem p) (hJ : JjI.mem Jj) :
    AtomsMem lawI
      [⟨1 - p, jumpDrift vj p (-Jj), vj⟩, ⟨p, jumpDrift vj p (-Jj) + (-Jj), vj⟩] := by
  unfold jumpLawIval at h
  set qI := Ival.one.sub pI
  cases heJ : sexp JjI.neg with
  | none => simp [qI, heJ] at h
  | some eJ =>
    simp [qI, heJ] at h
    set S := qI.add (pI.mul eJ)
    cases hlS : slog S with
    | none => simp [S, hlS] at h
    | some lS =>
      simp [S, hlS] at h; subst h
      have hq_m : qI.mem (1 - p) := Ival.sub_mem Ival.one_mem hp
      have he_m : eJ.mem (Real.exp (-Jj)) := (sexp_sound heJ (Ival.neg_mem hJ)).1
      have hS_m : S.mem (1 - p + p * Real.exp (-Jj)) := Ival.add_mem hq_m (Ival.mul_mem hp he_m)
      have hdr_m : ((vjI.divInt 2).neg.sub lS).mem (jumpDrift vj p (-Jj)) := by
        unfold jumpDrift
        exact Ival.sub_mem (by simpa using Ival.neg_mem (Ival.divInt_mem (d := 2) (by decide) hv))
          (slog_sound hlS hS_m).1
      refine ⟨hq_m, hdr_m, hv, hp, ?_, hv, trivial⟩
      simpa [sub_eq_add_neg] using Ival.sub_mem hdr_m hJ

lemma jumpLawIvalPair_sound {vj0I vj1I pI JjI : Ival}
    {law0 law1 : List (Ival × Ival × Ival)} {vj0 vj1 p Jj : ℝ}
    (h : jumpLawIvalPair vj0I vj1I pI JjI = some (law0, law1))
    (hv0 : vj0I.mem vj0) (hv1 : vj1I.mem vj1) (hp : pI.mem p) (hJ : JjI.mem Jj) :
    AtomsMem law0
      [⟨1 - p, jumpDrift vj0 p (-Jj), vj0⟩, ⟨p, jumpDrift vj0 p (-Jj) + (-Jj), vj0⟩] ∧
    AtomsMem law1
      [⟨1 - p, jumpDrift vj1 p (-Jj), vj1⟩, ⟨p, jumpDrift vj1 p (-Jj) + (-Jj), vj1⟩] := by
  simp only [jumpLawIvalPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨eJ, heJ, lS, hlS, rfl, rfl⟩
  have h0 : jumpLawIval vj0I pI JjI = some
      [(Ival.one.sub pI, (vj0I.divInt 2).neg.sub lS, vj0I),
       (pI, ((vj0I.divInt 2).neg.sub lS).sub JjI, vj0I)] := by
    simp [jumpLawIval, heJ, hlS]
  have h1 : jumpLawIval vj1I pI JjI = some
      [(Ival.one.sub pI, (vj1I.divInt 2).neg.sub lS, vj1I),
       (pI, ((vj1I.divInt 2).neg.sub lS).sub JjI, vj1I)] := by
    simp [jumpLawIval, heJ, hlS]
  exact ⟨jumpLawIval_sound h0 hv0 hp hJ, jumpLawIval_sound h1 hv1 hp hJ⟩

lemma jumpSpreadJet_sound {tJ rJ : Jet2} {Dom : Set ℝ}
    (h : jumpSpreadJet tJ = some rJ) (ht : SoundEx tJ id Dom) :
    SoundEx rJ RadicalJump.spread Dom := by
  simp only [jumpSpreadJet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨r, hr, h⟩
  have ht' : SoundEx tJ (fun t => t) Dom := ht
  have ht3 : SoundEx (tJ.sq.mul tJ) (fun t => t ^ 3) Dom := by
    have := ht'.sq.mul ht'; convert this using 1; ext t; ring
  have hA : SoundEx ((Jet2.const (Ival.ofInt 51984)).sub (jsmul 58368 tJ)) RadicalJump.A Dom := by
    have := (SoundEx.const (by simpa using Ival.ofInt_mem 51984 : (Ival.ofInt 51984).mem (51984 : ℝ))).sub (ht'.smul 58368)
    convert this using 1; ext t; unfold RadicalJump.A; norm_num
  have hB : SoundEx ((jsmul 41472 tJ).sub (Jet2.const (Ival.ofInt 12312))) RadicalJump.B Dom := by
    have := (ht'.smul 41472).sub (SoundEx.const (by simpa using Ival.ofInt_mem 12312 : (Ival.ofInt 12312).mem (12312 : ℝ)))
    convert this using 1; ext t; unfold RadicalJump.B; norm_num
  have hC : SoundEx (((jsmul 131072 (tJ.sq.mul tJ)).sub (jsmul 5216 tJ)).sub (Jet2.const (Ival.ofInt 729))) RadicalJump.C Dom := by
    have := ((ht3.smul 131072).sub (ht'.smul 5216)).sub
      (SoundEx.const (by simpa using Ival.ofInt_mem 729 : (Ival.ofInt 729).mem (729 : ℝ)))
    convert this using 1; ext t; unfold RadicalJump.C; norm_num
  have hdisc : SoundEx (((jsmul 41472 tJ).sub (Jet2.const (Ival.ofInt 12312))).sq.add
      (jsmul 4 (((Jet2.const (Ival.ofInt 51984)).sub (jsmul 58368 tJ)).mul
        (((jsmul 131072 (tJ.sq.mul tJ)).sub (jsmul 5216 tJ)).sub (Jet2.const (Ival.ofInt 729))))))
      (fun t => (RadicalJump.B t) ^ 2 + 4 * RadicalJump.A t * RadicalJump.C t) Dom := by
    have := hB.sq.add ((hA.mul hC).smul 4)
    convert this using 1; ext t; norm_num; ring
  have hrS := (SoundEx.jsqrt hr hdisc).1
  have hres := SoundEx.jdiv h (hB.add hrS) (hA.smul 2)
  convert hres using 1; ext t; unfold RadicalJump.spread; norm_num

lemma jumpParamsJet_sound {tJ rJ dJ yJ pJ : Jet2} {Dom : Set ℝ}
    (h : jumpParamsJet tJ = some (rJ, dJ, yJ, pJ)) (ht : SoundEx tJ id Dom) :
    SoundEx rJ RadicalJump.spread Dom ∧ SoundEx dJ RadicalJump.asymmetry Dom ∧
    SoundEx yJ RadicalJump.magnitude Dom ∧ SoundEx pJ RadicalJump.weight Dom := by
  simp only [jumpParamsJet, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rJ', hr, dJ', hd, yJ', hy, yInv, hyInv, pV, hpV, rfl, rfl, rfl, rfl⟩
  have ht' : SoundEx tJ (fun t => t) Dom := ht
  have hrS := jumpSpreadJet_sound hr ht
  have hdS : SoundEx dJ' RadicalJump.asymmetry Dom := by
    have hnum := (SoundEx.const (by simpa using Ival.ofInt_mem 27 : (Ival.ofInt 27).mem (27 : ℝ))).add (hrS.smul 228)
    have hden := ht'.smul 256
    have := SoundEx.jdiv hd hnum hden
    convert this using 1; ext t; unfold RadicalJump.asymmetry; norm_num
  have hyS_both := SoundEx.jsqrt hy (hdS.sq.add (ht'.smul 4))
  have hyS : SoundEx yJ' RadicalJump.magnitude Dom := by
    convert hyS_both.1 using 1; ext t; unfold RadicalJump.magnitude; norm_num
  have hy_lo : 0 < yJ'.v.lo := hyS_both.2
  have hpS : SoundEx
      ⟨pV,
       (dJ'.v.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d1))).mul (yInv.sq.mul yInv),
       ((dJ'.d1.neg.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d2))).mul (yInv.sq.mul yInv)).sub
         ((Ival.smulInt 3 ((dJ'.v.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d1))).mul
           ((dJ'.v.mul dJ'.d1).add (Ival.ofInt 2)))).mul ((yInv.sq.mul yInv).mul yInv.sq))⟩
      RadicalJump.weight Dom := by
    obtain ⟨_, _, htS⟩ := ht'
    obtain ⟨d', d'', hdSound⟩ := hdS
    obtain ⟨_, _, hySound⟩ := hyS
    set d := RadicalJump.asymmetry
    set y := RadicalJump.magnitude
    refine ⟨fun t => (d t - 2 * t * d' t) / (y t) ^ 3,
            fun t => (-d' t - 2 * t * d'' t) / (y t) ^ 3 -
              3 * (d t - 2 * t * d' t) * (d t * d' t + 2) / (y t) ^ 5,
            fun t htd => ?_⟩
    have ht_m : tJ.v.mem t := (htS t htd).1
    obtain ⟨hd_m, hd1_m, hd2_m, hhd1, hhd2⟩ := hdSound t htd
    have hy_m : yJ'.v.mem (y t) := (hySound t htd).1
    have hy_pos : 0 < y t := mem_pos_of_lo_pos hy_m hy_lo
    have hy_ne : y t ≠ 0 := hy_pos.ne'
    have h4t_pos : 0 < (d t) ^ 2 + 4 * t := Real.sqrt_pos.mp hy_pos
    have hy_sq : (y t) ^ 2 = (d t) ^ 2 + 4 * t := Real.sq_sqrt h4t_pos.le
    obtain ⟨hp_div, hyyd_ne⟩ := sdiv_sound_ne hpV (by simpa using Ival.smulInt_mem 2 ht_m)
      (Ival.mul_mem hy_m (Ival.add_mem hy_m hd_m))
    have hyd_ne : y t + d t ≠ 0 := (mul_ne_zero_iff.mp hyyd_ne).2
    have hpV_m : pV.mem (RadicalJump.weight t) := by
      unfold RadicalJump.weight
      rwa [weight_eq_two_t_div hy_sq hy_ne hyd_ne]
    have hyInv_m : yInv.mem (y t)⁻¹ := (sinv_sound hyInv hy_m).1
    have hyInv2_m : yInv.sq.mem ((y t)⁻¹ ^ 2) := Ival.sq_mem hyInv_m
    have hyInv3_m : (yInv.sq.mul yInv).mem ((y t)⁻¹ ^ 3) := by
      simpa [pow_succ] using Ival.mul_mem hyInv2_m hyInv_m
    have hyInv5_m : ((yInv.sq.mul yInv).mul yInv.sq).mem ((y t)⁻¹ ^ 5) := by
      have := Ival.mul_mem hyInv3_m hyInv2_m
      convert this using 1; ring
    have hnum1_m : (dJ'.v.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d1))).mem (d t - 2 * t * d' t) := by
      have := Ival.sub_mem hd_m (Ival.smulInt_mem 2 (Ival.mul_mem ht_m hd1_m))
      simpa [mul_assoc] using this
    have hp1_m : ((dJ'.v.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d1))).mul (yInv.sq.mul yInv)).mem
        ((d t - 2 * t * d' t) / (y t) ^ 3) := by
      have := Ival.mul_mem hnum1_m hyInv3_m
      convert this using 1; field_simp [hy_ne]
    have hnum2_m : (dJ'.d1.neg.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d2))).mem (-d' t - 2 * t * d'' t) := by
      have := Ival.sub_mem (Ival.neg_mem hd1_m) (Ival.smulInt_mem 2 (Ival.mul_mem ht_m hd2_m))
      simpa [mul_assoc] using this
    have hddp2_m : ((dJ'.v.mul dJ'.d1).add (Ival.ofInt 2)).mem (d t * d' t + 2) :=
      Ival.add_mem (Ival.mul_mem hd_m hd1_m) (by simpa using Ival.ofInt_mem 2)
    have hp2_m : (((dJ'.d1.neg.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d2))).mul (yInv.sq.mul yInv)).sub
        ((Ival.smulInt 3 ((dJ'.v.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d1))).mul
          ((dJ'.v.mul dJ'.d1).add (Ival.ofInt 2)))).mul ((yInv.sq.mul yInv).mul yInv.sq))).mem
        ((-d' t - 2 * t * d'' t) / (y t) ^ 3 - 3 * (d t - 2 * t * d' t) * (d t * d' t + 2) / (y t) ^ 5) := by
      have hterm1 : ((dJ'.d1.neg.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d2))).mul (yInv.sq.mul yInv)).mem
          ((-d' t - 2 * t * d'' t) / (y t) ^ 3) := by
        have := Ival.mul_mem hnum2_m hyInv3_m
        convert this using 1; field_simp [hy_ne]
      have hterm2 : ((Ival.smulInt 3 ((dJ'.v.sub (Ival.smulInt 2 (tJ.v.mul dJ'.d1))).mul
          ((dJ'.v.mul dJ'.d1).add (Ival.ofInt 2)))).mul ((yInv.sq.mul yInv).mul yInv.sq)).mem
          (3 * (d t - 2 * t * d' t) * (d t * d' t + 2) / (y t) ^ 5) := by
        have := Ival.mul_mem (Ival.smulInt_mem 3 (Ival.mul_mem hnum1_m hddp2_m)) hyInv5_m
        convert this using 1; field_simp [hy_ne]; norm_num; ring
      exact Ival.sub_mem hterm1 hterm2
    have hinside : HasDerivAt (fun s => (d s) ^ 2 + 4 * s) (2 * d t * d' t + 4) t := by
      have h1 := (hhd1.pow 2).add ((hasDerivAt_id t).const_mul 4)
      convert h1 using 1
      · ext s; simp [Pi.add_apply, Pi.pow_apply]
      · norm_num
    have hsqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * y t)) (d t ^ 2 + 4 * t) := by
      have h1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl h4t_pos.ne')
      have hfun : Real.sqrt = fun s : ℝ => s ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
      have hderiv : (1 : ℝ) / (2 * y t) = (1 / 2 : ℝ) * (d t ^ 2 + 4 * t) ^ ((1 / 2 : ℝ) - 1) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h4t_pos.le,
            ← Real.sqrt_eq_rpow]; change (1 : ℝ) / (2 * √(d t ^ 2 + 4 * t)) = _; ring
      rw [hderiv, hfun]; exact h1
    have hhy1 : HasDerivAt y ((d t * d' t + 2) / y t) t :=
      (hsqrt_deriv.comp t hinside).congr_deriv (by field_simp [hy_ne]; ring)
    have hhp1 : HasDerivAt RadicalJump.weight ((d t - 2 * t * d' t) / (y t) ^ 3) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hhd1.div hhy1 hy_ne)).div_const 2
      convert h1 using 1
      · ext s; rfl
      · field_simp [hy_ne]; rw [hy_sq]; ring
    have hhp2 : HasDerivAt (fun s => (d s - 2 * s * d' s) / (y s) ^ 3)
        ((-d' t - 2 * t * d'' t) / (y t) ^ 3 - 3 * (d t - 2 * t * d' t) * (d t * d' t + 2) / (y t) ^ 5) t := by
      have hN : HasDerivAt (fun s => d s - 2 * s * d' s) (-d' t - 2 * t * d'' t) t := by
        have h1 := hhd1.sub (((hasDerivAt_id t).const_mul 2).mul hhd2)
        convert h1 using 1
        · ext s; simp [mul_assoc]
        · simp; ring
      have hD : HasDerivAt (fun s => (y s) ^ 3) (3 * (y t) ^ 2 * ((d t * d' t + 2) / y t)) t := by
        have h1 := hhy1.pow 3
        convert h1 using 1
      have hQ := hN.div hD (pow_ne_zero 3 hy_ne)
      exact hQ.congr_deriv (by field_simp [hy_ne])
    exact ⟨hpV_m, hp1_m, hp2_m, hhp1, hhp2⟩
  exact ⟨hrS, hdS, hyS, hpS⟩

lemma jumpLawJetPair_sound {vj0J vj1J pJ JjJ : Jet2}
    {wfs0J law1J : List (Jet2 × Jet2 × Jet2)} {vj0 vj1 p Jj : ℝ → ℝ} {Dom : Set ℝ}
    (h : jumpLawJetPair vj0J vj1J pJ JjJ = some (wfs0J, law1J))
    (hv0 : SoundEx vj0J vj0 Dom) (hv1 : SoundEx vj1J vj1 Dom)
    (hp : SoundEx pJ p Dom) (hJ : SoundEx JjJ Jj Dom) :
    let S := fun z => (1 - p z) + p z * Real.exp (-Jj z)
    List.Forall₂ (fun (a : Jet2 × Jet2 × Jet2) (b : ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) =>
        |b.1| ≤ 1 ∧ SoundEx a.1 b.2.1 Dom ∧ SoundEx a.2.1 b.2.2.1 Dom ∧ SoundEx a.2.2 b.2.2.2 Dom)
      wfs0J
      [(1, fun z => 1 - p z, fun z => (S z)⁻¹, fun z => Real.sqrt (vj0 z)),
       (1, p, fun z => Real.exp (-Jj z) / S z, fun z => Real.sqrt (vj0 z))] ∧
    JetAtomsSound law1J
      [(fun z => 1 - p z, fun z => jumpDrift (vj1 z) (p z) (-Jj z), vj1),
       (p, fun z => jumpDrift (vj1 z) (p z) (-Jj z) + (-Jj z), vj1)] Dom := by
  intro S
  simp only [jumpLawJetPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨eJ, heJ, lS, hlS, s0J, hs0J, invS, hinvS, rfl, rfl⟩
  have hqS : SoundEx ((Jet2.const Ival.one).sub pJ) (fun z => 1 - p z) Dom := (SoundEx.const Ival.one_mem).sub hp
  have heS : SoundEx eJ (fun z => Real.exp (-Jj z)) Dom := SoundEx.jexp heJ hJ.neg
  have hSS : SoundEx (((Jet2.const Ival.one).sub pJ).add (pJ.mul eJ)) S Dom := hqS.add (hp.mul heS)
  have hinvSS : SoundEx invS (fun z => (S z)⁻¹) Dom := SoundEx.jinv hinvS hSS
  have hF2S : SoundEx (eJ.mul invS) (fun z => Real.exp (-Jj z) / S z) Dom := by
    simpa [div_eq_mul_inv] using heS.mul hinvSS
  have hs0S := (SoundEx.jsqrt hs0J hv0).1
  have hdr1S : SoundEx ((jdivInt vj1J 2).neg.sub lS) (fun z => jumpDrift (vj1 z) (p z) (-Jj z)) Dom := by
    have h1 := (hv1.divInt (d := 2) (by decide)).neg
    have h2 := SoundEx.jlog hlS hSS
    have := h1.sub h2
    convert this using 1; ext z; unfold jumpDrift; dsimp only [S]; norm_num
  refine ⟨?_, ?_⟩
  · refine List.Forall₂.cons ⟨by norm_num, hqS, hinvSS, hs0S⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, hp, hF2S, hs0S⟩ List.Forall₂.nil
  · refine ⟨hqS, hdr1S, hv1, hp, ?_, hv1, trivial⟩
    simpa [sub_eq_add_neg] using hdr1S.sub hJ

/-! ### 4. `JumpTree` Certificate Structure, Pure-Kernel Checker, and Soundness -/

inductive JumpTree where
  | exclude : JumpTree
  | accept (c s z1 t1w sgn1 z2 t2w sgn2 : Int) (n : Nat) : JumpTree
  | splitT (tm : Int) (lo hi : JumpTree) : JumpTree
  | splitX (xm : Int) (lo hi : JumpTree) : JumpTree
  | splitV (vm : Int) (lo hi : JumpTree) : JumpTree
  deriving Repr

def checkJumpExclude (t0 t1 x0 x1 v0 v1 : Int) : Bool :=
  let tI : Ival := ⟨t0, t1⟩
  let xI : Ival := ⟨x0, x1⟩
  let vI : Ival := ⟨v0, v1⟩
  match do
    let (rI, _, yI, pI) ← jumpParamsIval tI
    let x2 := xI.sq
    let uI := rI.mul x2
    let VI := (vI.add (uI.divInt 8)).add ((Ival.smulInt 19 x2).divInt 64)
    let vjI := VI.sub (tI.mul x2)
    let JjI := yI.mul xI
    return (
      !(fastBle pI.lo I_FIFTH.hi) ||
      !(fastBle I_TWENTIETH.lo pI.hi) ||
      !(fastBle uI.lo (I_FOUR_FIFTHS.mul vI).hi) ||
      !(fastBle (I_FIFTH.mul vI).lo uI.hi) ||
      !(fastBle vjI.lo SCALE) ||
      !(fastBle I_TWENTY_FIFTH.lo vjI.hi) ||
      !(fastBle JjI.lo I_HALF.hi) ||
      !(fastBle I_TENTH.lo JjI.hi)) with
  | some true => true
  | _ => false

def checkJumpCorner (tc : Int) (rcI ycI pcI : Ival) (xc v0 v1 c s z1 t1w sgn1 : Int) (tv1 : Ival)
    (z2 t2w sgn2 : Int) (tv2 : Ival) (n : Nat) : Option Int := do
  let tcI : Ival := ⟨tc, tc⟩
  let xcI : Ival := ⟨xc, xc⟩
  let v0I : Ival := ⟨v0, v0⟩
  let v1I : Ival := ⟨v1, v1⟩
  let x2c := xcI.sq
  let ucI := rcI.mul x2c
  let baseC := (ucI.divInt 8).add ((Ival.smulInt 19 x2c).divInt 64)
  let V0c := v0I.add baseC
  let V1c := v1I.add baseC
  let tx2c := tcI.mul x2c
  let vj0c := V0c.sub tx2c
  let vj1c := V1c.sub tx2c
  let Jjc := ycI.mul xcI
  let (jm0, jm1) ← jumpLawIvalPair vj0c vj1c pcI Jjc
  let (ms0, ms1) ← msLawIvalPair xcI v0I v1I ucI
  let atoms := jm0 ++ ms0.map (fun (w, m, v) => (w.neg, m, v))
  let ub ← ivalHermiteUB atoms c s n
  let lb1 ← ivalBumpSignedTV jm1 V1c tv1 z1 t1w sgn1
  let lb2 ← ivalBumpSignedTV ms1 V1c tv2 z2 t2w sgn2
  let lb := lb1.add lb2
  let marg := (I_THREE_QUARTERS.mul lb).sub ub
  return marg.lo

def checkJumpXBox (tI rBox yBox pBox : Ival) (x0 x1 v0 v1 z1 t1w sgn1 : Int) (tv1 : Ival)
    (z2 t2w sgn2 : Int) (tv2 : Ival) : Option (Ival × Ival) := do
  let xI : Ival := ⟨x0, x1⟩
  let v0I : Ival := ⟨v0, v0⟩
  let v1I : Ival := ⟨v1, v1⟩
  let xJ := Jet2.var xI
  let x2J := xJ.sq
  let rC := Jet2.const rBox; let yC := Jet2.const yBox; let pC := Jet2.const pBox; let tC := Jet2.const tI
  let uJ := rC.mul x2J
  let baseJ := (jdivInt uJ 8).add (jdivInt (jsmul 19 x2J) 64)
  let V0J := (Jet2.const v0I).add baseJ
  let V1J := (Jet2.const v1I).add baseJ
  let tx2J := tC.mul x2J
  let vj0J := V0J.sub tx2J
  let vj1J := V1J.sub tx2J
  let JjJ := yC.mul xJ
  let (jm0Wfs, jm1J) ← jumpLawJetPair vj0J vj1J pC JjJ
  let (ms0Wfs, ms1J) ← msLawJetPair xJ (Jet2.const v0I) (Jet2.const v1I) uJ
  let Mubx ← jetCallCurv (jm0Wfs ++ ms0Wfs)
  let jb1 ← jetBumpSignedTV jm1J V1J tv1 z1 t1w sgn1
  let jb2 ← jetBumpSignedTV ms1J V1J tv2 z2 t2w sgn2
  let Mlbx := jb1.d2.iabs.add jb2.d2.iabs
  return (Mubx, Mlbx)

def checkJumpTBox (tI xI : Ival) (v0 v1 z1 t1w sgn1 : Int) (tv1 : Ival)
    (z2 t2w sgn2 : Int) (tv2 : Ival) : Option (Ival × Ival) := do
  let v0I : Ival := ⟨v0, v0⟩
  let v1I : Ival := ⟨v1, v1⟩
  let tJ := Jet2.var tI; let xC := Jet2.const xI; let x2C := xC.sq
  let (rJt, _, yJt, pJt) ← jumpParamsJet tJ
  let uJt := rJt.mul x2C
  let baseJt := (jdivInt uJt 8).add (jdivInt (jsmul 19 x2C) 64)
  let V0Jt := (Jet2.const v0I).add baseJt
  let V1Jt := (Jet2.const v1I).add baseJt
  let tx2Jt := tJ.mul x2C
  let vj0Jt := V0Jt.sub tx2Jt
  let vj1Jt := V1Jt.sub tx2Jt
  let JjJt := yJt.mul xC
  let (jm0WfsT, jm1Jt) ← jumpLawJetPair vj0Jt vj1Jt pJt JjJt
  let (ms0WfsT, ms1Jt) ← msLawJetPair xC (Jet2.const v0I) (Jet2.const v1I) uJt
  let MubT ← jetCallCurv (jm0WfsT ++ ms0WfsT)
  let jb1T ← jetBumpSignedTV jm1Jt V1Jt tv1 z1 t1w sgn1
  let jb2T ← jetBumpSignedTV ms1Jt V1Jt tv2 z2 t2w sgn2
  let MlbT := jb1T.d2.iabs.add jb2T.d2.iabs
  return (MubT, MlbT)

def checkJumpAccept (t0 t1 x0 x1 v0 v1 c s z1 t1w sgn1 z2 t2w sgn2 : Int) (n : Nat) : Bool :=
  if fastBle t0 t1 && fastBle x0 x1 && fastBle v0 v1 && fastBle 1 v0 &&
     fastBle 1 s && fastBle 1 t1w && fastBle 1 t2w then
    let tI : Ival := ⟨t0, t1⟩
    let xI : Ival := ⟨x0, x1⟩
    let v0I : Ival := ⟨v0, v0⟩
    match (do
      -- 1. Domain positivity on `[t0, t1] × [x0, x1]` at `v0`
      let (rBox, _, yBox, pBox) ← jumpParamsIval tI
      let x2Box := xI.sq
      let uBox := rBox.mul x2Box
      let V0Box := (v0I.add (uBox.divInt 8)).add ((Ival.smulInt 19 x2Box).divInt 64)
      let vj0Box := V0Box.sub (tI.mul x2Box)
      if fastBle 1 pBox.lo && !(fastBle SCALE pBox.hi) && fastBle 1 vj0Box.lo &&
         fastBle 1 uBox.lo && fastBle 1 (v0I.sub (uBox.divInt 2)).lo then do
        -- 2. Precompute `tv1, tv2` and endpoint `t`-params ONCE, then check 4 corners
        let tv1 ← ivalBumpTV z1 t1w
        let tv2 ← ivalBumpTV z2 t2w
        let (rc0, _, yc0, pc0) ← jumpParamsIval ⟨t0, t0⟩
        let (rc1, _, yc1, pc1) ← jumpParamsIval ⟨t1, t1⟩
        let m00 ← checkJumpCorner t0 rc0 yc0 pc0 x0 v0 v1 c s z1 t1w sgn1 tv1 z2 t2w sgn2 tv2 n
        let m01 ← checkJumpCorner t0 rc0 yc0 pc0 x1 v0 v1 c s z1 t1w sgn1 tv1 z2 t2w sgn2 tv2 n
        let m10 ← checkJumpCorner t1 rc1 yc1 pc1 x0 v0 v1 c s z1 t1w sgn1 tv1 z2 t2w sgn2 tv2 n
        let m11 ← checkJumpCorner t1 rc1 yc1 pc1 x1 v0 v1 c s z1 t1w sgn1 tv1 z2 t2w sgn2 tv2 n
        let minMarg := fastMin (fastMin m00 m01) (fastMin m10 m11)
        if fastBle 1 minMarg then do
          -- 3. `t`-direction curvature on `[t0, t1]` with `x` constant box
          let (MubT, MlbT) ← checkJumpTBox tI xI v0 v1 z1 t1w sgn1 tv1 z2 t2w sgn2 tv2
          -- 4. Single `x`-direction curvature pass over `[t0, t1]` box
          let (MubX, MlbX) ← checkJumpXBox tI rBox yBox pBox x0 x1 v0 v1 z1 t1w sgn1 tv1 z2 t2w sgn2 tv2
          let dt := fastSub t1 t0
          let dx := fastSub x1 x0
          let dt2_8 := (Ival.mk dt dt).sq.divInt 8
          let dx2_8 := (Ival.mk dx dx).sq.divInt 8
          let remT := dt2_8.mul (MubT.add (I_THREE_QUARTERS.mul MlbT))
          let remX := dx2_8.mul (MubX.add (I_THREE_QUARTERS.mul MlbX))
          let rem := remT.add remX
          return fastBle rem.hi minMarg
        else none
      else none) with
    | some true => true
    | _ => false
  else false

def checkJumpTree : JumpTree → Int → Int → Int → Int → Int → Int → Bool
  | .exclude, t0, t1, x0, x1, v0, v1 => checkJumpExclude t0 t1 x0 x1 v0 v1
  | .accept c s z1 t1w sgn1 z2 t2w sgn2 n, t0, t1, x0, x1, v0, v1 =>
      checkJumpAccept t0 t1 x0 x1 v0 v1 c s z1 t1w sgn1 z2 t2w sgn2 n
  | .splitT tm lo hi, t0, t1, x0, x1, v0, v1 =>
      fastBle t0 tm && fastBle tm t1 &&
      checkJumpTree lo t0 tm x0 x1 v0 v1 && checkJumpTree hi tm t1 x0 x1 v0 v1
  | .splitX xm lo hi, t0, t1, x0, x1, v0, v1 =>
      fastBle x0 xm && fastBle xm x1 &&
      checkJumpTree lo t0 t1 x0 xm v0 v1 && checkJumpTree hi t0 t1 xm x1 v0 v1
  | .splitV vm lo hi, t0, t1, x0, x1, v0, v1 =>
      fastBle v0 vm && fastBle vm v1 &&
      checkJumpTree lo t0 t1 x0 x1 v0 vm && checkJumpTree hi t0 t1 x0 x1 vm v1

/-! ### 5. Soundness of `JumpTree` (`checkJumpExclude`, `checkJumpCorner`, `checkJumpXSlice`, `checkJumpAccept`, `checkJumpTree_sound`) -/

private lemma match_some_true {o : Option Bool}
    (h : (match o with | some true => true | _ => false) = true) : o = some true := by
  cases o with
  | none => cases h
  | some b => cases b <;> simp_all

private lemma bind_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y :=
  Option.bind_eq_some_iff.mp h

private lemma ite_none_some {α : Type} {P : Prop} [Decidable P] {o : Option α} {x : α}
    (h : (if P then o else none) = some x) : P ∧ o = some x := by
  split_ifs at h with hp; exact ⟨hp, h⟩

private lemma forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact List.Forall₂.cons hab ih

lemma checkJumpExclude_sound {t0 t1 x0 x1 v0 v1 : Int} {a : JumpParams} {b : MultiParams}
    (hsig : signature a.law = signature b.law)
    (ht : (Ival.mk t0 t1).mem (a.p.val * (1 - a.p.val) * (-a.J.val / (-b.J.val)) ^ 2))
    (hx : (Ival.mk x0 x1).mem (-b.J.val)) (hv : (Ival.mk v0 v1).mem b.v.val)
    (hchk : checkJumpExclude t0 t1 x0 x1 v0 v1 = true) : False := by
  obtain ⟨_, _, hx0, _, hv0, _, hr_eq, hy_eq, hp_eq, _, _, hav_eq⟩ := jump_overlap_t_bounds hsig
  set x := -b.J.val
  set y := -a.J.val / x
  set r := b.v.val * b.η.val / x ^ 2
  set t := a.p.val * (1 - a.p.val) * y ^ 2
  have hx_pos : 0 < x := by linarith
  have hvb_pos : 0 < b.v.val := by linarith
  have hu_eq : b.v.val * b.η.val = r * x ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hx_pos.ne')).symm
  have hJj_eq : -a.J.val = y * x := (div_mul_cancel₀ _ hx_pos.ne').symm
  unfold checkJumpExclude at hchk
  have hchk := match_some_true hchk
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Bool.or_eq_true, or_assoc, Bool.not_eq_true', fastBle_eq,
    decide_eq_false_iff_not, not_le] at hchk
  rcases hchk with ⟨⟨rI, dI, yI, pI⟩, hpI, hchk⟩
  obtain ⟨hr_m, _, hy_m, hp_m⟩ := jumpParamsIval_sound hpI ht
  have hx2_m := Ival.sq_mem hx
  have hu_m : (rI.mul (Ival.mk x0 x1).sq).mem (b.v.val * b.η.val) := by
    rw [hu_eq, hr_eq]; exact Ival.mul_mem hr_m hx2_m
  have hV_m : (((Ival.mk v0 v1).add ((rI.mul (Ival.mk x0 x1).sq).divInt 8)).add
      ((Ival.smulInt 19 (Ival.mk x0 x1).sq).divInt 64)).mem
      (b.v.val + (r * x ^ 2) / 8 + 19 * x ^ 2 / 64) := by
    rw [← hu_eq]
    exact Ival.add_mem (Ival.add_mem hv (by simpa using Ival.divInt_mem (d := 8) (by decide) hu_m))
      (by simpa using Ival.divInt_mem (d := 64) (by decide) (by simpa using Ival.smulInt_mem 19 hx2_m))
  have hvj_m : ((((Ival.mk v0 v1).add ((rI.mul (Ival.mk x0 x1).sq).divInt 8)).add
      ((Ival.smulInt 19 (Ival.mk x0 x1).sq).divInt 64)).sub ((Ival.mk t0 t1).mul (Ival.mk x0 x1).sq)).mem a.v.val := by
    rw [hav_eq]; exact Ival.sub_mem hV_m (Ival.mul_mem ht hx2_m)
  have hJj_m : (yI.mul ⟨x0, x1⟩).mem (-a.J.val) := by
    rw [hJj_eq, hy_eq]; exact Ival.mul_mem hy_m hx
  rw [← hp_eq] at hp_m
  rcases hchk with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · linarith [hp_m.1, I_FIFTH_mem.2, a.p.2.2, toReal_lt h1]
  · linarith [hp_m.2, I_TWENTIETH_mem.1, a.p.2.1, toReal_lt h2]
  · have hle : b.v.val * b.η.val ≤ (4 / 5 : ℝ) * b.v.val := by nlinarith [b.η.2.2, hvb_pos]
    linarith [hu_m.1, (Ival.mul_mem I_FOUR_FIFTHS_mem hv).2, toReal_lt h3]
  · have hge : (1 / 5 : ℝ) * b.v.val ≤ b.v.val * b.η.val := by nlinarith [b.η.2.1, hvb_pos]
    linarith [hu_m.2, (Ival.mul_mem I_FIFTH_mem hv).1, toReal_lt h4]
  · linarith [hvj_m.1, a.v.2.2, toReal_scale, toReal_lt h5]
  · linarith [hvj_m.2, a.v.2.1, I_TWENTY_FIFTH_mem.1, toReal_lt h6]
  · have hle : -a.J.val ≤ 1 / 2 := by linarith [a.J.2.1]
    linarith [hJj_m.1, I_HALF_mem.2, toReal_lt h7]
  · have hge : 1 / 10 ≤ -a.J.val := by linarith [a.J.2.2]
    linarith [hJj_m.2, I_TENTH_mem.1, toReal_lt h8]

noncomputable def jumpBump1 (z1 t1w sgn1 v1 : Int) (tt xx : ℝ) : ℝ :=
  let p := RadicalJump.weight tt; let Jj := jMag tt xx
  let vj1 := jBaseVar tt xx (toReal v1); let V1 := jTotVar tt xx (toReal v1)
  (if sgn1 < 0 then (-1 : ℝ) else 1) *
    (((1 - p) * gaussBump (toReal z1) (toReal t1w) (jumpDrift vj1 p (-Jj)) vj1 +
      p * gaussBump (toReal z1) (toReal t1w) (jumpDrift vj1 p (-Jj) + (-Jj)) vj1) -
     gaussBump (toReal z1) (toReal t1w) (-V1 / 2) V1) / bumpTV (toReal z1) (toReal t1w)

noncomputable def jumpBump2 (z2 t2w sgn2 v1 : Int) (tt xx : ℝ) : ℝ :=
  let u := jU tt xx; let V1 := jTotVar tt xx (toReal v1)
  (if sgn2 < 0 then (-1 : ℝ) else 1) *
    (((1 / 2 : ℝ) * gaussBump (toReal z2) (toReal t2w) (multiScaleDrift (toReal v1) (u / toReal v1) (-xx)) (toReal v1) +
      (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2w) (multiScaleDrift (toReal v1) (u / toReal v1) (-xx) + (-xx)) (toReal v1 + u) +
      (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2w) (multiScaleDrift (toReal v1) (u / toReal v1) (-xx) - (-xx) / 2) (toReal v1 - u / 2)) -
     gaussBump (toReal z2) (toReal t2w) (-V1 / 2) V1) / bumpTV (toReal z2) (toReal t2w)

noncomputable def jumpBumpSum (z1 t1w sgn1 z2 t2w sgn2 v1 : Int) (tt xx : ℝ) : ℝ :=
  jumpBump1 z1 t1w sgn1 v1 tt xx + jumpBump2 z2 t2w sgn2 v1 tt xx

noncomputable def jumpCallDiff (v0 : Int) (K' : ℝ) (tt xx : ℝ) : ℝ :=
  let u := jU tt xx; let p := RadicalJump.weight tt; let Jj := jMag tt xx
  let vj0 := jBaseVar tt xx (toReal v0)
  let Sj := (1 - p) + p * Real.exp (-Jj)
  let e1 := Real.exp (toReal v0 / 2)
  let e2 := Real.exp (-xx + (toReal v0 + u) / 2)
  let e3 := Real.exp (xx / 2 + (toReal v0 - u / 2) / 2)
  let Sms := (1 / 2 : ℝ) * e1 + (1 / 4 : ℝ) * e2 + (1 / 4 : ℝ) * e3
  (1 - p) * gCall Sj⁻¹ (Real.sqrt vj0) K' + p * gCall (Real.exp (-Jj) / Sj) (Real.sqrt vj0) K' -
  ((1 / 2 : ℝ) * gCall (e1 / Sms) (Real.sqrt (toReal v0)) K' +
   (1 / 4 : ℝ) * gCall (e2 / Sms) (Real.sqrt (toReal v0 + u)) K' +
   (1 / 4 : ℝ) * gCall (e3 / Sms) (Real.sqrt (toReal v0 - u / 2)) K')

lemma checkJumpCorner_sound {tc xc v0 v1 c s z1 t1w sgn1 z2 t2w sgn2 m : Int}
    {rcI ycI pcI tv1 tv2 : Ival} {n : Nat}
    (hv0_pos : 0 < toReal v0) (hv01 : toReal v0 ≤ toReal v1)
    (hr_m : rcI.mem (RadicalJump.spread (toReal tc)))
    (hy_m : ycI.mem (RadicalJump.magnitude (toReal tc)))
    (hp_m : pcI.mem (RadicalJump.weight (toReal tc)))
    (htv1 : tv1.mem (bumpTV (toReal z1) (toReal t1w)))
    (htv2 : tv2.mem (bumpTV (toReal z2) (toReal t2w)))
    (hp_pos : 0 < RadicalJump.weight (toReal tc))
    (hp_lt1 : RadicalJump.weight (toReal tc) < 1)
    (hvj0_pos : 0 < jBaseVar (toReal tc) (toReal xc) (toReal v0))
    (hu_pos : 0 < jU (toReal tc) (toReal xc))
    (hv3_pos : 0 < toReal v0 - jU (toReal tc) (toReal xc) / 2)
    (hchk : checkJumpCorner tc rcI ycI pcI xc v0 v1 c s z1 t1w sgn1 tv1 z2 t2w sgn2 tv2 n = some m)
    {K : ℝ} (hK : 0 < K) :
    toReal m ≤ (3 / 4 : ℝ) * jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 (toReal tc) (toReal xc) -
      |callPrice (jumpMeasure (jBaseVar (toReal tc) (toReal xc) (toReal v0)) (RadicalJump.weight (toReal tc)) (-jMag (toReal tc) (toReal xc))) 1 K -
       callPrice (multiScaleMeasure (toReal v0) (jU (toReal tc) (toReal xc) / toReal v0) (-toReal xc)) 1 K| := by
  let t := toReal tc; let x := toReal xc
  let u := jU t x; let p := RadicalJump.weight t; let Jj := jMag t x
  let vj0 := jBaseVar t x (toReal v0); let vj1 := jBaseVar t x (toReal v1)
  let V1 := jTotVar t x (toReal v1)
  have hv1_pos : 0 < toReal v1 := lt_of_lt_of_le hv0_pos hv01
  simp only [checkJumpCorner, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hchk
  rcases hchk with ⟨⟨jm0, jm1⟩, hjm, ⟨ms0, ms1⟩, hms, ubI, hub, lb1I, hlb1, lb2I, hlb2, rfl⟩
  set x2c := (Ival.mk xc xc).sq
  set ucI := rcI.mul x2c
  set baseC := (ucI.divInt 8).add ((Ival.smulInt 19 x2c).divInt 64)
  set V0c := (Ival.mk v0 v0).add baseC
  set V1c := (Ival.mk v1 v1).add baseC
  set tx2c := (Ival.mk tc tc).mul x2c
  set vj0c := V0c.sub tx2c
  set vj1c := V1c.sub tx2c
  set Jjc := ycI.mul ⟨xc, xc⟩
  have hx2_m := Ival.sq_mem (mem_pt xc)
  have hu_m : ucI.mem u := Ival.mul_mem hr_m hx2_m
  have hbase_m : baseC.mem (u / 8 + 19 * x ^ 2 / 64) :=
    Ival.add_mem (by simpa using Ival.divInt_mem (d := 8) (by decide) hu_m)
      (by simpa using Ival.divInt_mem (d := 64) (by decide) (by simpa using Ival.smulInt_mem 19 hx2_m))
  have hV0_m : V0c.mem (jTotVar t x (toReal v0)) := by
    have := Ival.add_mem (mem_pt v0) hbase_m
    simpa [jTotVar, add_assoc] using this
  have hV1_m : V1c.mem V1 := by
    have := Ival.add_mem (mem_pt v1) hbase_m
    simpa [V1, jTotVar, add_assoc] using this
  have htx2_m : tx2c.mem (t * x ^ 2) := Ival.mul_mem (mem_pt tc) hx2_m
  have hvj0_m : vj0c.mem vj0 := Ival.sub_mem hV0_m htx2_m
  have hvj1_m : vj1c.mem vj1 := Ival.sub_mem hV1_m htx2_m
  have hJj_m : Jjc.mem Jj := Ival.mul_mem hy_m (mem_pt xc)
  obtain ⟨hjm0_m, hjm1_m⟩ := jumpLawIvalPair_sound hjm hvj0_m hvj1_m hp_m hJj_m
  obtain ⟨hms0_m, hms1_m⟩ := msLawIvalPair_sound hv0_pos hv1_pos hms (mem_pt xc) (mem_pt v0) (mem_pt v1) hu_m
  let atoms : List GaussComp :=
    [⟨1 - p, jumpDrift vj0 p (-Jj), vj0⟩,
     ⟨p, jumpDrift vj0 p (-Jj) + (-Jj), vj0⟩,
     ⟨-(1 / 2), multiScaleDrift (toReal v0) (u / toReal v0) (-x), toReal v0⟩,
     ⟨-(1 / 4), multiScaleDrift (toReal v0) (u / toReal v0) (-x) + (-x), toReal v0 + u⟩,
     ⟨-(1 / 4), multiScaleDrift (toReal v0) (u / toReal v0) (-x) - (-x) / 2, toReal v0 - u / 2⟩]
  have hatoms : AtomsMem (jm0 ++ ms0.map fun (w, mm, vv) => (w.neg, mm, vv)) atoms := by
    rcases jm0 with _ | ⟨⟨jw1, jm1', jv1⟩, _ | ⟨⟨jw2, jm2', jv2⟩, _ | _⟩⟩
    · cases hjm0_m
    · cases hjm0_m.2.2.2
    · rcases ms0 with _ | ⟨⟨w1, m1, vv1⟩, _ | ⟨⟨w2, m2, vv2⟩, _ | ⟨⟨w3, m3, vv3⟩, _ | _⟩⟩⟩
      · cases hms0_m
      · cases hms0_m.2.2.2
      · cases hms0_m.2.2.2.2.2.2
      · exact ⟨hjm0_m.1, hjm0_m.2.1, hjm0_m.2.2.1, hjm0_m.2.2.2.1, hjm0_m.2.2.2.2.1, hjm0_m.2.2.2.2.2.1,
               Ival.neg_mem hms0_m.1, hms0_m.2.1, hms0_m.2.2.1,
               Ival.neg_mem hms0_m.2.2.2.1, hms0_m.2.2.2.2.1, hms0_m.2.2.2.2.2.1,
               Ival.neg_mem hms0_m.2.2.2.2.2.2.1, hms0_m.2.2.2.2.2.2.2.1, hms0_m.2.2.2.2.2.2.2.2.1, trivial⟩
      · cases hms0_m.2.2.2.2.2.2.2.2.2
    · cases hjm0_m.2.2.2.2.2.2
  have hbal : (atoms.map fun g => g.w * Real.exp (g.m + g.v / 2)).sum = 0 := by
    simp only [atoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hjmart := (jumpMeasure_isMartingaleLaw hvj0_pos.le hp_pos.le hp_lt1 (J := -Jj)).integral_exp
    unfold jumpMeasure at hjmart
    rw [integral_add_smul (by linarith) hp_pos.le (integrable_exp_gaussianReal _ _)
      (integrable_exp_gaussianReal _ _), integral_exp_gaussianReal, integral_exp_gaussianReal,
      Real.coe_toNNReal _ hvj0_pos.le] at hjmart
    have hmmart := (multiScaleMeasure_isMartingaleLaw' (u := u) (J := -x) hv0_pos (by linarith) hv3_pos.le).integral_exp
    unfold multiScaleMeasure at hmmart
    have e1 : toReal v0 * (1 + u / toReal v0) = toReal v0 + u := by field_simp [hv0_pos.ne']
    have e2 : toReal v0 * (1 - u / toReal v0 / 2) = toReal v0 - u / 2 := by field_simp [hv0_pos.ne']
    rw [e1, e2, integral_add3_smul (by norm_num) (by norm_num) (by norm_num)
      (integrable_exp_gaussianReal _ _) (integrable_exp_gaussianReal _ _) (integrable_exp_gaussianReal _ _),
      integral_exp_gaussianReal, integral_exp_gaussianReal, integral_exp_gaussianReal,
      Real.coe_toNNReal _ hv0_pos.le, Real.coe_toNNReal _ (by linarith : 0 ≤ toReal v0 + u),
      Real.coe_toNNReal _ hv3_pos.le] at hmmart
    linarith
  have hub_bd := ivalHermiteUB_sound hub hatoms hbal hK
  have hcall_eq :
      (atoms.map fun g => g.w * callPrice (gaussianReal g.m g.v.toNNReal) 1 K).sum =
      callPrice (jumpMeasure vj0 p (-Jj)) 1 K -
      callPrice (multiScaleMeasure (toReal v0) (u / toReal v0) (-x)) 1 K := by
    rw [callPrice_jumpMeasure hp_pos.le hp_lt1.le, callPrice_multiScaleMeasure]
    have e3 : toReal v0 * (1 + u / toReal v0) = toReal v0 + u := by field_simp [hv0_pos.ne']
    have e4 : toReal v0 * (1 - u / toReal v0 / 2) = toReal v0 - u / 2 := by field_simp [hv0_pos.ne']
    rw [e3, e4]
    simp only [atoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  rw [hcall_eq] at hub_bd
  have hlb1_m := ivalBumpSignedTV_sound htv1 hlb1 hjm1_m hV1_m
  have hlb2_m := ivalBumpSignedTV_sound htv2 hlb2 hms1_m hV1_m
  have hlb1_eq : lb1I.mem (jumpBump1 z1 t1w sgn1 v1 t x) := by
    convert hlb1_m using 1
    dsimp only [jumpBump1, p, Jj, vj1, V1, t, x]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hlb2_eq : lb2I.mem (jumpBump2 z2 t2w sgn2 v1 t x) := by
    convert hlb2_m using 1
    dsimp only [jumpBump2, u, V1, t, x]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  have hprod_m := Ival.mul_mem I_THREE_QUARTERS_mem (Ival.add_mem hlb1_eq hlb2_eq)
  have hsub_lo : toReal (((I_THREE_QUARTERS.mul (lb1I.add lb2I)).sub ubI).lo) =
      toReal (I_THREE_QUARTERS.mul (lb1I.add lb2I)).lo - toReal ubI.hi := by
    simp [Ival.sub, Ival.add, Ival.neg, fastAdd_eq, fastNeg_eq, toReal_add, toReal_neg, sub_eq_add_neg]
  rw [hsub_lo]
  dsimp only [t, x, u, p, Jj, vj0] at hprod_m hub_bd
  unfold jumpBumpSum
  linarith [hprod_m.1, hub_bd]

/-- Helper: `x`-direction 2nd-derivative bounds along ANY fixed `t ∈ [t0, t1]` from ONE `checkJumpXBox` call! -/
lemma checkJumpXBox_sound {rBox yBox pBox tv1 tv2 Mubx Mlbx : Ival}
    {t0 t1 x0 x1 v0 v1 z1 t1w sgn1 z2 t2w sgn2 : Int} {t : ℝ}
    (ht_m : t ∈ Icc (toReal t0) (toReal t1))
    (hr_m : rBox.mem (RadicalJump.spread t))
    (hy_m : yBox.mem (RadicalJump.magnitude t))
    (hp_m : pBox.mem (RadicalJump.weight t))
    (htv1 : tv1.mem (bumpTV (toReal z1) (toReal t1w)))
    (htv2 : tv2.mem (bumpTV (toReal z2) (toReal t2w)))
    (hv0_pos : 0 < toReal v0) (hv1_pos : 0 < toReal v1)
    (hchk : checkJumpXBox ⟨t0, t1⟩ rBox yBox pBox x0 x1 v0 v1 z1 t1w sgn1 tv1 z2 t2w sgn2 tv2 = some (Mubx, Mlbx)) :
    (∃ gx gx' : ℝ → ℝ, ∀ y ∈ Icc (toReal x0) (toReal x1),
      HasDerivAt (fun y => jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 t y) (gx y) y ∧
      HasDerivAt gx (gx' y) y ∧ |gx' y| ≤ toReal Mlbx.hi) ∧
    (∀ K' : ℝ, 0 < K' →
      ∃ fx fx' : ℝ → ℝ, ∀ y ∈ Icc (toReal x0) (toReal x1),
        HasDerivAt (fun y => jumpCallDiff v0 K' t y) (fx y) y ∧
        HasDerivAt fx (fx' y) y ∧ |fx' y| ≤ toReal Mubx.hi) := by
  simp only [checkJumpXBox, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hchk
  rcases hchk with ⟨⟨jm0Wfs, jm1J⟩, hjm, ⟨ms0Wfs, ms1J⟩, hms, Mub', hMub, jb1, hjb1, jb2, hjb2, rfl, rfl⟩
  set xI : Ival := ⟨x0, x1⟩
  set xJ := Jet2.var xI; set x2J := xJ.sq
  set rC := Jet2.const rBox; set yC := Jet2.const yBox; set pC := Jet2.const pBox; set tC := Jet2.const ⟨t0, t1⟩
  set uJ := rC.mul x2J
  set baseJ := (jdivInt uJ 8).add (jdivInt (jsmul 19 x2J) 64)
  set V0J := (Jet2.const ⟨v0, v0⟩).add baseJ
  set V1J := (Jet2.const ⟨v1, v1⟩).add baseJ
  set tx2J := tC.mul x2J
  set vj0J := V0J.sub tx2J
  set vj1J := V1J.sub tx2J
  set JjJ := yC.mul xJ
  set Dom : Set ℝ := Icc (toReal x0) (toReal x1)
  have hxS : SoundEx xJ id Dom := SoundEx.var
  have huS : SoundEx uJ (jU t) Dom := (SoundEx.const hr_m).mul hxS.sq
  have hbaseS : SoundEx baseJ (fun y => jU t y / 8 + 19 * y ^ 2 / 64) Dom :=
    SoundEx.add (by simpa using huS.divInt (d := 8) (by decide))
      (by simpa using (hxS.sq.smul 19).divInt (d := 64) (by decide))
  have hV0S : SoundEx V0J (fun y => jTotVar t y (toReal v0)) Dom := by
    have := (SoundEx.const (mem_pt v0)).add hbaseS
    convert this using 1; ext y; unfold jTotVar; ring
  have hV1S : SoundEx V1J (fun y => jTotVar t y (toReal v1)) Dom := by
    have := (SoundEx.const (mem_pt v1)).add hbaseS
    convert this using 1; ext y; unfold jTotVar; ring
  have htx2S : SoundEx tx2J (fun y => t * y ^ 2) Dom :=
    (SoundEx.const (show (Ival.mk t0 t1).mem t from ht_m)).mul hxS.sq
  have hvj0S : SoundEx vj0J (fun y => jBaseVar t y (toReal v0)) Dom := hV0S.sub htx2S
  have hvj1S : SoundEx vj1J (fun y => jBaseVar t y (toReal v1)) Dom := hV1S.sub htx2S
  have hJjS : SoundEx JjJ (jMag t) Dom := (SoundEx.const hy_m).mul hxS
  obtain ⟨hjm0WfsS, hjm1JS⟩ := jumpLawJetPair_sound hjm hvj0S hvj1S (SoundEx.const hp_m) hJjS
  obtain ⟨hms0WfsS, hms1JS⟩ := msLawJetPair_sound (fun _ _ => hv0_pos) (fun _ _ => hv1_pos)
    hms hxS (SoundEx.const (mem_pt v0)) (SoundEx.const (mem_pt v1)) huS
  have hjb1S := jetBumpSignedTV_sound htv1 hjb1 hjm1JS hV1S
  have hjb2S := jetBumpSignedTV_sound htv2 hjb2 hms1JS hV1S
  obtain ⟨g1', g1'', hg1d⟩ := hjb1S.deriv2_bound
  obtain ⟨g2', g2'', hg2d⟩ := hjb2S.deriv2_bound
  refine ⟨⟨fun y => g1' y + g2' y, fun y => g1'' y + g2'' y, fun y hy => ?_⟩, ?_⟩
  · have h1 := hg1d y hy; have h2 := hg2d y hy
    have hgX_eq : (fun y => jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 t y) = fun z =>
        (if sgn1 < 0 then (-1 : ℝ) else 1) *
          ((List.map (fun g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) => g.1 z * gaussBump (toReal z1) (toReal t1w) (g.2.1 z) (g.2.2 z))
              [(fun _ => 1 - RadicalJump.weight t, fun z => jumpDrift (jBaseVar t z (toReal v1)) (RadicalJump.weight t) (-jMag t z), fun z => jBaseVar t z (toReal v1)),
               (fun _ => RadicalJump.weight t, fun z => jumpDrift (jBaseVar t z (toReal v1)) (RadicalJump.weight t) (-jMag t z) + (-jMag t z), fun z => jBaseVar t z (toReal v1))]).sum -
           gaussBump (toReal z1) (toReal t1w) (-jTotVar t z (toReal v1) / 2) (jTotVar t z (toReal v1))) / bumpTV (toReal z1) (toReal t1w) +
        (if sgn2 < 0 then (-1 : ℝ) else 1) *
          ((List.map (fun g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) => g.1 z * gaussBump (toReal z2) (toReal t2w) (g.2.1 z) (g.2.2 z))
              [(fun _ => 1 / 2, fun z => multiScaleDrift (toReal v1) (jU t z / toReal v1) (-z), fun _ => toReal v1),
               (fun _ => 1 / 4, fun z => multiScaleDrift (toReal v1) (jU t z / toReal v1) (-z) + (-z), fun z => toReal v1 + jU t z),
               (fun _ => 1 / 4, fun z => multiScaleDrift (toReal v1) (jU t z / toReal v1) (-z) - (-z) / 2, fun z => toReal v1 - jU t z / 2)]).sum -
           gaussBump (toReal z2) (toReal t2w) (-jTotVar t z (toReal v1) / 2) (jTotVar t z (toReal v1))) / bumpTV (toReal z2) (toReal t2w) := by
      ext z; dsimp only [jumpBumpSum, jumpBump1, jumpBump2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
    refine ⟨?_, h1.2.1.add h2.2.1, ?_⟩
    · rw [hgX_eq]; exact h1.1.add h2.1
    · calc |g1'' y + g2'' y| ≤ |g1'' y| + |g2'' y| := abs_add_le _ _
        _ ≤ toReal jb1.d2.iabs.hi + toReal jb2.d2.iabs.hi := add_le_add h1.2.2 h2.2.2
        _ = toReal (jb1.d2.iabs.add jb2.d2.iabs).hi := by simp [Ival.add, fastAdd_eq, toReal_add]
  · intro K' hK'
    obtain ⟨d1, d2, hd⟩ := jetCallCurv_sound hK' hMub (forall₂_append hjm0WfsS hms0WfsS)
    refine ⟨d1, d2, fun y hy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hd y hy
    refine ⟨?_, h2, h3⟩
    have hf_eq : (fun y : ℝ => jumpCallDiff v0 K' t y) =
        fun z => (List.map (fun b : ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) => b.1 * (b.2.1 z * gCall (b.2.2.1 z) (b.2.2.2 z) K'))
          ([(1, fun _ => 1 - RadicalJump.weight t,
              fun z => ((1 - RadicalJump.weight t) + RadicalJump.weight t * Real.exp (-jMag t z))⁻¹,
              fun z => Real.sqrt (jBaseVar t z (toReal v0))),
            (1, fun _ => RadicalJump.weight t,
              fun z => Real.exp (-jMag t z) / ((1 - RadicalJump.weight t) + RadicalJump.weight t * Real.exp (-jMag t z)),
              fun z => Real.sqrt (jBaseVar t z (toReal v0)))] ++
           [(-1, fun _ => 1 / 2,
              fun z => Real.exp (toReal v0 / 2) /
                ((1 / 2 : ℝ) * Real.exp (toReal v0 / 2) + (1 / 4 : ℝ) * Real.exp (-z + (toReal v0 + jU t z) / 2) +
                 (1 / 4 : ℝ) * Real.exp (z / 2 + (toReal v0 - jU t z / 2) / 2)),
              fun _ => Real.sqrt (toReal v0)),
            (-1, fun _ => 1 / 4,
              fun z => Real.exp (-z + (toReal v0 + jU t z) / 2) /
                ((1 / 2 : ℝ) * Real.exp (toReal v0 / 2) + (1 / 4 : ℝ) * Real.exp (-z + (toReal v0 + jU t z) / 2) +
                 (1 / 4 : ℝ) * Real.exp (z / 2 + (toReal v0 - jU t z / 2) / 2)),
              fun z => Real.sqrt (toReal v0 + jU t z)),
            (-1, fun _ => 1 / 4,
              fun z => Real.exp (z / 2 + (toReal v0 - jU t z / 2) / 2) /
                ((1 / 2 : ℝ) * Real.exp (toReal v0 / 2) + (1 / 4 : ℝ) * Real.exp (-z + (toReal v0 + jU t z) / 2) +
                 (1 / 4 : ℝ) * Real.exp (z / 2 + (toReal v0 - jU t z / 2) / 2)),
              fun z => Real.sqrt (toReal v0 - jU t z / 2))])).sum := by
      ext z; dsimp only [jumpCallDiff]
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero]
      ring
    rw [hf_eq]; exact h1

private lemma rem_mul_le {a0 a1 : Int} {Mub Mlb : Ival}
    (hMub_nn : 0 ≤ toReal Mub.hi) (hMlb_nn : 0 ≤ toReal Mlb.hi) :
    (toReal a1 - toReal a0) ^ 2 / 8 * (toReal Mub.hi + (3 / 4 : ℝ) * toReal Mlb.hi) ≤
    toReal (((Ival.mk (a1 - a0) (a1 - a0)).sq.divInt 8).mul
      (Mub.add (I_THREE_QUARTERS.mul Mlb))).hi := by
  have hd2_m : ((Ival.mk (a1 - a0) (a1 - a0)).sq.divInt 8).mem ((toReal a1 - toReal a0) ^ 2 / 8) := by
    have hd : (Ival.mk (a1 - a0) (a1 - a0)).mem (toReal a1 - toReal a0) := by
      rw [← toReal_sub]; exact mem_pt _
    simpa using Ival.divInt_mem (d := 8) (by decide) (Ival.sq_mem hd)
  have h3 : (3 / 4 : ℝ) * toReal Mlb.hi ≤ toReal (I_THREE_QUARTERS.mul Mlb).hi := by
    calc (3 / 4 : ℝ) * toReal Mlb.hi
        ≤ toReal I_THREE_QUARTERS.hi * toReal Mlb.hi :=
          mul_le_mul_of_nonneg_right I_THREE_QUARTERS_mem.2 hMlb_nn
      _ ≤ toReal (mulHi I_THREE_QUARTERS.hi Mlb.hi) := toReal_mulHi _ _
      _ ≤ _ := by
          apply toReal_mono
          exact Ival.mulHi_hi_le_mul_hi (nonneg_of_toReal_nonneg (by linarith [I_THREE_QUARTERS_mem.2]))
            (nonneg_of_toReal_nonneg hMlb_nn)
  have h4 : toReal Mub.hi + (3 / 4 : ℝ) * toReal Mlb.hi ≤
      toReal (Mub.add (I_THREE_QUARTERS.mul Mlb)).hi := by
    simp only [Ival.add, fastAdd_eq, toReal_add]; linarith only [h3]
  calc _ ≤ toReal ((Ival.mk (a1 - a0) (a1 - a0)).sq.divInt 8).hi *
             toReal (Mub.add (I_THREE_QUARTERS.mul Mlb)).hi :=
           mul_le_mul hd2_m.2 h4
             (add_nonneg hMub_nn (mul_nonneg (by norm_num) hMlb_nn))
             ((div_nonneg (sq_nonneg _) (by norm_num)).trans hd2_m.2)
    _ ≤ toReal (mulHi _ _) := toReal_mulHi _ _
    _ ≤ _ := by
        apply toReal_mono
        exact Ival.mulHi_hi_le_mul_hi
          (nonneg_of_toReal_nonneg ((div_nonneg (sq_nonneg _) (by norm_num)).trans hd2_m.2))
          (nonneg_of_toReal_nonneg ((add_nonneg hMub_nn (mul_nonneg (by norm_num) hMlb_nn)).trans h4))

/-- Helper: `t`-direction 2nd-derivative bounds along ANY fixed `x ∈ [x0, x1]` from ONE `checkJumpTBox` call! -/
lemma checkJumpTBox_sound {tv1 tv2 MubT MlbT : Ival}
    {t0 t1 x0 x1 v0 v1 z1 t1w sgn1 z2 t2w sgn2 : Int} {x : ℝ}
    (hx_m : x ∈ Icc (toReal x0) (toReal x1))
    (htv1 : tv1.mem (bumpTV (toReal z1) (toReal t1w)))
    (htv2 : tv2.mem (bumpTV (toReal z2) (toReal t2w)))
    (hv0_pos : 0 < toReal v0) (hv1_pos : 0 < toReal v1)
    (hchk : checkJumpTBox ⟨t0, t1⟩ ⟨x0, x1⟩ v0 v1 z1 t1w sgn1 tv1 z2 t2w sgn2 tv2 = some (MubT, MlbT)) :
    (∃ gt gt' : ℝ → ℝ, ∀ tt ∈ Icc (toReal t0) (toReal t1),
      HasDerivAt (fun tt => jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 tt x) (gt tt) tt ∧
      HasDerivAt gt (gt' tt) tt ∧ |gt' tt| ≤ toReal MlbT.hi) ∧
    (∀ K' : ℝ, 0 < K' →
      ∃ ft ft' : ℝ → ℝ, ∀ tt ∈ Icc (toReal t0) (toReal t1),
        HasDerivAt (fun tt => jumpCallDiff v0 K' tt x) (ft tt) tt ∧
        HasDerivAt ft (ft' tt) tt ∧ |ft' tt| ≤ toReal MubT.hi) := by
  simp only [checkJumpTBox, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hchk
  rcases hchk with ⟨⟨rJt, dJt, yJt, pJt⟩, hpJt, ⟨jm0WfsT, jm1Jt⟩, hjmT, ⟨ms0WfsT, ms1Jt⟩, hmsT,
    Mub', hMubT, jb1T, hjb1T, jb2T, hjb2T, rfl, rfl⟩
  set tI : Ival := ⟨t0, t1⟩; set xI : Ival := ⟨x0, x1⟩
  set v0I : Ival := ⟨v0, v0⟩; set v1I : Ival := ⟨v1, v1⟩
  set tJ := Jet2.var tI; set xC := Jet2.const xI; set x2C := xC.sq
  set uJt := rJt.mul x2C
  set baseJt := (jdivInt uJt 8).add (jdivInt (jsmul 19 x2C) 64)
  set V0Jt := (Jet2.const v0I).add baseJt
  set V1Jt := (Jet2.const v1I).add baseJt
  set tx2Jt := tJ.mul x2C
  set vj0Jt := V0Jt.sub tx2Jt
  set vj1Jt := V1Jt.sub tx2Jt
  set JjJt := yJt.mul xC
  set DomT : Set ℝ := Icc (toReal t0) (toReal t1)
  obtain ⟨hrJtS, _, hyJtS, hpJtS⟩ := jumpParamsJet_sound hpJt (SoundEx.var (X := tI))
  have hxCS : SoundEx xC (fun _ => x) DomT := SoundEx.const (show xI.mem x from hx_m)
  have huJtS : SoundEx uJt (fun tt => jU tt x) DomT := hrJtS.mul hxCS.sq
  have hbaseJtS : SoundEx baseJt (fun tt => jU tt x / 8 + 19 * x ^ 2 / 64) DomT :=
    SoundEx.add (by simpa using huJtS.divInt (d := 8) (by decide))
      (by simpa using (hxCS.sq.smul 19).divInt (d := 64) (by decide))
  have hV0JtS : SoundEx V0Jt (fun tt => jTotVar tt x (toReal v0)) DomT := by
    have := (SoundEx.const (mem_pt v0)).add hbaseJtS
    convert this using 1; ext tt; unfold jTotVar; ring
  have hV1JtS : SoundEx V1Jt (fun tt => jTotVar tt x (toReal v1)) DomT := by
    have := (SoundEx.const (mem_pt v1)).add hbaseJtS
    convert this using 1; ext tt; unfold jTotVar; ring
  have htx2JtS : SoundEx tx2Jt (fun tt => tt * x ^ 2) DomT := (SoundEx.var (X := tI)).mul hxCS.sq
  have hvj0JtS : SoundEx vj0Jt (fun tt => jBaseVar tt x (toReal v0)) DomT := hV0JtS.sub htx2JtS
  have hvj1JtS : SoundEx vj1Jt (fun tt => jBaseVar tt x (toReal v1)) DomT := hV1JtS.sub htx2JtS
  have hJjJtS : SoundEx JjJt (fun tt => jMag tt x) DomT := hyJtS.mul hxCS
  obtain ⟨hjm0WfsTS, hjm1JtS⟩ := jumpLawJetPair_sound hjmT hvj0JtS hvj1JtS hpJtS hJjJtS
  obtain ⟨hms0WfsTS, hms1JtS⟩ := msLawJetPair_sound (fun _ _ => hv0_pos) (fun _ _ => hv1_pos)
    hmsT hxCS (SoundEx.const (mem_pt v0)) (SoundEx.const (mem_pt v1)) huJtS
  obtain ⟨gt1', gt1'', hgt1d⟩ := (jetBumpSignedTV_sound htv1 hjb1T hjm1JtS hV1JtS).deriv2_bound
  obtain ⟨gt2', gt2'', hgt2d⟩ := (jetBumpSignedTV_sound htv2 hjb2T hms1JtS hV1JtS).deriv2_bound
  refine ⟨⟨fun tt => gt1' tt + gt2' tt, fun tt => gt1'' tt + gt2'' tt, fun z hz => ?_⟩, ?_⟩
  · have h1 := hgt1d z hz; have h2 := hgt2d z hz
    have hgt_eq : (fun tt => jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 tt x) = fun s =>
        (if sgn1 < 0 then (-1 : ℝ) else 1) *
          ((List.map (fun g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) => g.1 s * gaussBump (toReal z1) (toReal t1w) (g.2.1 s) (g.2.2 s))
              [(fun w => 1 - RadicalJump.weight w, fun w => jumpDrift (jBaseVar w x (toReal v1)) (RadicalJump.weight w) (-jMag w x), fun w => jBaseVar w x (toReal v1)),
               (RadicalJump.weight, fun w => jumpDrift (jBaseVar w x (toReal v1)) (RadicalJump.weight w) (-jMag w x) + (-jMag w x), fun w => jBaseVar w x (toReal v1))]).sum -
           gaussBump (toReal z1) (toReal t1w) (-jTotVar s x (toReal v1) / 2) (jTotVar s x (toReal v1))) / bumpTV (toReal z1) (toReal t1w) +
        (if sgn2 < 0 then (-1 : ℝ) else 1) *
          ((List.map (fun g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) => g.1 s * gaussBump (toReal z2) (toReal t2w) (g.2.1 s) (g.2.2 s))
              [(fun _ => 1 / 2, fun w => multiScaleDrift (toReal v1) (jU w x / toReal v1) (-x), fun _ => toReal v1),
               (fun _ => 1 / 4, fun w => multiScaleDrift (toReal v1) (jU w x / toReal v1) (-x) + (-x), fun w => toReal v1 + jU w x),
               (fun _ => 1 / 4, fun w => multiScaleDrift (toReal v1) (jU w x / toReal v1) (-x) - (-x) / 2, fun w => toReal v1 - jU w x / 2)]).sum -
           gaussBump (toReal z2) (toReal t2w) (-jTotVar s x (toReal v1) / 2) (jTotVar s x (toReal v1))) / bumpTV (toReal z2) (toReal t2w) := by
      ext s; dsimp only [jumpBumpSum, jumpBump1, jumpBump2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
    refine ⟨?_, h1.2.1.add h2.2.1, ?_⟩
    · rw [hgt_eq]; exact h1.1.add h2.1
    · calc |gt1'' z + gt2'' z| ≤ |gt1'' z| + |gt2'' z| := abs_add_le _ _
        _ ≤ toReal jb1T.d2.iabs.hi + toReal jb2T.d2.iabs.hi := add_le_add h1.2.2 h2.2.2
        _ = toReal (jb1T.d2.iabs.add jb2T.d2.iabs).hi := by simp [Ival.add, fastAdd_eq, toReal_add]
  · intro K' hK'
    obtain ⟨d1, d2, hd⟩ := jetCallCurv_sound hK' hMubT (forall₂_append hjm0WfsTS hms0WfsTS)
    refine ⟨d1, d2, fun z hz => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hd z hz
    refine ⟨?_, h2, h3⟩
    convert h1 using 1
    ext w; dsimp only [jumpCallDiff]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    ring

private lemma pos_of_one_le {z : Int} (h : 1 ≤ z) : 0 < z := by omega

private lemma toReal_add_hi (A B : Ival) :
    toReal (A.add B).hi = toReal A.hi + toReal B.hi := by
  simp [Ival.add, fastAdd_eq, toReal_add]

private lemma bilinear_margin_combine
    {t0 t1 x0 x1 t x : ℝ} (ht01 : t0 ≤ t1) (hx01 : x0 ≤ x1)
    (ht : t ∈ Icc t0 t1) (hx : x ∈ Icc x0 x1)
    {f g : ℝ → ℝ → ℝ} {MubT MubX MlbT MlbX minM : ℝ}
    (hf_lerp : |f t x - ((1 - (if t0 = t1 then 0 else (t - t0) / (t1 - t0))) *
      ((1 - (if x0 = x1 then 0 else (x - x0) / (x1 - x0))) * f t0 x0 +
       (if x0 = x1 then 0 else (x - x0) / (x1 - x0)) * f t0 x1) +
      (if t0 = t1 then 0 else (t - t0) / (t1 - t0)) *
      ((1 - (if x0 = x1 then 0 else (x - x0) / (x1 - x0))) * f t1 x0 +
       (if x0 = x1 then 0 else (x - x0) / (x1 - x0)) * f t1 x1))| ≤
      (t1 - t0) ^ 2 / 8 * MubT + (x1 - x0) ^ 2 / 8 * MubX)
    (hg_lerp : |g t x - ((1 - (if t0 = t1 then 0 else (t - t0) / (t1 - t0))) *
      ((1 - (if x0 = x1 then 0 else (x - x0) / (x1 - x0))) * g t0 x0 +
       (if x0 = x1 then 0 else (x - x0) / (x1 - x0)) * g t0 x1) +
      (if t0 = t1 then 0 else (t - t0) / (t1 - t0)) *
      ((1 - (if x0 = x1 then 0 else (x - x0) / (x1 - x0))) * g t1 x0 +
       (if x0 = x1 then 0 else (x - x0) / (x1 - x0)) * g t1 x1))| ≤
      (t1 - t0) ^ 2 / 8 * MlbT + (x1 - x0) ^ 2 / 8 * MlbX)
    (h00 : minM ≤ (3 / 4 : ℝ) * g t0 x0 - |f t0 x0|)
    (h01 : minM ≤ (3 / 4 : ℝ) * g t0 x1 - |f t0 x1|)
    (h10 : minM ≤ (3 / 4 : ℝ) * g t1 x0 - |f t1 x0|)
    (h11 : minM ≤ (3 / 4 : ℝ) * g t1 x1 - |f t1 x1|)
    (hrem : (t1 - t0) ^ 2 / 8 * (MubT + (3 / 4 : ℝ) * MlbT) +
            (x1 - x0) ^ 2 / 8 * (MubX + (3 / 4 : ℝ) * MlbX) ≤ minM) :
    |f t x| ≤ (3 / 4 : ℝ) * g t x := by
  set lt := if t0 = t1 then (0 : ℝ) else (t - t0) / (t1 - t0)
  set lx := if x0 = x1 then (0 : ℝ) else (x - x0) / (x1 - x0)
  have hlt0 : 0 ≤ lt := by
    dsimp [lt]; split_ifs with h; · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht01)
  have hlt1 : lt ≤ 1 := by
    dsimp [lt]; split_ifs with h; · exact zero_le_one
    · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne ht01 h))]; linarith only [ht.2]
  have hlx0 : 0 ≤ lx := by
    dsimp [lx]; split_ifs with h; · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx01)
  have hlx1 : lx ≤ 1 := by
    dsimp [lx]; split_ifs with h; · exact zero_le_one
    · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne hx01 h))]; linarith only [hx.2]
  have w00_nn : 0 ≤ (1 - lt) * (1 - lx) := mul_nonneg (by linarith only [hlt1]) (by linarith only [hlx1])
  have w01_nn : 0 ≤ (1 - lt) * lx := mul_nonneg (by linarith only [hlt1]) hlx0
  have w10_nn : 0 ≤ lt * (1 - lx) := mul_nonneg hlt0 (by linarith only [hlx1])
  have w11_nn : 0 ≤ lt * lx := mul_nonneg hlt0 hlx0
  set linF := (1 - lt) * ((1 - lx) * f t0 x0 + lx * f t0 x1) +
    lt * ((1 - lx) * f t1 x0 + lx * f t1 x1)
  have h1 : |f t x| - |linF| ≤ |f t x - linF| := abs_sub_abs_le_abs_sub _ _
  have hlinF_eq : linF =
      ((1 - lt) * (1 - lx)) * f t0 x0 + ((1 - lt) * lx) * f t0 x1 +
      (lt * (1 - lx)) * f t1 x0 + (lt * lx) * f t1 x1 := by dsimp [linF]; ring
  have h2 : |linF| ≤
      (1 - lt) * (1 - lx) * |f t0 x0| + (1 - lt) * lx * |f t0 x1| +
      lt * (1 - lx) * |f t1 x0| + lt * lx * |f t1 x1| := by
    rw [hlinF_eq]
    calc _ ≤ |((1 - lt) * (1 - lx)) * f t0 x0 + ((1 - lt) * lx) * f t0 x1 +
              (lt * (1 - lx)) * f t1 x0| + |(lt * lx) * f t1 x1| := abs_add_le _ _
      _ ≤ |((1 - lt) * (1 - lx)) * f t0 x0 + ((1 - lt) * lx) * f t0 x1| +
          |(lt * (1 - lx)) * f t1 x0| + |(lt * lx) * f t1 x1| := by gcongr; exact abs_add_le _ _
      _ ≤ |((1 - lt) * (1 - lx)) * f t0 x0| + |((1 - lt) * lx) * f t0 x1| +
          |(lt * (1 - lx)) * f t1 x0| + |(lt * lx) * f t1 x1| := by gcongr; exact abs_add_le _ _
      _ = _ := by
          simp only [abs_mul, abs_of_nonneg hlt0, abs_of_nonneg hlx0,
            abs_of_nonneg (sub_nonneg.mpr hlt1), abs_of_nonneg (sub_nonneg.mpr hlx1)]
  have hf_abs : |f t x| ≤
      (1 - lt) * (1 - lx) * |f t0 x0| + (1 - lt) * lx * |f t0 x1| +
      lt * (1 - lx) * |f t1 x0| + lt * lx * |f t1 x1| +
      ((t1 - t0) ^ 2 / 8 * MubT + (x1 - x0) ^ 2 / 8 * MubX) := by
    linarith only [hf_lerp, h1, h2]
  have hg_low := (abs_le.mp hg_lerp).1
  have hlinG :
      (1 - lt) * ((1 - lx) * g t0 x0 + lx * g t0 x1) +
        lt * ((1 - lx) * g t1 x0 + lx * g t1 x1) =
      (1 - lt) * (1 - lx) * g t0 x0 + (1 - lt) * lx * g t0 x1 +
        lt * (1 - lx) * g t1 x0 + lt * lx * g t1 x1 := by ring
  have hg_low' :
      -((t1 - t0) ^ 2 / 8 * MlbT + (x1 - x0) ^ 2 / 8 * MlbX) ≤
      g t x - ((1 - lt) * (1 - lx) * g t0 x0 + (1 - lt) * lx * g t0 x1 +
        lt * (1 - lx) * g t1 x0 + lt * lx * g t1 x1) := by rwa [← hlinG]
  have hrem' :
      (t1 - t0) ^ 2 / 8 * MubT + (x1 - x0) ^ 2 / 8 * MubX +
      (3 / 4 : ℝ) * ((t1 - t0) ^ 2 / 8 * MlbT + (x1 - x0) ^ 2 / 8 * MlbX) ≤ minM := by
    have hrew :
        (t1 - t0) ^ 2 / 8 * (MubT + (3 / 4 : ℝ) * MlbT) +
        (x1 - x0) ^ 2 / 8 * (MubX + (3 / 4 : ℝ) * MlbX) =
        (t1 - t0) ^ 2 / 8 * MubT + (x1 - x0) ^ 2 / 8 * MubX +
        (3 / 4 : ℝ) * ((t1 - t0) ^ 2 / 8 * MlbT + (x1 - x0) ^ 2 / 8 * MlbX) := by ring
    rwa [← hrew]
  have hcomb : minM ≤
      (1 - lt) * (1 - lx) * ((3 / 4 : ℝ) * g t0 x0 - |f t0 x0|) +
      (1 - lt) * lx * ((3 / 4 : ℝ) * g t0 x1 - |f t0 x1|) +
      lt * (1 - lx) * ((3 / 4 : ℝ) * g t1 x0 - |f t1 x0|) +
      lt * lx * ((3 / 4 : ℝ) * g t1 x1 - |f t1 x1|) := by
    have hsum1 : minM = (1 - lt) * (1 - lx) * minM + (1 - lt) * lx * minM +
        lt * (1 - lx) * minM + lt * lx * minM := by ring
    rw [hsum1]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h00 w00_nn)
      (mul_le_mul_of_nonneg_left h01 w01_nn))
      (mul_le_mul_of_nonneg_left h10 w10_nn))
      (mul_le_mul_of_nonneg_left h11 w11_nn)
  have hcomb' : minM ≤
      (3 / 4 : ℝ) * ((1 - lt) * (1 - lx) * g t0 x0 + (1 - lt) * lx * g t0 x1 +
        lt * (1 - lx) * g t1 x0 + lt * lx * g t1 x1) -
      ((1 - lt) * (1 - lx) * |f t0 x0| + (1 - lt) * lx * |f t0 x1| +
        lt * (1 - lx) * |f t1 x0| + lt * lx * |f t1 x1|) := by
    have hrew :
        (1 - lt) * (1 - lx) * ((3 / 4 : ℝ) * g t0 x0 - |f t0 x0|) +
        (1 - lt) * lx * ((3 / 4 : ℝ) * g t0 x1 - |f t0 x1|) +
        lt * (1 - lx) * ((3 / 4 : ℝ) * g t1 x0 - |f t1 x0|) +
        lt * lx * ((3 / 4 : ℝ) * g t1 x1 - |f t1 x1|) =
        (3 / 4 : ℝ) * ((1 - lt) * (1 - lx) * g t0 x0 + (1 - lt) * lx * g t0 x1 +
          lt * (1 - lx) * g t1 x0 + lt * lx * g t1 x1) -
        ((1 - lt) * (1 - lx) * |f t0 x0| + (1 - lt) * lx * |f t0 x1| +
          lt * (1 - lx) * |f t1 x0| + lt * lx * |f t1 x1|) := by ring
    rwa [← hrew]
  linarith only [hf_abs, hg_low', hrem', hcomb']

set_option maxHeartbeats 800000 in
lemma checkJumpAccept_sound {t0 t1 x0 x1 v0 v1 c s z1 t1w sgn1 z2 t2w sgn2 : Int} {n : Nat}
    {a : JumpParams} {b : MultiParams}
    (hsig : signature a.law = signature b.law)
    (ht : (Ival.mk t0 t1).mem (a.p.val * (1 - a.p.val) * (-a.J.val / (-b.J.val)) ^ 2))
    (hx : (Ival.mk x0 x1).mem (-b.J.val)) (hv : (Ival.mk v0 v1).mem b.v.val)
    (hchk : checkJumpAccept t0 t1 x0 x1 v0 v1 c s z1 t1w sgn1 z2 t2w sgn2 n = true) :
    compatible a.law b.law := by
  obtain ⟨_, _, hx0b, _, hv0b, _, hr_eq, hy_eq, hp_eq, hVa, hVb, hav_eq⟩ := jump_overlap_t_bounds hsig
  set x := -b.J.val
  set y := -a.J.val / x
  set r := b.v.val * b.η.val / x ^ 2
  set t := a.p.val * (1 - a.p.val) * y ^ 2
  set v := b.v.val
  have ht_mem : t ∈ Icc (toReal t0) (toReal t1) := ht
  have hx_mem : x ∈ Icc (toReal x0) (toReal x1) := hx
  have hx_pos : 0 < x := by linarith only [hx0b]
  have hvb_pos : 0 < v := by linarith only [hv0b]
  have hrx2 : r * x ^ 2 = v * b.η.val := div_mul_cancel₀ _ (pow_ne_zero 2 hx_pos.ne')
  have hJj_eq : -a.J.val = jMag t x := by unfold jMag; rw [← hy_eq]; exact (div_mul_cancel₀ _ hx_pos.ne').symm
  have hu_eq : v * b.η.val = jU t x := by unfold jU; rw [← hr_eq, hrx2]
  have hVa_eq : logVar a.law = jTotVar t x v := by unfold jTotVar jU; rw [← hr_eq]; exact hVa
  have hVb_eq : logVar b.law = jTotVar t x v := by unfold jTotVar jU; rw [← hr_eq]; exact hVb
  have hav_eq' : a.v.val = jBaseVar t x v := by unfold jBaseVar jTotVar jU; rw [← hr_eq]; exact hav_eq
  simp only [checkJumpAccept] at hchk
  split_ifs at hchk with hok
  simp only [Bool.and_eq_true, and_assoc, fastBle_eq, decide_eq_true_eq] at hok
  obtain ⟨ht01, hx01, hv01, hv0p, hsp, ht1p, ht2p⟩ := hok
  have hv0_pos : 0 < toReal v0 := by rw [← toReal_zero]; exact toReal_lt (pos_of_one_le hv0p)
  have hv01_R : toReal v0 ≤ toReal v1 := toReal_mono hv01
  have hv1_pos : 0 < toReal v1 := lt_of_lt_of_le hv0_pos hv01_R
  have ht01_R : toReal t0 ≤ toReal t1 := toReal_mono ht01
  have hx01_R : toReal x0 ≤ toReal x1 := toReal_mono hx01
  have hlo_nn : 0 ≤ v - toReal v0 := sub_nonneg.mpr hv.1
  have hhi_nn : 0 ≤ toReal v1 - v := sub_nonneg.mpr hv.2
  have hchk := match_some_true hchk
  obtain ⟨⟨rBox, dBox, yBox, pBox⟩, hpBox, hchk⟩ := bind_some hchk
  obtain ⟨hposOk, hchk⟩ := ite_none_some hchk
  simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true', fastBle_eq, decide_eq_true_eq,
    decide_eq_false_iff_not, not_le] at hposOk
  obtain ⟨tv1, htv1, hchk⟩ := bind_some hchk
  obtain ⟨tv2, htv2, hchk⟩ := bind_some hchk
  obtain ⟨⟨rc0, dc0, yc0, pc0⟩, htp0, hchk⟩ := bind_some hchk
  obtain ⟨⟨rc1, dc1, yc1, pc1⟩, htp1, hchk⟩ := bind_some hchk
  obtain ⟨m00, hm00, hchk⟩ := bind_some hchk
  obtain ⟨m01, hm01, hchk⟩ := bind_some hchk
  obtain ⟨m10, hm10, hchk⟩ := bind_some hchk
  obtain ⟨m11, hm11, hchk⟩ := bind_some hchk
  obtain ⟨hminOk, hchk⟩ := ite_none_some hchk
  obtain ⟨⟨MubT, MlbT⟩, hTB, hchk⟩ := bind_some hchk
  obtain ⟨⟨MubX, MlbX⟩, hXB, hchk⟩ := bind_some hchk
  have hchk : ((((Ival.mk (t1 - t0) (t1 - t0)).sq.divInt 8).mul
        (MubT.add (I_THREE_QUARTERS.mul MlbT))).add
      (((Ival.mk (x1 - x0) (x1 - x0)).sq.divInt 8).mul
        (MubX.add (I_THREE_QUARTERS.mul MlbX)))).hi ≤
      min (min m00 m01) (min m10 m11) := by
    have h1 := Option.some.inj hchk
    simpa [fastBle_eq, fastSub_eq, fastMin_eq, decide_eq_true_eq] using h1
  set tI : Ival := ⟨t0, t1⟩; set xI : Ival := ⟨x0, x1⟩
  set v0I : Ival := ⟨v0, v0⟩
  have htv1_m := (ivalBumpTV_sound htv1).1
  have htv2_m := (ivalBumpTV_sound htv2).1
  obtain ⟨hr0_m, _, hy0_m, hp0_m⟩ := jumpParamsIval_sound htp0 (mem_pt t0)
  obtain ⟨hr1_m, _, hy1_m, hp1_m⟩ := jumpParamsIval_sound htp1 (mem_pt t1)
  obtain ⟨hrBox0, _, hyBox0, hpBox0⟩ := jumpParamsIval_sound hpBox ⟨le_rfl, ht01_R⟩
  obtain ⟨hrBox1, _, hyBox1, hpBox1⟩ := jumpParamsIval_sound hpBox ⟨ht01_R, le_rfl⟩
  -- Domain positivity for every `(tt, xx) ∈ [t0,t1] × [x0,x1]`
  have hdom : ∀ tt ∈ Icc (toReal t0) (toReal t1),
      ∀ xx ∈ Icc (toReal x0) (toReal x1),
      0 < RadicalJump.weight tt ∧ RadicalJump.weight tt < 1 ∧
      0 < jBaseVar tt xx (toReal v0) ∧ 0 < jU tt xx ∧
      0 < toReal v0 - jU tt xx / 2 := by
    intro tt htt xx hxx
    obtain ⟨hr_m, _, _, hp_m⟩ := jumpParamsIval_sound hpBox htt
    have hx2_m := Ival.sq_mem (show xI.mem xx from hxx)
    have hu_m : (rBox.mul xI.sq).mem (jU tt xx) := Ival.mul_mem hr_m hx2_m
    have h19_m : (Ival.smulInt 19 xI.sq).mem (19 * xx ^ 2) := by
      simpa using Ival.smulInt_mem 19 hx2_m
    have h19_64 : ((Ival.smulInt 19 xI.sq).divInt 64).mem (19 * xx ^ 2 / 64) := by
      simpa using Ival.divInt_mem (d := 64) (by decide) h19_m
    have hpt_v0 : v0I.mem (toReal v0) := mem_pt v0
    have hV0_m : ((v0I.add ((rBox.mul xI.sq).divInt 8)).add
        ((Ival.smulInt 19 xI.sq).divInt 64)).mem (jTotVar tt xx (toReal v0)) :=
      Ival.add_mem (Ival.add_mem hpt_v0
        (by simpa using Ival.divInt_mem (d := 8) (by decide) hu_m)) h19_64
    have hvj0_m := Ival.sub_mem hV0_m (Ival.mul_mem (show tI.mem tt from htt) hx2_m)
    have hv3_m := Ival.sub_mem hpt_v0
      (by simpa using Ival.divInt_mem (d := 2) (by decide) hu_m)
    refine ⟨mem_pos_of_lo_pos hp_m (pos_of_one_le hposOk.1),
            lt_of_le_of_lt hp_m.2 (toReal_scale ▸ toReal_lt hposOk.2.1),
            mem_pos_of_lo_pos hvj0_m (pos_of_one_le hposOk.2.2.1),
            mem_pos_of_lo_pos hu_m (pos_of_one_le hposOk.2.2.2.1),
            mem_pos_of_lo_pos hv3_m (pos_of_one_le hposOk.2.2.2.2)⟩
  obtain ⟨hpt_p, hpt_1, hvj0_p, hut_p, hv3_p⟩ := hdom t ht_mem x hx_mem
  -- Step A: Lower bounds on `supPricingError` at `(t, x, v)` via `v1` convolution!
  have hlb_a : jumpBump1 z1 t1w sgn1 v1 t x ≤ supPricingError (fun S K => bsCall S K (logVar a.law).toNNReal) a.law := by
    let s1 : ℝ := if sgn1 < 0 then -1 else 1
    have hV1_eq : (logVar a.law).toNNReal + (toReal v1 - v).toNNReal =
        (jTotVar t x (toReal v1)).toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add]
      have h1 : 0 ≤ jTotVar t x v := by unfold jTotVar; linarith only [hvb_pos, hut_p, sq_nonneg x]
      have h2 : 0 ≤ jTotVar t x (toReal v1) := by unfold jTotVar; linarith only [hv1_pos, hut_p, sq_nonneg x]
      rw [hVa_eq, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ hhi_nn,
        Real.coe_toNNReal _ h2]; unfold jTotVar; ring
    have ha_conv : a.law ∗ bsMeasure (toReal v1 - v).toNNReal =
        jumpMeasure (jBaseVar t x (toReal v1)) (RadicalJump.weight t) (-jMag t x) := by
      unfold JumpParams.law
      have hc := jumpMeasure_add_var (v0 := a.v.val) (p := a.p.val) (J := a.J.val)
        (h := toReal v1 - v) (by linarith only [a.v.2.1]) hhi_nn
      rw [hc, hp_eq, show a.J.val = -jMag t x by linarith only [hJj_eq]]
      congr 1; rw [hav_eq']; unfold jBaseVar jTotVar; ring
    have hconv_le := supPricingError_conv_le
      (market_martingale (Or.inr (Or.inl ⟨a.v, a.p, a.J,
        a.v.2.1, a.v.2.2, a.p.2.1, a.p.2.2, a.J.2.1, a.J.2.2, rfl⟩)))
      (logVar a.law).toNNReal (toReal v1 - v).toNNReal
    change supPricingError (fun S K => bsCall S K ((logVar a.law).toNNReal + (toReal v1 - v).toNNReal))
      (a.law ∗ bsMeasure (toReal v1 - v).toNNReal) ≤ _ at hconv_le
    rw [hV1_eq, ha_conv] at hconv_le
    have ht1_pos : 0 < toReal t1w := by rw [← toReal_zero]; exact toReal_lt (pos_of_one_le ht1p)
    have hs1_bd : |s1| ≤ 1 := by dsimp [s1]; split_ifs <;> norm_num
    have hvj1_p : 0 < jBaseVar t x (toReal v1) := by
      unfold jBaseVar jTotVar at hvj0_p ⊢; linarith only [hvj0_p, hv01_R]
    have hbmp := bump_lower_bound_martingale
      (jumpMeasure_isMartingaleLaw (J := -jMag t x) hvj1_p.le hpt_p.le hpt_1)
      (jTotVar t x (toReal v1)).toNNReal (z := toReal z1) ht1_pos s1 hs1_bd
    rw [integral_bump_jumpMeasure ht1_pos hvj1_p.le hpt_p.le hpt_1.le,
        integral_bump_bsMeasure ht1_pos (by unfold jTotVar; linarith only [hv1_pos, hut_p, sq_nonneg x])] at hbmp
    dsimp only [jumpBump1]
    exact hbmp.trans hconv_le
  have hlb_b : jumpBump2 z2 t2w sgn2 v1 t x ≤ supPricingError (fun S K => bsCall S K (logVar b.law).toNNReal) b.law := by
    let s2 : ℝ := if sgn2 < 0 then -1 else 1
    have hV1_eq : (logVar b.law).toNNReal + (toReal v1 - v).toNNReal =
        (jTotVar t x (toReal v1)).toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add]
      have h1 : 0 ≤ jTotVar t x v := by unfold jTotVar; linarith only [hvb_pos, hut_p, sq_nonneg x]
      have h2 : 0 ≤ jTotVar t x (toReal v1) := by unfold jTotVar; linarith only [hv1_pos, hut_p, sq_nonneg x]
      rw [hVb_eq, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ hhi_nn,
        Real.coe_toNNReal _ h2]; unfold jTotVar; ring
    have hb_conv : b.law ∗ bsMeasure (toReal v1 - v).toNNReal =
        multiScaleMeasure (toReal v1) (jU t x / toReal v1) (-x) := by
      have hη_eq : b.η.val = jU t x / v := by rw [← hu_eq]; field_simp [hvb_pos.ne']
      have hJ_eq : b.J.val = -x := by dsimp [x]; ring
      unfold MultiParams.law; rw [hη_eq, hJ_eq]
      have hc := multiScaleMeasure_add_var (v := v) (u := jU t x) (J := -x) (h := toReal v1 - v)
        hvb_pos (by linarith only [hv3_p, hv.1]) (by linarith only [hvb_pos, hut_p]) hhi_nn
      simpa [add_sub_cancel] using hc
    have hconv_le := supPricingError_conv_le (market_martingale (Or.inr (Or.inr ⟨b.v, b.η, b.J,
      b.v.2.1, b.v.2.2, b.η.2.1, b.η.2.2, b.J.2.1, b.J.2.2, rfl⟩)))
      (logVar b.law).toNNReal (toReal v1 - v).toNNReal
    change supPricingError (fun S K => bsCall S K ((logVar b.law).toNNReal + (toReal v1 - v).toNNReal))
      (b.law ∗ bsMeasure (toReal v1 - v).toNNReal) ≤ _ at hconv_le
    rw [hV1_eq, hb_conv] at hconv_le
    have ht2_pos : 0 < toReal t2w := by rw [← toReal_zero]; exact toReal_lt (pos_of_one_le ht2p)
    have hs2_bd : |s2| ≤ 1 := by dsimp [s2]; split_ifs <;> norm_num
    have hbmp := bump_lower_bound_martingale
      (multiScaleMeasure_isMartingaleLaw' (u := jU t x) (J := -x) hv1_pos (by linarith only [hv1_pos, hut_p]) (by linarith only [hv3_p, hv01_R]))
      (jTotVar t x (toReal v1)).toNNReal (z := toReal z2) ht2_pos s2 hs2_bd
    have hint_ms :
        ∫ w, Real.exp (-(w - toReal z2) ^ 2 / (2 * (toReal t2w) ^ 2)) ∂
          multiScaleMeasure (toReal v1) (jU t x / toReal v1) (-x) =
        (1 / 2 : ℝ) * gaussBump (toReal z2) (toReal t2w)
          (multiScaleDrift (toReal v1) (jU t x / toReal v1) (-x)) (toReal v1) +
        (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2w)
          (multiScaleDrift (toReal v1) (jU t x / toReal v1) (-x) + (-x)) (toReal v1 + jU t x) +
        (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2w)
          (multiScaleDrift (toReal v1) (jU t x / toReal v1) (-x) - (-x) / 2) (toReal v1 - jU t x / 2) := by
      unfold multiScaleMeasure
      have e1 : toReal v1 * (1 + jU t x / toReal v1) = toReal v1 + jU t x := by field_simp [hv1_pos.ne']
      have e2 : toReal v1 * (1 - jU t x / toReal v1 / 2) = toReal v1 - jU t x / 2 := by field_simp [hv1_pos.ne']
      rw [e1, e2, integral_add3_smul (by norm_num) (by norm_num) (by norm_num)
        (integrable_bump_gaussianReal _ _ _ _) (integrable_bump_gaussianReal _ _ _ _)
        (integrable_bump_gaussianReal _ _ _ _),
        integral_bump_gaussianReal ht2_pos hv1_pos.le,
        integral_bump_gaussianReal ht2_pos (by linarith only [hv1_pos, hut_p]),
        integral_bump_gaussianReal ht2_pos (by linarith only [hv3_p, hv01_R])]
    rw [hint_ms, integral_bump_bsMeasure ht2_pos (by unfold jTotVar; linarith only [hv1_pos, hut_p, sq_nonneg x])] at hbmp
    dsimp only [jumpBump2]
    exact hbmp.trans hconv_le
  -- Step B: 2D `lerp_error_2d` on `jumpBumpSum`!
  obtain ⟨⟨gt', gt'', hgtd⟩, hftd_all⟩ :=
    checkJumpTBox_sound hx_mem htv1_m htv2_m hv0_pos hv1_pos hTB
  obtain ⟨⟨gx0', gx0'', hgx0d⟩, hfx0d⟩ :=
    checkJumpXBox_sound ⟨le_rfl, ht01_R⟩ hrBox0 hyBox0 hpBox0 htv1_m htv2_m hv0_pos hv1_pos hXB
  obtain ⟨⟨gx1', gx1'', hgx1d⟩, hfx1d⟩ :=
    checkJumpXBox_sound ⟨ht01_R, le_rfl⟩ hrBox1 hyBox1 hpBox1 htv1_m htv2_m hv0_pos hv1_pos hXB
  have hg_lerp := lerp_error_2d ht01_R hx01_R ht_mem hx_mem
    (f := jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1)
    (Mt := toReal MlbT.hi) (Mx := toReal MlbX.hi)
    ⟨gt', gt'', fun z hz => ⟨(hgtd z hz).1, (hgtd z hz).2.1, fun _ => (hgtd z hz).2.2⟩⟩
    ⟨gx0', gx0'', fun z hz => ⟨(hgx0d z hz).1, (hgx0d z hz).2.1, fun _ => (hgx0d z hz).2.2⟩⟩
    ⟨gx1', gx1'', fun z hz => ⟨(hgx1d z hz).1, (hgx1d z hz).2.1, fun _ => (hgx1d z hz).2.2⟩⟩
  -- Step C: Uniform-in-`K'` bound at `v0` using `lerp_error_2d`!
  have hB_unif : ∀ K' : ℝ, 0 < K' →
      |callPrice (jumpMeasure (jBaseVar t x (toReal v0)) (RadicalJump.weight t) (-jMag t x)) 1 K' -
       callPrice (multiScaleMeasure (toReal v0) (jU t x / toReal v0) (-x)) 1 K'| ≤
      (3 / 4 : ℝ) * jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 t x := by
    intro K' hK'
    have hf2D_eq : ∀ tt ∈ Icc (toReal t0) (toReal t1),
        ∀ xx ∈ Icc (toReal x0) (toReal x1),
        jumpCallDiff v0 K' tt xx =
        callPrice (jumpMeasure (jBaseVar tt xx (toReal v0)) (RadicalJump.weight tt) (-jMag tt xx)) 1 K' -
        callPrice (multiScaleMeasure (toReal v0) (jU tt xx / toReal v0) (-xx)) 1 K' := by
      intro tt htt xx hxx
      obtain ⟨hp0, hp1, hvj0, hu0, hv30⟩ := hdom tt htt xx hxx
      dsimp only [jumpCallDiff]
      rw [callPrice_jumpMeasure_eq_gCall hvj0 hp0.le hp1,
          callPrice_multiScaleMeasure_eq_gCall hv0_pos (by linarith only [hv0_pos, hu0]) hv30]
    obtain ⟨ft', ft'', hftd⟩ := hftd_all K' hK'
    obtain ⟨fx0', fx0'', hfx0⟩ := hfx0d K' hK'
    obtain ⟨fx1', fx1'', hfx1⟩ := hfx1d K' hK'
    have hf_lerp := lerp_error_2d ht01_R hx01_R ht_mem hx_mem
      (f := jumpCallDiff v0 K') (Mt := toReal MubT.hi) (Mx := toReal MubX.hi)
      ⟨ft', ft'', fun z hz => ⟨(hftd z hz).1, (hftd z hz).2.1, fun _ => (hftd z hz).2.2⟩⟩
      ⟨fx0', fx0'', fun z hz => ⟨(hfx0 z hz).1, (hfx0 z hz).2.1, fun _ => (hfx0 z hz).2.2⟩⟩
      ⟨fx1', fx1'', fun z hz => ⟨(hfx1 z hz).1, (hfx1 z hz).2.1, fun _ => (hfx1 z hz).2.2⟩⟩
    -- Combine 4 corners via `bilinear_margin_combine`!
    set minM := min (min m00 m01) (min m10 m11)
    obtain ⟨p00a, p00b, v00, u00, v300⟩ := hdom _ ⟨le_rfl, ht01_R⟩ _ ⟨le_rfl, hx01_R⟩
    obtain ⟨p01a, p01b, v01, u01, v301⟩ := hdom _ ⟨le_rfl, ht01_R⟩ _ ⟨hx01_R, le_rfl⟩
    obtain ⟨p10a, p10b, v10, u10, v310⟩ := hdom _ ⟨ht01_R, le_rfl⟩ _ ⟨le_rfl, hx01_R⟩
    obtain ⟨p11a, p11b, v11, u11, v311⟩ := hdom _ ⟨ht01_R, le_rfl⟩ _ ⟨hx01_R, le_rfl⟩
    have c00 := checkJumpCorner_sound hv0_pos hv01_R hr0_m hy0_m hp0_m htv1_m htv2_m p00a p00b v00 u00 v300 hm00 hK'
    have c01 := checkJumpCorner_sound hv0_pos hv01_R hr0_m hy0_m hp0_m htv1_m htv2_m p01a p01b v01 u01 v301 hm01 hK'
    have c10 := checkJumpCorner_sound hv0_pos hv01_R hr1_m hy1_m hp1_m htv1_m htv2_m p10a p10b v10 u10 v310 hm10 hK'
    have c11 := checkJumpCorner_sound hv0_pos hv01_R hr1_m hy1_m hp1_m htv1_m htv2_m p11a p11b v11 u11 v311 hm11 hK'
    rw [← hf2D_eq _ ⟨le_rfl, ht01_R⟩ _ ⟨le_rfl, hx01_R⟩] at c00
    rw [← hf2D_eq _ ⟨le_rfl, ht01_R⟩ _ ⟨hx01_R, le_rfl⟩] at c01
    rw [← hf2D_eq _ ⟨ht01_R, le_rfl⟩ _ ⟨le_rfl, hx01_R⟩] at c10
    rw [← hf2D_eq _ ⟨ht01_R, le_rfl⟩ _ ⟨hx01_R, le_rfl⟩] at c11
    have h00_le : toReal minM ≤ (3 / 4 : ℝ) * jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 (toReal t0) (toReal x0) - |jumpCallDiff v0 K' (toReal t0) (toReal x0)| :=
      (toReal_mono ((min_le_left _ _).trans (min_le_left _ _))).trans c00
    have h01_le : toReal minM ≤ (3 / 4 : ℝ) * jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 (toReal t0) (toReal x1) - |jumpCallDiff v0 K' (toReal t0) (toReal x1)| :=
      (toReal_mono ((min_le_left _ _).trans (min_le_right _ _))).trans c01
    have h10_le : toReal minM ≤ (3 / 4 : ℝ) * jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 (toReal t1) (toReal x0) - |jumpCallDiff v0 K' (toReal t1) (toReal x0)| :=
      (toReal_mono ((min_le_right _ _).trans (min_le_left _ _))).trans c10
    have h11_le : toReal minM ≤ (3 / 4 : ℝ) * jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 (toReal t1) (toReal x1) - |jumpCallDiff v0 K' (toReal t1) (toReal x1)| :=
      (toReal_mono ((min_le_right _ _).trans (min_le_right _ _))).trans c11
    -- Remainder bound matches `rem.hi ≤ minM`!
    have hMlbT_nn : 0 ≤ toReal MlbT.hi := (abs_nonneg _).trans (hgtd t ht_mem).2.2
    have hMlbX_nn : 0 ≤ toReal MlbX.hi := (abs_nonneg _).trans (hgx0d x hx_mem).2.2
    have hMubT_nn : 0 ≤ toReal MubT.hi := (abs_nonneg _).trans (hftd t ht_mem).2.2
    have hMubX_nn : 0 ≤ toReal MubX.hi := (abs_nonneg _).trans (hfx0 x hx_mem).2.2
    have hremT_le := rem_mul_le (a0 := t0) (a1 := t1) hMubT_nn hMlbT_nn
    have hremX_le := rem_mul_le (a0 := x0) (a1 := x1) hMubX_nn hMlbX_nn
    have hrem_tot :
        (toReal t1 - toReal t0) ^ 2 / 8 * (toReal MubT.hi + (3 / 4 : ℝ) * toReal MlbT.hi) +
        (toReal x1 - toReal x0) ^ 2 / 8 * (toReal MubX.hi + (3 / 4 : ℝ) * toReal MlbX.hi) ≤
        toReal minM := by
      have hsum := add_le_add hremT_le hremX_le
      have hchk_r := toReal_mono hchk
      rw [toReal_add_hi] at hchk_r
      exact hsum.trans hchk_r
    rw [← hf2D_eq t ht_mem x hx_mem]
    exact bilinear_margin_combine ht01_R hx01_R ht_mem hx_mem hf_lerp hg_lerp
      h00_le h01_le h10_le h11_le hrem_tot
  -- Step D: Convolve `v0` -> `v` and conclude `compatible a.law b.law`!
  intro K hK
  have ha_eq : a.law =
      jumpMeasure (jBaseVar t x (toReal v0)) (RadicalJump.weight t) (-jMag t x) ∗
        bsMeasure (v - toReal v0).toNNReal := by
    have hc := jumpMeasure_add_var (v0 := jBaseVar t x (toReal v0))
      (p := RadicalJump.weight t) (J := -jMag t x) (h := v - toReal v0) hvj0_p.le hlo_nn
    rw [hc]; unfold JumpParams.law
    rw [hp_eq, show a.J.val = -jMag t x by linarith only [hJj_eq]]
    congr 1; rw [hav_eq']; unfold jBaseVar jTotVar; ring
  have hb_eq : b.law =
      multiScaleMeasure (toReal v0) (jU t x / toReal v0) (-x) ∗
        bsMeasure (v - toReal v0).toNNReal := by
    have hc := multiScaleMeasure_add_var (v := toReal v0) (u := jU t x) (J := -x)
      (h := v - toReal v0) hv0_pos hv3_p.le (by linarith only [hv0_pos, hut_p]) hlo_nn
    have hη_eq : b.η.val = jU t x / v := by rw [← hu_eq]; field_simp [hvb_pos.ne']
    have hJ_eq : b.J.val = -x := by dsimp [x]; ring
    have hvv : toReal v0 + (v - toReal v0) = v := by ring
    unfold MultiParams.law; rw [hη_eq, hJ_eq, hc, hvv]
  have hdiff_le : |callPrice a.law 1 K - callPrice b.law 1 K| ≤ (3 / 4 : ℝ) * jumpBumpSum z1 t1w sgn1 z2 t2w sgn2 v1 t x := by
    rw [ha_eq, hb_eq]
    exact sup_diff_conv_bsMeasure_le
      (jumpMeasure_isMartingaleLaw hvj0_p.le hpt_p.le hpt_1)
      (multiScaleMeasure_isMartingaleLaw' (u := jU t x) (J := -x) hv0_pos (by linarith only [hv0_pos, hut_p]) hv3_p.le)
      (v - toReal v0).toNNReal hB_unif hK
  unfold radius
  unfold jumpBumpSum at hdiff_le
  linarith only [hdiff_le, hlb_a, hlb_b]

/-- Structural induction proving soundness of any `JumpTree` on its box! -/
theorem checkJumpTree_sound :
    ∀ (tr : JumpTree) {t0 t1 x0 x1 v0 v1 : Int} {a : JumpParams} {b : MultiParams},
      signature a.law = signature b.law →
      (Ival.mk t0 t1).mem (a.p.val * (1 - a.p.val) * (-a.J.val / (-b.J.val)) ^ 2) →
      (Ival.mk x0 x1).mem (-b.J.val) → (Ival.mk v0 v1).mem b.v.val →
      checkJumpTree tr t0 t1 x0 x1 v0 v1 = true →
      compatible a.law b.law
  | .exclude, _, _, _, _, _, _, _, _, hsig, ht, hx, hv, hchk =>
      False.elim (checkJumpExclude_sound hsig ht hx hv hchk)
  | .accept _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, _, hsig, ht, hx, hv, hchk =>
      checkJumpAccept_sound hsig ht hx hv hchk
  | .splitT tm lo hi, t0, t1, x0, x1, v0, v1, a, b, hsig, ht, hx, hv, hchk => by
      simp only [checkJumpTree, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨_, _, hlo, hhi⟩
      rcases le_total (a.p.val * (1 - a.p.val) * (-a.J.val / (-b.J.val)) ^ 2) (toReal tm) with hle | hge
      · exact checkJumpTree_sound lo (t0 := t0) (t1 := tm) hsig ⟨ht.1, hle⟩ hx hv hlo
      · exact checkJumpTree_sound hi (t0 := tm) (t1 := t1) hsig ⟨hge, ht.2⟩ hx hv hhi
  | .splitX xm lo hi, t0, t1, x0, x1, v0, v1, a, b, hsig, ht, hx, hv, hchk => by
      simp only [checkJumpTree, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨_, _, hlo, hhi⟩
      rcases le_total (-b.J.val) (toReal xm) with hle | hge
      · exact checkJumpTree_sound lo (x0 := x0) (x1 := xm) hsig ht ⟨hx.1, hle⟩ hv hlo
      · exact checkJumpTree_sound hi (x0 := xm) (x1 := x1) hsig ht ⟨hge, hx.2⟩ hv hhi
  | .splitV vm lo hi, t0, t1, x0, x1, v0, v1, a, b, hsig, ht, hx, hv, hchk => by
      simp only [checkJumpTree, Bool.and_eq_true, and_assoc] at hchk
      rcases hchk with ⟨_, _, hlo, hhi⟩
      rcases le_total b.v.val (toReal vm) with hle | hge
      · exact checkJumpTree_sound lo (v0 := v0) (v1 := vm) hsig ht hx ⟨hv.1, hle⟩ hlo
      · exact checkJumpTree_sound hi (v0 := vm) (v1 := v1) hsig ht hx ⟨hge, hv.2⟩ hhi

/-- Exact outer dyadic domain constants for Jump-MS `[7/25, 7/10] × [1/10, 1/2] × [1/25, 1]`. -/
def T0_J : Int := fdiv (7 * SCALE) 25
def T1_J : Int := cdiv (7 * SCALE) 10
def X0_J : Int := fdiv (1 * SCALE) 10
def X1_J : Int := cdiv (1 * SCALE) 2
def V0_J : Int := fdiv (1 * SCALE) 25
def V1_J : Int := SCALE

/-- Combine a verified list of contiguous `t`-shards covering `[T0_J, T1_J]` into `jump_ms_compatible`! -/
theorem jump_ms_compatible_of_shards
    (shards : List (Int × Int × JumpTree))
    (hcover : ∀ {a : JumpParams} {b : MultiParams},
      signature a.law = signature b.law →
      let t := a.p.val * (1 - a.p.val) * (-a.J.val / (-b.J.val)) ^ 2
      (Ival.mk T0_J T1_J).mem t →
      ∃ s ∈ shards, (Ival.mk s.1 s.2.1).mem t)
    (hok : ∀ s ∈ shards, checkJumpTree s.2.2 s.1 s.2.1 X0_J X1_J V0_J V1_J = true) :
    ∀ (a : JumpParams) (b : MultiParams),
      signature a.law = signature b.law → compatible a.law b.law := by
  intro a b hsig
  obtain ⟨ht0, ht1, hx0, hx1, hv0, hv1, _, _, _, _, _, _⟩ := jump_overlap_t_bounds hsig
  have ht : (Ival.mk T0_J T1_J).mem (a.p.val * (1 - a.p.val) * (-a.J.val / (-b.J.val)) ^ 2) := by
    have hlo : toReal T0_J ≤ 7 / 25 := by simpa [T0_J, Ival.ofRat] using (Ival.ofRat_mem (p := 7) (q := 25) (by decide)).1
    have hhi : (7 / 10 : ℝ) ≤ toReal T1_J := by simpa [T1_J, Ival.ofRat] using (Ival.ofRat_mem (p := 7) (q := 10) (by decide)).2
    exact ⟨hlo.trans ht0, ht1.trans hhi⟩
  have hx : (Ival.mk X0_J X1_J).mem (-b.J.val) := by
    have hlo : toReal X0_J ≤ 1 / 10 := by simpa [X0_J, Ival.ofRat] using (Ival.ofRat_mem (p := 1) (q := 10) (by decide)).1
    have hhi : (1 / 2 : ℝ) ≤ toReal X1_J := by simpa [X1_J, Ival.ofRat] using (Ival.ofRat_mem (p := 1) (q := 2) (by decide)).2
    exact ⟨hlo.trans hx0, hx1.trans hhi⟩
  have hv : (Ival.mk V0_J V1_J).mem b.v.val := by
    have hlo : toReal V0_J ≤ 1 / 25 := by simpa [V0_J, Ival.ofRat] using (Ival.ofRat_mem (p := 1) (q := 25) (by decide)).1
    have hhi : (1 : ℝ) ≤ toReal V1_J := by rw [V1_J, toReal_scale]
    exact ⟨hlo.trans hv0, hv1.trans hhi⟩
  obtain ⟨⟨ta, tb, tr⟩, hmem, ht_in⟩ := hcover hsig ht
  exact checkJumpTree_sound tr hsig ht_in hx hv (hok ⟨ta, tb, tr⟩ hmem)

end FourMomentOptionPricing.JumpCore
