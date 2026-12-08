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

@[expose] public section

/-!
# Verified SV-MS Overlap Certificate Engine (`SVCore`)

Defines `SVTree`, the exact pure-kernel computable checker `checkSVTree`, and proves
`checkSVTree_sound`: if `checkSVTree tr x0 x1 v0 v1 = true` on an outer dyadic enclosure of
`[1/10, 1/2] × [1/25, 1]`, then `∀ a : VolatilityParams, ∀ b : MultiParams,
signature a.law = signature b.law → compatible a.law b.law`.
-/

open MeasureTheory ProbabilityTheory Set

namespace FourMomentOptionPricing.SVCore

open FourMomentOptionPricing.IntervalJet
open FourMomentOptionPricing.BumpWitness
open FourMomentOptionPricing.CallCurvature
open FourMomentOptionPricing.HermiteBound
open FourMomentOptionPricing.CertCore

/-! ### 1. Exact Real SV-MS Overlap Parameter Functions -/

noncomputable def svSpread (x : ℝ) : ℝ :=
  (volatilityB x + Real.sqrt ((volatilityB x) ^ 2 + 4 * volatilityA x * volatilityC x)) /
    (2 * volatilityA x)

noncomputable def svAmp (x : ℝ) : ℝ :=
  Real.sqrt ((27 * x ^ 3 + 228 * x * svSpread x) / 384)

noncomputable def svTotVar (x v : ℝ) : ℝ :=
  v + svSpread x / 8 + 19 * x ^ 2 / 64

noncomputable def svBaseVar (x v : ℝ) : ℝ :=
  svTotVar x v - (svAmp x) ^ 2 / 4

/-- Derive all exact SV-MS overlap identities from `signature a.law = signature b.law`. -/
theorem sv_overlap_eqs {a : VolatilityParams} {b : MultiParams}
    (h : signature a.law = signature b.law) :
    let x := -b.J.val
    let v := b.v.val
    let u := v * b.η.val
    let asv := a.v.val * a.η.val
    1 / 10 ≤ x ∧ x ≤ 1 / 2 ∧ 1 / 25 ≤ v ∧ v ≤ 1 ∧
      u = svSpread x ∧ asv = svAmp x ∧
      logVar a.law = svTotVar x v ∧ logVar b.law = svTotVar x v ∧
      a.v.val = svBaseVar x v := by
  intro x v u asv
  have hx0 : 1 / 10 ≤ x := by dsimp [x]; linarith [b.J.2.2]
  have hx1 : x ≤ 1 / 2 := by dsimp [x]; linarith [b.J.2.1]
  have hv0 : 1 / 25 ≤ v := b.v.2.1
  have hv1 : v ≤ 1 := b.v.2.2
  have hu_pos : 0 < u := mul_pos (by linarith) (by linarith [b.η.2.1])
  have hasv_pos : 0 < asv := mul_pos (by linarith [a.v.2.1]) (by linarith [a.η.2.1])
  have hsv := svMeasure_moments (v := a.v.val) (η := a.η.val)
    (by linarith [a.v.2.1]) (by linarith [a.η.2.1]) (by linarith [a.η.2.2])
  have hms := multiScaleMeasure_moments (v := b.v.val) (η := b.η.val) (J := b.J.val)
    (by linarith [b.v.2.1]) (by linarith [b.η.2.1]) (by linarith [b.η.2.2])
  simp only [signature, VolatilityParams.law, MultiParams.law, hsv.2.1, hsv.2.2.1, hsv.2.2.2,
    hms.2.1, hms.2.2.1, hms.2.2.2, Prod.mk.injEq] at h
  obtain ⟨hv_eq, h3_eq, h4_eq⟩ := h
  have h3' : 3 * asv ^ 2 / 2 = (27 * x ^ 3 + 228 * x * u) / 256 := by
    dsimp [asv, x, u]; linarith only [h3_eq]
  have h4' : 3 * asv ^ 2 - asv ^ 4 / 8 = (-163 * x ^ 4 + 1296 * x ^ 2 * u + 1824 * u ^ 2) / 2048 := by
    dsimp [asv, x, u]; linarith only [h4_eq]
  have hu_eq : u = svSpread x :=
    shared_volatility_spread (by linarith) (by linarith) hu_pos h3' h4'
  have hasv_sq : asv ^ 2 = (27 * x ^ 3 + 228 * x * svSpread x) / 384 := by
    rw [← hu_eq]; linarith only [h3']
  have hasv_eq : asv = svAmp x := by
    unfold svAmp; rw [← hasv_sq, Real.sqrt_sq hasv_pos.le]
  have hV_b : logVar b.law = svTotVar x v := by
    unfold MultiParams.law svTotVar
    rw [hms.2.1, ← hu_eq]
  have hV_a : logVar a.law = svTotVar x v := by
    unfold VolatilityParams.law svTotVar
    rw [hsv.2.1]
    have : a.v.val + (a.v.val * a.η.val) ^ 2 / 4 = b.v.val + (b.v.val * b.η.val) / 8 + 19 * (-b.J.val) ^ 2 / 64 := by
      linarith only [hv_eq]
    rw [this, ← hu_eq]
  have hav_eq : a.v.val = svBaseVar x v := by
    unfold svBaseVar svTotVar
    rw [← hasv_eq, ← hu_eq]
    dsimp [asv, x, v, u]
    linarith only [hv_eq]
  exact ⟨hx0, hx1, hv0, hv1, hu_eq, hasv_eq, hV_a, hV_b, hav_eq⟩

/-! ### 2. Computable `Ival` & `Jet2` SV Overlap Evaluators -/

def svSpreadIval (xI : Ival) : Option Ival := do
  let x2 := xI.sq
  let x3 := x2.mul xI
  let x4 := x2.sq
  let x6 := x4.mul x2
  let A := (Ival.ofInt 116736).add (Ival.smulInt 5776 x2)
  let B := ((Ival.smulInt 233472 xI).sub (Ival.smulInt 82944 x2)).sub (Ival.smulInt 1368 x4)
  let C := ((Ival.smulInt 27648 x3).add (Ival.smulInt 10432 x4)).sub (Ival.smulInt 81 x6)
  let disc := B.sq.add (Ival.smulInt 4 (A.mul C))
  let r ← ssqrtPos disc
  sdiv (B.add r) (Ival.smulInt 2 A)

def svAmpIval (xI uI : Ival) : Option Ival := do
  let x3 := xI.sq.mul xI
  let num := (Ival.smulInt 27 x3).add (Ival.smulInt 228 (xI.mul uI))
  ssqrtPos (num.divInt 384)

def svVVsvIval (xI vI uI asvI : Ival) : Ival × Ival :=
  let V := (vI.add (uI.divInt 8)).add ((Ival.smulInt 19 xI.sq).divInt 64)
  let vsv := V.sub (asvI.sq.divInt 4)
  (V, vsv)

def svLawIval (vsvI asvI : Ival) : List (Ival × Ival × Ival) :=
  let v1 := vsvI.sub asvI
  let v2 := vsvI.add asvI
  [(I_HALF, (v1.divInt 2).neg, v1), (I_HALF, (v2.divInt 2).neg, v2)]

def svSpreadJet (xJ : Jet2) : Option Jet2 := do
  let x2 := xJ.sq
  let x3 := x2.mul xJ
  let x4 := x2.sq
  let x6 := x4.mul x2
  let A := (Jet2.const (Ival.ofInt 116736)).add (jsmul 5776 x2)
  let B := ((jsmul 233472 xJ).sub (jsmul 82944 x2)).sub (jsmul 1368 x4)
  let C := ((jsmul 27648 x3).add (jsmul 10432 x4)).sub (jsmul 81 x6)
  let disc := B.sq.add (jsmul 4 (A.mul C))
  let r ← jsqrt disc
  jdiv (B.add r) (jsmul 2 A)

def svAmpJet (xJ uJ : Jet2) : Option Jet2 := do
  let x3 := xJ.sq.mul xJ
  let num := (jsmul 27 x3).add (jsmul 228 (xJ.mul uJ))
  jsqrt (jdivInt num 384)

def svVVsvJet (xJ vJ uJ asvJ : Jet2) : Jet2 × Jet2 :=
  let V := (vJ.add (jdivInt uJ 8)).add (jdivInt (jsmul 19 xJ.sq) 64)
  let vsv := V.sub (jdivInt asvJ.sq 4)
  (V, vsv)

def svLawJet (vsvJ asvJ : Jet2) : Option (List (Jet2 × Jet2 × Jet2) × List (Jet2 × Jet2 × Jet2)) := do
  let v1 := vsvJ.sub asvJ
  let v2 := vsvJ.add asvJ
  let s1 ← jsqrt v1
  let s2 ← jsqrt v2
  return (
    [(Jet2.const I_HALF, (jdivInt v1 2).neg, v1),
     (Jet2.const I_HALF, (jdivInt v2 2).neg, v2)],
    [(Jet2.const I_HALF, Jet2.const Ival.one, s1),
     (Jet2.const I_HALF, Jet2.const Ival.one, s2)]
  )

lemma svSpreadIval_sound {xI uI : Ival} {x : ℝ} (h : svSpreadIval xI = some uI) (hx : xI.mem x) :
    uI.mem (svSpread x) := by
  unfold svSpreadIval at h
  set x2 := xI.sq; set x3 := x2.mul xI; set x4 := x2.sq; set x6 := x4.mul x2
  set A := (Ival.ofInt 116736).add (Ival.smulInt 5776 x2)
  set B := ((Ival.smulInt 233472 xI).sub (Ival.smulInt 82944 x2)).sub (Ival.smulInt 1368 x4)
  set C := ((Ival.smulInt 27648 x3).add (Ival.smulInt 10432 x4)).sub (Ival.smulInt 81 x6)
  set disc := B.sq.add (Ival.smulInt 4 (A.mul C))
  cases hr : ssqrtPos disc with
  | none => simp [x2, x3, x4, x6, A, B, C, disc, hr] at h
  | some r =>
    simp [x2, x3, x4, x6, A, B, C, disc, hr] at h
    have hx2 : x2.mem (x ^ 2) := Ival.sq_mem hx
    have hx3 : x3.mem (x ^ 3) := by simpa [pow_succ] using Ival.mul_mem hx2 hx
    have hx4 : x4.mem (x ^ 4) := by
      have := Ival.sq_mem hx2; convert this using 1; ring
    have hx6 : x6.mem (x ^ 6) := by
      have := Ival.mul_mem hx4 hx2; convert this using 1; ring
    have hA : A.mem (volatilityA x) := by
      unfold volatilityA
      exact Ival.add_mem (by simpa using Ival.ofInt_mem 116736) (by simpa using Ival.smulInt_mem 5776 hx2)
    have hB : B.mem (volatilityB x) := by
      unfold volatilityB
      exact Ival.sub_mem (Ival.sub_mem (by simpa using Ival.smulInt_mem 233472 hx)
        (by simpa using Ival.smulInt_mem 82944 hx2)) (by simpa using Ival.smulInt_mem 1368 hx4)
    have hC : C.mem (volatilityC x) := by
      unfold volatilityC
      exact Ival.sub_mem (Ival.add_mem (by simpa using Ival.smulInt_mem 27648 hx3)
        (by simpa using Ival.smulInt_mem 10432 hx4)) (by simpa using Ival.smulInt_mem 81 hx6)
    have hdisc : disc.mem ((volatilityB x) ^ 2 + 4 * volatilityA x * volatilityC x) := by
      convert Ival.add_mem (Ival.sq_mem hB) (Ival.smulInt_mem 4 (Ival.mul_mem hA hC)) using 1
      norm_num; ring
    have hr_m := (ssqrtPos_sound hr hdisc).1
    exact sdiv_sound h (Ival.add_mem hB hr_m) (by simpa using Ival.smulInt_mem 2 hA)

lemma svAmpIval_sound {xI uI aI : Ival} {x : ℝ} (h : svAmpIval xI uI = some aI)
    (hx : xI.mem x) (hu : uI.mem (svSpread x)) : aI.mem (svAmp x) := by
  unfold svAmpIval at h
  have hx3 : (xI.sq.mul xI).mem (x ^ 3) := by simpa [pow_succ] using Ival.mul_mem (Ival.sq_mem hx) hx
  have hnum : ((Ival.smulInt 27 (xI.sq.mul xI)).add (Ival.smulInt 228 (xI.mul uI))).mem
      (27 * x ^ 3 + 228 * x * svSpread x) := by
    simpa [mul_assoc] using Ival.add_mem (by simpa using Ival.smulInt_mem 27 hx3)
      (by simpa [mul_assoc] using Ival.smulInt_mem 228 (Ival.mul_mem hx hu))
  have hq := Ival.divInt_mem (d := 384) (by decide) hnum
  exact (ssqrtPos_sound h (by simpa using hq)).1

lemma svVVsvIval_sound {xI vI uI aI : Ival} {x v : ℝ}
    (hx : xI.mem x) (hv : vI.mem v) (hu : uI.mem (svSpread x)) (ha : aI.mem (svAmp x)) :
    (svVVsvIval xI vI uI aI).1.mem (svTotVar x v) ∧
    (svVVsvIval xI vI uI aI).2.mem (svBaseVar x v) := by
  have hV : (svVVsvIval xI vI uI aI).1.mem (svTotVar x v) := by
    unfold svVVsvIval svTotVar
    exact Ival.add_mem (Ival.add_mem hv (by simpa using Ival.divInt_mem (d := 8) (by decide) hu))
      (by simpa using Ival.divInt_mem (d := 64) (by decide) (by simpa using Ival.smulInt_mem 19 (Ival.sq_mem hx)))
  refine ⟨hV, ?_⟩
  unfold svVVsvIval svBaseVar
  exact Ival.sub_mem hV (by simpa using Ival.divInt_mem (d := 4) (by decide) (Ival.sq_mem ha))

lemma svLawIval_sound {vsvI asvI : Ival} {vsv asv : ℝ} (hv : vsvI.mem vsv) (ha : asvI.mem asv) :
    AtomsMem (svLawIval vsvI asvI)
      [⟨1 / 2, -(vsv - asv) / 2, vsv - asv⟩, ⟨1 / 2, -(vsv + asv) / 2, vsv + asv⟩] := by
  have hv1 := Ival.sub_mem hv ha
  have hv2 := Ival.add_mem hv ha
  have hm1 : ((vsvI.sub asvI).divInt 2).neg.mem (-(vsv - asv) / 2) := by
    convert Ival.neg_mem (Ival.divInt_mem (d := 2) (by decide) hv1) using 1; norm_num; ring
  have hm2 : ((vsvI.add asvI).divInt 2).neg.mem (-(vsv + asv) / 2) := by
    convert Ival.neg_mem (Ival.divInt_mem (d := 2) (by decide) hv2) using 1; norm_num; ring
  exact ⟨I_HALF_mem, hm1, hv1, I_HALF_mem, hm2, hv2, trivial⟩

lemma svSpreadJet_sound {xJ uJ : Jet2} {Dom : Set ℝ}
    (h : svSpreadJet xJ = some uJ) (hx : SoundEx xJ id Dom) :
    SoundEx uJ svSpread Dom := by
  simp only [svSpreadJet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨r, hr, h⟩
  have hx' : SoundEx xJ (fun x => x) Dom := hx
  have hx2 : SoundEx xJ.sq (fun x => x ^ 2) Dom := hx'.sq
  have hx3 : SoundEx (xJ.sq.mul xJ) (fun x => x ^ 3) Dom := by
    have := hx2.mul hx'; convert this using 1; ext x; ring
  have hx4 : SoundEx xJ.sq.sq (fun x => x ^ 4) Dom := by
    have := hx2.sq; convert this using 1; ext x; ring
  have hx6 : SoundEx (xJ.sq.sq.mul xJ.sq) (fun x => x ^ 6) Dom := by
    have := hx4.mul hx2; convert this using 1; ext x; ring
  have hA : SoundEx ((Jet2.const (Ival.ofInt 116736)).add (jsmul 5776 xJ.sq)) volatilityA Dom := by
    have := (SoundEx.const (by simpa using Ival.ofInt_mem 116736 : (Ival.ofInt 116736).mem (116736 : ℝ))).add (hx2.smul 5776)
    convert this using 1; ext x; unfold volatilityA; norm_num
  have hB : SoundEx (((jsmul 233472 xJ).sub (jsmul 82944 xJ.sq)).sub (jsmul 1368 xJ.sq.sq)) volatilityB Dom := by
    have := ((hx'.smul 233472).sub (hx2.smul 82944)).sub (hx4.smul 1368)
    convert this using 1; ext x; unfold volatilityB; norm_num
  have hC : SoundEx (((jsmul 27648 (xJ.sq.mul xJ)).add (jsmul 10432 xJ.sq.sq)).sub (jsmul 81 (xJ.sq.sq.mul xJ.sq))) volatilityC Dom := by
    have := ((hx3.smul 27648).add (hx4.smul 10432)).sub (hx6.smul 81)
    convert this using 1; ext x; unfold volatilityC; norm_num
  have hdisc : SoundEx ((((jsmul 233472 xJ).sub (jsmul 82944 xJ.sq)).sub (jsmul 1368 xJ.sq.sq)).sq.add
      (jsmul 4 (((Jet2.const (Ival.ofInt 116736)).add (jsmul 5776 xJ.sq)).mul
        (((jsmul 27648 (xJ.sq.mul xJ)).add (jsmul 10432 xJ.sq.sq)).sub (jsmul 81 (xJ.sq.sq.mul xJ.sq))))))
      (fun x => (volatilityB x) ^ 2 + 4 * volatilityA x * volatilityC x) Dom := by
    have := hB.sq.add ((hA.mul hC).smul 4)
    convert this using 1; ext x; norm_num; ring
  have hrS := (SoundEx.jsqrt hr hdisc).1
  have hres := SoundEx.jdiv h (hB.add hrS) (hA.smul 2)
  convert hres using 1; ext x; unfold svSpread; norm_num

lemma svAmpJet_sound {xJ uJ aJ : Jet2} {Dom : Set ℝ}
    (h : svAmpJet xJ uJ = some aJ) (hx : SoundEx xJ id Dom) (hu : SoundEx uJ svSpread Dom) :
    SoundEx aJ svAmp Dom := by
  unfold svAmpJet at h
  have hx' : SoundEx xJ (fun x => x) Dom := hx
  have hx3 : SoundEx (xJ.sq.mul xJ) (fun x => x ^ 3) Dom := by
    have := hx'.sq.mul hx'; convert this using 1; ext x; ring
  have hnum : SoundEx ((jsmul 27 (xJ.sq.mul xJ)).add (jsmul 228 (xJ.mul uJ)))
      (fun x => 27 * x ^ 3 + 228 * x * svSpread x) Dom := by
    have := (hx3.smul 27).add ((hx'.mul hu).smul 228)
    convert this using 1; ext x; norm_num; ring
  have hq : SoundEx (jdivInt ((jsmul 27 (xJ.sq.mul xJ)).add (jsmul 228 (xJ.mul uJ))) 384)
      (fun x => (27 * x ^ 3 + 228 * x * svSpread x) / 384) Dom := by
    simpa using hnum.divInt (d := 384) (by decide)
  exact (SoundEx.jsqrt h hq).1

lemma svVVsvJet_sound {xJ vJ uJ aJ : Jet2} {v : ℝ} {Dom : Set ℝ}
    (hx : SoundEx xJ id Dom) (hv : SoundEx vJ (fun _ => v) Dom)
    (hu : SoundEx uJ svSpread Dom) (ha : SoundEx aJ svAmp Dom) :
    SoundEx (svVVsvJet xJ vJ uJ aJ).1 (fun x => svTotVar x v) Dom ∧
    SoundEx (svVVsvJet xJ vJ uJ aJ).2 (fun x => svBaseVar x v) Dom := by
  have hV : SoundEx (svVVsvJet xJ vJ uJ aJ).1 (fun x => svTotVar x v) Dom := by
    unfold svVVsvJet svTotVar
    have h1 := hv.add (by simpa using hu.divInt (d := 8) (by decide))
    have h2 : SoundEx (jdivInt (jsmul 19 xJ.sq) 64) (fun x => 19 * x ^ 2 / 64) Dom := by
      simpa using (hx.sq.smul 19).divInt (d := 64) (by decide)
    exact h1.add h2
  refine ⟨hV, ?_⟩
  unfold svVVsvJet svBaseVar
  exact hV.sub (by simpa using ha.sq.divInt (d := 4) (by decide))

lemma svLawJet_sound {vsvJ asvJ : Jet2} {lawJ wfsJ : List (Jet2 × Jet2 × Jet2)}
    {vsv asv : ℝ → ℝ} {Dom : Set ℝ}
    (h : svLawJet vsvJ asvJ = some (lawJ, wfsJ))
    (hv : SoundEx vsvJ vsv Dom) (ha : SoundEx asvJ asv Dom) :
    JetAtomsSound lawJ
      [(fun _ => 1 / 2, fun x => -(vsv x - asv x) / 2, fun x => vsv x - asv x),
       (fun _ => 1 / 2, fun x => -(vsv x + asv x) / 2, fun x => vsv x + asv x)] Dom ∧
    List.Forall₂ (fun (a : Jet2 × Jet2 × Jet2) (b : ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) =>
        |b.1| ≤ 1 ∧ SoundEx a.1 b.2.1 Dom ∧ SoundEx a.2.1 b.2.2.1 Dom ∧ SoundEx a.2.2 b.2.2.2 Dom)
      wfsJ
      [(1, fun _ => 1 / 2, fun _ => 1, fun x => Real.sqrt (vsv x - asv x)),
       (1, fun _ => 1 / 2, fun _ => 1, fun x => Real.sqrt (vsv x + asv x))] := by
  unfold svLawJet at h
  cases hs1 : jsqrt (vsvJ.sub asvJ) with
  | none => simp [hs1] at h
  | some s1 =>
    simp [hs1] at h
    cases hs2 : jsqrt (vsvJ.add asvJ) with
    | none => simp [hs2] at h
    | some s2 =>
      simp [hs2] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv1 := hv.sub ha; have hv2 := hv.add ha
      refine ⟨?_, ?_⟩
      · refine ⟨SoundEx.const I_HALF_mem, ?_, hv1, SoundEx.const I_HALF_mem, ?_, hv2, trivial⟩
        · convert (hv1.divInt (d := 2) (by decide)).neg using 1; ext x; norm_num; ring
        · convert (hv2.divInt (d := 2) (by decide)).neg using 1; ext x; norm_num; ring
      · refine List.Forall₂.cons ⟨by norm_num, SoundEx.const I_HALF_mem, SoundEx.const Ival.one_mem,
            (SoundEx.jsqrt hs1 hv1).1⟩ ?_
        refine List.Forall₂.cons ⟨by norm_num, SoundEx.const I_HALF_mem, SoundEx.const Ival.one_mem,
            (SoundEx.jsqrt hs2 hv2).1⟩ List.Forall₂.nil

/-! ### 3. `SVTree` Certificate Structure, Pure-Kernel Checker, and Soundness -/

inductive SVTree where
  | exclude : SVTree
  | accept (c s z1 t1 sgn1 z2 t2 sgn2 : Int) : SVTree
  | splitX (xm : Int) (lo hi : SVTree) : SVTree
  | splitV (vm : Int) (lo hi : SVTree) : SVTree
  deriving Repr

def checkSVExclude (x0 x1 v0 v1 : Int) : Bool :=
  let xI : Ival := ⟨x0, x1⟩
  let vI : Ival := ⟨v0, v1⟩
  match do
    let uI ← svSpreadIval xI
    let asvI ← svAmpIval xI uI
    let (_, vsvI) := svVVsvIval xI vI uI asvI
    return decide (
      uI.lo > (I_FOUR_FIFTHS.mul vI).hi ∨
      uI.hi < (I_FIFTH.mul vI).lo ∨
      vsvI.lo > SCALE ∨
      vsvI.hi < I_TWENTY_FIFTH.lo ∨
      asvI.lo > (I_FOUR_FIFTHS.mul vsvI).hi ∨
      asvI.hi < (I_FIFTH.mul vsvI).lo) with
  | some true => true
  | _ => false

def checkSVCorner (xc v0 v1 c s z1 t1 sgn1 z2 t2 sgn2 : Int) : Option Int := do
  let xcI : Ival := ⟨xc, xc⟩
  let v0I : Ival := ⟨v0, v0⟩
  let v1I : Ival := ⟨v1, v1⟩
  let ucI ← svSpreadIval xcI
  let acI ← svAmpIval xcI ucI
  let (_, vsv0c) := svVVsvIval xcI v0I ucI acI
  let (V1c, vsv1c) := svVVsvIval xcI v1I ucI acI
  let sv0 := svLawIval vsv0c acI
  let ms0 ← msLawIval xcI v0I ucI
  let atoms := sv0 ++ ms0.map (fun (w, m, v) => (w.neg, m, v))
  let ub ← ivalHermiteUB atoms c s 8
  let sv1 := svLawIval vsv1c acI
  let ms1 ← msLawIval xcI v1I ucI
  let lb1 ← ivalBumpSigned sv1 V1c z1 t1 sgn1
  let lb2 ← ivalBumpSigned ms1 V1c z2 t2 sgn2
  let lb := lb1.add lb2
  let marg := (I_THREE_QUARTERS.mul lb).sub ub
  return marg.lo

def checkSVAccept (x0 x1 v0 v1 c s z1 t1 sgn1 z2 t2 sgn2 : Int) : Bool :=
  if x0 ≤ x1 ∧ v0 ≤ v1 ∧ 0 < v0 ∧ 0 < s ∧ 0 < t1 ∧ 0 < t2 then
    let xI : Ival := ⟨x0, x1⟩
    let v0I : Ival := ⟨v0, v0⟩
    let v1I : Ival := ⟨v1, v1⟩
    match (do
      -- 1. Domain positivity on `[x0, x1]` at `v0`
      let uBox ← svSpreadIval xI
      let asvBox ← svAmpIval xI uBox
      let (_, vsv0Box) := svVVsvIval xI v0I uBox asvBox
      if 0 < uBox.lo ∧ 0 < asvBox.lo ∧
         0 < (v0I.sub (uBox.divInt 2)).lo ∧
         0 < (vsv0Box.sub asvBox).lo then do
        -- 2. Corner margins at `x0` and `x1`
        let m0 ← checkSVCorner x0 v0 v1 c s z1 t1 sgn1 z2 t2 sgn2
        let m1 ← checkSVCorner x1 v0 v1 c s z1 t1 sgn1 z2 t2 sgn2
        let minMarg := min m0 m1
        if 0 < minMarg then do
          -- 3. 1D `Jet2` curvature on `[x0, x1]`
          let xJ := Jet2.var xI
          let uJ ← svSpreadJet xJ
          let asvJ ← svAmpJet xJ uJ
          let (_, vsv0J) := svVVsvJet xJ (Jet2.const v0I) uJ asvJ
          let (V1J, vsv1J) := svVVsvJet xJ (Jet2.const v1I) uJ asvJ
          let (_, sv0Wfs) ← svLawJet vsv0J asvJ
          let (_, ms0Wfs) ← msLawJet xJ (Jet2.const v0I) uJ
          let Mub ← jetCallCurv (sv0Wfs ++ ms0Wfs)
          let (sv1J, _) ← svLawJet vsv1J asvJ
          let (ms1J, _) ← msLawJet xJ (Jet2.const v1I) uJ
          let jb1 ← jetBumpSigned sv1J V1J z1 t1 sgn1
          let jb2 ← jetBumpSigned ms1J V1J z2 t2 sgn2
          let Mlb := jb1.d2.iabs.add jb2.d2.iabs
          let dx : Ival := ⟨x1 - x0, x1 - x0⟩
          let dx2_8 := dx.sq.divInt 8
          let rem := dx2_8.mul (Mub.add (I_THREE_QUARTERS.mul Mlb))
          return decide (rem.hi ≤ minMarg)
        else none
      else none) with
    | some true => true
    | _ => false
  else false

def checkSVTree : SVTree → Int → Int → Int → Int → Bool
  | .exclude, x0, x1, v0, v1 => checkSVExclude x0 x1 v0 v1
  | .accept c s z1 t1 sgn1 z2 t2 sgn2, x0, x1, v0, v1 =>
      checkSVAccept x0 x1 v0 v1 c s z1 t1 sgn1 z2 t2 sgn2
  | .splitX xm lo hi, x0, x1, v0, v1 =>
      decide (x0 ≤ xm ∧ xm ≤ x1) &&
      checkSVTree lo x0 xm v0 v1 && checkSVTree hi xm x1 v0 v1
  | .splitV vm lo hi, x0, x1, v0, v1 =>
      decide (v0 ≤ vm ∧ vm ≤ v1) &&
      checkSVTree lo x0 x1 v0 vm && checkSVTree hi x0 x1 vm v1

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

lemma checkSVExclude_sound {x0 x1 v0 v1 : Int} {a : VolatilityParams} {b : MultiParams}
    (hsig : signature a.law = signature b.law)
    (hx : (Ival.mk x0 x1).mem (-b.J.val)) (hv : (Ival.mk v0 v1).mem b.v.val)
    (hchk : checkSVExclude x0 x1 v0 v1 = true) : False := by
  obtain ⟨_, _, _, _, hu_eq, hasv_eq, _, _, hav_eq⟩ := sv_overlap_eqs hsig
  unfold checkSVExclude at hchk
  have hchk := match_some_true hchk
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨uI, hu, asvI, ha, hchk⟩
  have hu_m : uI.mem (b.v.val * b.η.val) := hu_eq ▸ svSpreadIval_sound hu hx
  have ha_m : asvI.mem (a.v.val * a.η.val) := hasv_eq ▸ svAmpIval_sound ha hx (hu_eq ▸ hu_m)
  have hvsv_m : (svVVsvIval ⟨x0, x1⟩ ⟨v0, v1⟩ uI asvI).2.mem a.v.val :=
    hav_eq ▸ (svVVsvIval_sound hx hv (hu_eq ▸ hu_m) (hasv_eq ▸ ha_m)).2
  have hvb_pos : 0 < b.v.val := by linarith [b.v.2.1]
  have hva_pos : 0 < a.v.val := by linarith [a.v.2.1]
  rcases hchk with h1 | h2 | h3 | h4 | h5 | h6
  · have hle : b.v.val * b.η.val ≤ (4 / 5 : ℝ) * b.v.val := by
      nlinarith [b.η.2.2, hvb_pos]
    have hm := Ival.mul_mem I_FOUR_FIFTHS_mem hv
    linarith [hu_m.1, hm.2, toReal_lt h1]
  · have hge : (1 / 5 : ℝ) * b.v.val ≤ b.v.val * b.η.val := by
      nlinarith [b.η.2.1, hvb_pos]
    have hm := Ival.mul_mem I_FIFTH_mem hv
    linarith [hu_m.2, hm.1, toReal_lt h2]
  · have hle : a.v.val ≤ 1 := a.v.2.2
    linarith [hvsv_m.1, toReal_scale, toReal_lt h3]
  · have hge : (1 / 25 : ℝ) ≤ a.v.val := a.v.2.1
    linarith [hvsv_m.2, I_TWENTY_FIFTH_mem.1, toReal_lt h4]
  · have hle : a.v.val * a.η.val ≤ (4 / 5 : ℝ) * a.v.val := by
      nlinarith [a.η.2.2, hva_pos]
    have hm := Ival.mul_mem I_FOUR_FIFTHS_mem hvsv_m
    linarith [ha_m.1, hm.2, toReal_lt h5]
  · have hge : (1 / 5 : ℝ) * a.v.val ≤ a.v.val * a.η.val := by
      nlinarith [a.η.2.1, hva_pos]
    have hm := Ival.mul_mem I_FIFTH_mem hvsv_m
    linarith [ha_m.2, hm.1, toReal_lt h6]

/-- Pointwise corner bound from `checkSVCorner`. -/
lemma checkSVCorner_sound {xc v0 v1 c s z1 t1 sgn1 z2 t2 sgn2 m : Int}
    (hv0_pos : 0 < toReal v0) (hv01 : toReal v0 ≤ toReal v1)
    (hu_pos : 0 < svSpread (toReal xc))
    (ha_pos : 0 < svAmp (toReal xc))
    (hv3_pos : 0 < toReal v0 - svSpread (toReal xc) / 2)
    (hv1_pos : 0 < svBaseVar (toReal xc) (toReal v0) - svAmp (toReal xc))
    (hchk : checkSVCorner xc v0 v1 c s z1 t1 sgn1 z2 t2 sgn2 = some m)
    {K : ℝ} (hK : 0 < K) :
    let x := toReal xc
    let u := svSpread x
    let asv := svAmp x
    let vsv0 := svBaseVar x (toReal v0)
    let vsv1 := svBaseVar x (toReal v1)
    let V1 := svTotVar x (toReal v1)
    let s1 : ℝ := if sgn1 < 0 then -1 else 1
    let s2 : ℝ := if sgn2 < 0 then -1 else 1
    let g1 := s1 * (((1 / 2 : ℝ) * gaussBump (toReal z1) (toReal t1) (-(vsv1 - asv) / 2) (vsv1 - asv) +
                     (1 / 2 : ℝ) * gaussBump (toReal z1) (toReal t1) (-(vsv1 + asv) / 2) (vsv1 + asv)) -
                    gaussBump (toReal z1) (toReal t1) (-V1 / 2) V1) / bumpTV (toReal z1) (toReal t1)
    let g2 := s2 * (((1 / 2 : ℝ) * gaussBump (toReal z2) (toReal t2) (multiScaleDrift (toReal v1) (u / toReal v1) (-x)) (toReal v1) +
                     (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2) (multiScaleDrift (toReal v1) (u / toReal v1) (-x) + (-x)) (toReal v1 + u) +
                     (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2) (multiScaleDrift (toReal v1) (u / toReal v1) (-x) - (-x) / 2) (toReal v1 - u / 2)) -
                    gaussBump (toReal z2) (toReal t2) (-V1 / 2) V1) / bumpTV (toReal z2) (toReal t2)
    toReal m ≤ (3 / 4 : ℝ) * (g1 + g2) -
      |callPrice (svMeasure vsv0 (asv / vsv0)) 1 K - callPrice (multiScaleMeasure (toReal v0) (u / toReal v0) (-x)) 1 K| := by
  intro x u asv vsv0 vsv1 V1 s1 s2 g1 g2
  have hv1_pos' : 0 < toReal v1 := lt_of_lt_of_le hv0_pos hv01
  have hvsv0_pos : 0 < vsv0 := by linarith
  unfold checkSVCorner at hchk
  cases huc : svSpreadIval ⟨xc, xc⟩ with
  | none => simp [huc] at hchk
  | some ucI =>
    simp [huc] at hchk
    cases hac : svAmpIval ⟨xc, xc⟩ ucI with
    | none => simp [hac] at hchk
    | some acI =>
      simp [hac] at hchk
      cases hms0 : msLawIval ⟨xc, xc⟩ ⟨v0, v0⟩ ucI with
      | none => simp [hms0] at hchk
      | some ms0 =>
        simp [hms0] at hchk
        cases hub : ivalHermiteUB (svLawIval (svVVsvIval ⟨xc, xc⟩ ⟨v0, v0⟩ ucI acI).2 acI ++
            ms0.map fun (w, mm, vv) => (w.neg, mm, vv)) c s 8 with
        | none => simp [hub] at hchk
        | some ubI =>
          simp [hub] at hchk
          cases hms1 : msLawIval ⟨xc, xc⟩ ⟨v1, v1⟩ ucI with
          | none => simp [hms1] at hchk
          | some ms1 =>
            simp [hms1] at hchk
            cases hlb1 : ivalBumpSigned (svLawIval (svVVsvIval ⟨xc, xc⟩ ⟨v1, v1⟩ ucI acI).2 acI)
                (svVVsvIval ⟨xc, xc⟩ ⟨v1, v1⟩ ucI acI).1 z1 t1 sgn1 with
            | none => simp [hlb1] at hchk
            | some lb1I =>
              simp [hlb1] at hchk
              cases hlb2 : ivalBumpSigned ms1 (svVVsvIval ⟨xc, xc⟩ ⟨v1, v1⟩ ucI acI).1 z2 t2 sgn2 with
              | none => simp [hlb2] at hchk
              | some lb2I =>
                simp [hlb2] at hchk; subst hchk
                have hu_m : ucI.mem u := svSpreadIval_sound huc (mem_pt xc)
                have ha_m : acI.mem asv := svAmpIval_sound hac (mem_pt xc) hu_m
                have hvsv0_m := (svVVsvIval_sound (mem_pt xc) (mem_pt v0) hu_m ha_m).2
                have ⟨hV1_m, hvsv1_m⟩ := svVVsvIval_sound (mem_pt xc) (mem_pt v1) hu_m ha_m
                -- Build atoms list for Hermite UB
                let atoms : List GaussComp :=
                  [⟨1 / 2, -(vsv0 - asv) / 2, vsv0 - asv⟩,
                   ⟨1 / 2, -(vsv0 + asv) / 2, vsv0 + asv⟩,
                   ⟨-(1 / 2), multiScaleDrift (toReal v0) (u / toReal v0) (-x), toReal v0⟩,
                   ⟨-(1 / 4), multiScaleDrift (toReal v0) (u / toReal v0) (-x) + (-x), toReal v0 + u⟩,
                   ⟨-(1 / 4), multiScaleDrift (toReal v0) (u / toReal v0) (-x) - (-x) / 2, toReal v0 - u / 2⟩]
                have hatoms : AtomsMem (svLawIval (svVVsvIval ⟨xc, xc⟩ ⟨v0, v0⟩ ucI acI).2 acI ++
                    ms0.map fun (w, mm, vv) => (w.neg, mm, vv)) atoms := by
                  have h1 := svLawIval_sound hvsv0_m ha_m
                  have h2 := msLawIval_sound hv0_pos hms0 (mem_pt xc) (mem_pt v0) hu_m
                  rcases ms0 with _ | ⟨⟨w1, m1, vv1⟩, _ | ⟨⟨w2, m2, vv2⟩, _ | ⟨⟨w3, m3, vv3⟩, _ | _⟩⟩⟩
                  · cases h2
                  · cases h2.2.2.2
                  · cases h2.2.2.2.2.2.2
                  · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
                           Ival.neg_mem h2.1, h2.2.1, h2.2.2.1,
                           Ival.neg_mem h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
                           Ival.neg_mem h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, trivial⟩
                  · cases h2.2.2.2.2.2.2.2.2.2
                have hbal : (atoms.map fun g => g.w * Real.exp (g.m + g.v / 2)).sum = 0 := by
                  simp only [atoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                  have he1 : -(vsv0 - asv) / 2 + (vsv0 - asv) / 2 = 0 := by ring
                  have he2 : -(vsv0 + asv) / 2 + (vsv0 + asv) / 2 = 0 := by ring
                  rw [he1, he2, Real.exp_zero]
                  have hmart := (multiScaleMeasure_isMartingaleLaw' (u := u) (J := -x) hv0_pos (by linarith) (by linarith)).integral_exp
                  unfold multiScaleMeasure at hmart
                  have hv1' : toReal v0 * (1 + u / toReal v0) = toReal v0 + u := by field_simp [hv0_pos.ne']
                  have hv2' : toReal v0 * (1 - u / toReal v0 / 2) = toReal v0 - u / 2 := by field_simp [hv0_pos.ne']
                  rw [hv1', hv2', integral_add3_smul (by norm_num) (by norm_num) (by norm_num)
                    (integrable_exp_gaussianReal _ _) (integrable_exp_gaussianReal _ _) (integrable_exp_gaussianReal _ _),
                    integral_exp_gaussianReal, integral_exp_gaussianReal, integral_exp_gaussianReal,
                    Real.coe_toNNReal _ hv0_pos.le, Real.coe_toNNReal _ (by linarith : 0 ≤ toReal v0 + u),
                    Real.coe_toNNReal _ hv3_pos.le] at hmart
                  linarith
                have hub_bd := ivalHermiteUB_sound hub hatoms hbal hK
                have hcall_eq :
                    (atoms.map fun g => g.w * callPrice (gaussianReal g.m g.v.toNNReal) 1 K).sum =
                    callPrice (svMeasure vsv0 (asv / vsv0)) 1 K -
                    callPrice (multiScaleMeasure (toReal v0) (u / toReal v0) (-x)) 1 K := by
                  rw [callPrice_svMeasure, callPrice_multiScaleMeasure]
                  have e1 : vsv0 * (1 - asv / vsv0) = vsv0 - asv := by field_simp [hvsv0_pos.ne']
                  have e2 : vsv0 * (1 + asv / vsv0) = vsv0 + asv := by field_simp [hvsv0_pos.ne']
                  have e3 : toReal v0 * (1 + u / toReal v0) = toReal v0 + u := by field_simp [hv0_pos.ne']
                  have e4 : toReal v0 * (1 - u / toReal v0 / 2) = toReal v0 - u / 2 := by field_simp [hv0_pos.ne']
                  rw [e1, e2, e3, e4, Real.coe_toNNReal _ hv1_pos.le, Real.coe_toNNReal _ (by linarith : 0 ≤ vsv0 + asv)]
                  simp only [atoms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                  ring
                rw [hcall_eq] at hub_bd
                -- Bump lower bounds at v1
                have hlb1_m := (ivalBumpSigned_sound hlb1 (svLawIval_sound hvsv1_m ha_m) hV1_m).1
                have hlb2_m := (ivalBumpSigned_sound hlb2
                  (msLawIval_sound hv1_pos' hms1 (mem_pt xc) (mem_pt v1) hu_m) hV1_m).1
                have hlb1_eq : lb1I.mem g1 := by
                  convert hlb1_m using 1
                  dsimp only [g1, s1, vsv1, V1, x, asv]
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                have hlb2_eq : lb2I.mem g2 := by
                  convert hlb2_m using 1
                  dsimp only [g2, s2, V1, x, u]
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
                have hprod_m := Ival.mul_mem I_THREE_QUARTERS_mem (Ival.add_mem hlb1_eq hlb2_eq)
                have hsub_lo : toReal (((I_THREE_QUARTERS.mul (lb1I.add lb2I)).sub ubI).lo) =
                    toReal (I_THREE_QUARTERS.mul (lb1I.add lb2I)).lo - toReal ubI.hi := by
                  simp [Ival.sub, Ival.add, Ival.neg, toReal_add, toReal_neg, sub_eq_add_neg]
                rw [hsub_lo]
                linarith [hprod_m.1, hub_bd]

/-- Soundness of a single `Accept` leaf of `SVTree`. -/
lemma checkSVAccept_sound {x0 x1 v0 v1 c s z1 t1 sgn1 z2 t2 sgn2 : Int}
    {a : VolatilityParams} {b : MultiParams}
    (hsig : signature a.law = signature b.law)
    (hx : (Ival.mk x0 x1).mem (-b.J.val)) (hv : (Ival.mk v0 v1).mem b.v.val)
    (hchk : checkSVAccept x0 x1 v0 v1 c s z1 t1 sgn1 z2 t2 sgn2 = true) :
    compatible a.law b.law := by
  obtain ⟨_, _, _, _, hu_eq, hasv_eq, hV_a, hV_b, hav_eq⟩ := sv_overlap_eqs hsig
  simp only [checkSVAccept] at hchk
  split_ifs at hchk with hok
  obtain ⟨hx01, hv01, hv0p, hsp, ht1p, ht2p⟩ := hok
  have hv0_pos : 0 < toReal v0 := by rw [← toReal_zero]; exact toReal_lt hv0p
  have hv01_R : toReal v0 ≤ toReal v1 := toReal_mono hv01
  have hv1_pos : 0 < toReal v1 := lt_of_lt_of_le hv0_pos hv01_R
  have hx01_R : toReal x0 ≤ toReal x1 := toReal_mono hx01
  have hchk := match_some_true hchk
  obtain ⟨uBox, huBox, hchk⟩ := bind_some hchk
  obtain ⟨asvBox, haBox, hchk⟩ := bind_some hchk
  obtain ⟨hposOk, hchk⟩ := ite_none_some hchk
  obtain ⟨m0, hm0, hchk⟩ := bind_some hchk
  obtain ⟨m1, hm1, hchk⟩ := bind_some hchk
  obtain ⟨hminOk, hchk⟩ := ite_none_some hchk
  obtain ⟨uJ, huJ, hchk⟩ := bind_some hchk
  obtain ⟨asvJ, haJ, hchk⟩ := bind_some hchk
  obtain ⟨⟨sv0J, sv0Wfs⟩, hsv0J, hchk⟩ := bind_some hchk
  obtain ⟨⟨ms0J, ms0Wfs⟩, hms0J, hchk⟩ := bind_some hchk
  obtain ⟨Mub, hMub, hchk⟩ := bind_some hchk
  obtain ⟨⟨sv1J, sv1Wfs⟩, hsv1J, hchk⟩ := bind_some hchk
  obtain ⟨⟨ms1J, ms1Wfs⟩, hms1J, hchk⟩ := bind_some hchk
  obtain ⟨jb1, hjb1, hchk⟩ := bind_some hchk
  obtain ⟨jb2, hjb2, hchk⟩ := bind_some hchk
  have hchk : (((Ival.mk (x1 - x0) (x1 - x0)).sq.divInt 8).mul
      (Mub.add (I_THREE_QUARTERS.mul (jb1.d2.iabs.add jb2.d2.iabs)))).hi ≤ min m0 m1 :=
    of_decide_eq_true (Option.some.inj hchk)
  set xI : Ival := ⟨x0, x1⟩
  set v0I : Ival := ⟨v0, v0⟩
  set v1I : Ival := ⟨v1, v1⟩
  set Dom : Set ℝ := Icc (toReal x0) (toReal x1)
  have hDom_eq : Dom = {y | xI.mem y} := rfl
  -- Positivity on all of `Dom`!
  have hdom_pos : ∀ y ∈ Dom,
      0 < svSpread y ∧ 0 < svAmp y ∧
      0 < toReal v0 - svSpread y / 2 ∧
      0 < svBaseVar y (toReal v0) - svAmp y := by
    intro y hy
    have hu_m := svSpreadIval_sound huBox hy
    have ha_m := svAmpIval_sound haBox hy hu_m
    have hvsv0_m := (svVVsvIval_sound (show xI.mem y from hy) (mem_pt v0) hu_m ha_m).2
    refine ⟨mem_pos_of_lo_pos hu_m hposOk.1,
            mem_pos_of_lo_pos ha_m hposOk.2.1,
            mem_pos_of_lo_pos (Ival.sub_mem (mem_pt v0)
              (by simpa using Ival.divInt_mem (d := 2) (by decide) hu_m)) hposOk.2.2.1,
            mem_pos_of_lo_pos (Ival.sub_mem hvsv0_m ha_m) hposOk.2.2.2⟩
  set x := -b.J.val
  set v := b.v.val
  have hx_mem : x ∈ Dom := hx
  have ⟨hux_p, hax_p, hv3x_p, hv1x_p⟩ := hdom_pos x hx_mem
  have hlo_nn : 0 ≤ v - toReal v0 := sub_nonneg.mpr hv.1
  have hhi_nn : 0 ≤ toReal v1 - v := sub_nonneg.mpr hv.2
  -- Define 1D functions `f_K(y)` and `g(y)` on `Dom`
  let s1 : ℝ := if sgn1 < 0 then -1 else 1
  let s2 : ℝ := if sgn2 < 0 then -1 else 1
  let g1f : ℝ → ℝ := fun y =>
    let vsv1 := svBaseVar y (toReal v1); let asv := svAmp y; let V1 := svTotVar y (toReal v1)
    s1 * (((1 / 2 : ℝ) * gaussBump (toReal z1) (toReal t1) (-(vsv1 - asv) / 2) (vsv1 - asv) +
           (1 / 2 : ℝ) * gaussBump (toReal z1) (toReal t1) (-(vsv1 + asv) / 2) (vsv1 + asv)) -
          gaussBump (toReal z1) (toReal t1) (-V1 / 2) V1) / bumpTV (toReal z1) (toReal t1)
  let g2f : ℝ → ℝ := fun y =>
    let u := svSpread y; let V1 := svTotVar y (toReal v1)
    s2 * (((1 / 2 : ℝ) * gaussBump (toReal z2) (toReal t2) (multiScaleDrift (toReal v1) (u / toReal v1) (-y)) (toReal v1) +
           (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2) (multiScaleDrift (toReal v1) (u / toReal v1) (-y) + (-y)) (toReal v1 + u) +
           (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2) (multiScaleDrift (toReal v1) (u / toReal v1) (-y) - (-y) / 2) (toReal v1 - u / 2)) -
          gaussBump (toReal z2) (toReal t2) (-V1 / 2) V1) / bumpTV (toReal z2) (toReal t2)
  -- Step A: Lower bound on `supPricingError` at `(x, v)` via `v1` convolution!
  have hlb_a : g1f x ≤ supPricingError (fun S K => bsCall S K (logVar a.law).toNNReal) a.law := by
    have hV1_eq : (logVar a.law).toNNReal + (toReal v1 - v).toNNReal =
        (svTotVar x (toReal v1)).toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add]
      have hVa_nn : 0 ≤ svTotVar x v := by unfold svTotVar; positivity
      have hV1_nn : 0 ≤ svTotVar x (toReal v1) := by unfold svTotVar; positivity
      rw [hV_a, Real.coe_toNNReal _ hVa_nn, Real.coe_toNNReal _ hhi_nn,
        Real.coe_toNNReal _ hV1_nn]; unfold svTotVar; ring
    have ha_conv : a.law ∗ bsMeasure (toReal v1 - v).toNNReal =
        svMeasure (svBaseVar x (toReal v1)) (svAmp x / svBaseVar x (toReal v1)) := by
      unfold VolatilityParams.law
      have heq := svMeasure_add_var (v := a.v.val) (η := a.η.val) (h := toReal v1 - v)
        (by linarith [a.v.2.1]) (by linarith [a.η.2.1]) (by linarith [a.η.2.2]) hhi_nn
      rw [heq]; unfold svMeasure
      have hvsv1_p : 0 < svBaseVar x (toReal v1) := by
        unfold svBaseVar svTotVar at hv1x_p ⊢; linarith
      have h1 : a.v.val + (toReal v1 - v) - a.v.val * a.η.val =
          svBaseVar x (toReal v1) * (1 - svAmp x / svBaseVar x (toReal v1)) := by
        rw [hasv_eq, hav_eq]; field_simp [hvsv1_p.ne']; unfold svBaseVar svTotVar; ring
      have h2 : a.v.val + (toReal v1 - v) + a.v.val * a.η.val =
          svBaseVar x (toReal v1) * (1 + svAmp x / svBaseVar x (toReal v1)) := by
        rw [hasv_eq, hav_eq]; field_simp [hvsv1_p.ne']; unfold svBaseVar svTotVar; ring
      rw [h1, h2]
    have hconv_le := supPricingError_conv_le (svMeasure_isMartingaleLaw a.v.val a.η.val)
      (logVar a.law).toNNReal (toReal v1 - v).toNNReal
    change supPricingError (fun S K => bsCall S K ((logVar a.law).toNNReal + (toReal v1 - v).toNNReal))
      (a.law ∗ bsMeasure (toReal v1 - v).toNNReal) ≤ _ at hconv_le
    rw [hV1_eq, ha_conv] at hconv_le
    have ht1_pos : 0 < toReal t1 := by rw [← toReal_zero]; exact toReal_lt ht1p
    have hs1_bd : |s1| ≤ 1 := by dsimp [s1]; split_ifs <;> norm_num
    have hbmp := bump_lower_bound_martingale
      (svMeasure_isMartingaleLaw (svBaseVar x (toReal v1)) (svAmp x / svBaseVar x (toReal v1)))
      (svTotVar x (toReal v1)).toNNReal (z := toReal z1) ht1_pos s1 hs1_bd
    have hvsv1_p : 0 < svBaseVar x (toReal v1) := by
      unfold svBaseVar svTotVar at hv1x_p ⊢; linarith
    have hη1_le : svAmp x / svBaseVar x (toReal v1) ≤ 1 := by
      rw [div_le_one hvsv1_p]; unfold svBaseVar svTotVar at hv1x_p ⊢; linarith
    have hη1_ge : -1 ≤ svAmp x / svBaseVar x (toReal v1) := by
      have : 0 ≤ svAmp x / svBaseVar x (toReal v1) := div_nonneg hax_p.le hvsv1_p.le
      linarith
    rw [integral_bump_svMeasure ht1_pos hvsv1_p.le hη1_ge hη1_le,
        integral_bump_bsMeasure ht1_pos (by unfold svTotVar; positivity)] at hbmp
    have e1 : svBaseVar x (toReal v1) * (1 - svAmp x / svBaseVar x (toReal v1)) =
        svBaseVar x (toReal v1) - svAmp x := by field_simp [hvsv1_p.ne']
    have e2 : svBaseVar x (toReal v1) * (1 + svAmp x / svBaseVar x (toReal v1)) =
        svBaseVar x (toReal v1) + svAmp x := by field_simp [hvsv1_p.ne']
    rw [e1, e2] at hbmp
    exact hbmp.trans hconv_le
  have hlb_b : g2f x ≤ supPricingError (fun S K => bsCall S K (logVar b.law).toNNReal) b.law := by
    have hV1_eq : (logVar b.law).toNNReal + (toReal v1 - v).toNNReal =
        (svTotVar x (toReal v1)).toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add]
      have hVb_nn : 0 ≤ svTotVar x v := by unfold svTotVar; positivity
      have hV1_nn : 0 ≤ svTotVar x (toReal v1) := by unfold svTotVar; positivity
      rw [hV_b, Real.coe_toNNReal _ hVb_nn, Real.coe_toNNReal _ hhi_nn,
        Real.coe_toNNReal _ hV1_nn]; unfold svTotVar; ring
    have hb_conv : b.law ∗ bsMeasure (toReal v1 - v).toNNReal =
        multiScaleMeasure (toReal v1) (svSpread x / toReal v1) (-x) := by
      have hv_p : 0 < v := by linarith [b.v.2.1]
      have hη_eq : b.η.val = svSpread x / v := by
        rw [← hu_eq]; field_simp [hv_p.ne']
      have hJ_eq : b.J.val = -x := by dsimp [x]; ring
      unfold MultiParams.law
      rw [hη_eq, hJ_eq]
      have hc := multiScaleMeasure_add_var (v := v) (u := svSpread x) (J := -x) (h := toReal v1 - v)
        hv_p (by linarith) (by linarith) hhi_nn
      simpa [add_sub_cancel] using hc
    have hconv_le := supPricingError_conv_le (market_martingale (Or.inr (Or.inr ⟨b.v, b.η, b.J,
      b.v.2.1, b.v.2.2, b.η.2.1, b.η.2.2, b.J.2.1, b.J.2.2, rfl⟩)))
      (logVar b.law).toNNReal (toReal v1 - v).toNNReal
    change supPricingError (fun S K => bsCall S K ((logVar b.law).toNNReal + (toReal v1 - v).toNNReal))
      (b.law ∗ bsMeasure (toReal v1 - v).toNNReal) ≤ _ at hconv_le
    rw [hV1_eq, hb_conv] at hconv_le
    have ht2_pos : 0 < toReal t2 := by rw [← toReal_zero]; exact toReal_lt ht2p
    have hs2_bd : |s2| ≤ 1 := by dsimp [s2]; split_ifs <;> norm_num
    have hbmp := bump_lower_bound_martingale
      (multiScaleMeasure_isMartingaleLaw' (u := svSpread x) (J := -x) hv1_pos (by linarith) (by linarith))
      (svTotVar x (toReal v1)).toNNReal (z := toReal z2) ht2_pos s2 hs2_bd
    have hη2_le : svSpread x / toReal v1 ≤ 2 := by
      rw [div_le_iff₀ hv1_pos]; linarith
    have hη2_ge : 0 ≤ svSpread x / toReal v1 := div_nonneg hux_p.le hv1_pos.le
    -- Evaluate integral_bump on multiScaleMeasure
    have hint_ms :
        ∫ w, Real.exp (-(w - toReal z2) ^ 2 / (2 * (toReal t2) ^ 2)) ∂
          multiScaleMeasure (toReal v1) (svSpread x / toReal v1) (-x) =
        (1 / 2 : ℝ) * gaussBump (toReal z2) (toReal t2)
          (multiScaleDrift (toReal v1) (svSpread x / toReal v1) (-x)) (toReal v1) +
        (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2)
          (multiScaleDrift (toReal v1) (svSpread x / toReal v1) (-x) + (-x)) (toReal v1 + svSpread x) +
        (1 / 4 : ℝ) * gaussBump (toReal z2) (toReal t2)
          (multiScaleDrift (toReal v1) (svSpread x / toReal v1) (-x) - (-x) / 2) (toReal v1 - svSpread x / 2) := by
      unfold multiScaleMeasure
      have e1 : toReal v1 * (1 + svSpread x / toReal v1) = toReal v1 + svSpread x := by field_simp [hv1_pos.ne']
      have e2 : toReal v1 * (1 - svSpread x / toReal v1 / 2) = toReal v1 - svSpread x / 2 := by field_simp [hv1_pos.ne']
      rw [e1, e2, integral_add3_smul (by norm_num) (by norm_num) (by norm_num)
        (integrable_bump_gaussianReal _ _ _ _) (integrable_bump_gaussianReal _ _ _ _)
        (integrable_bump_gaussianReal _ _ _ _),
        integral_bump_gaussianReal ht2_pos hv1_pos.le,
        integral_bump_gaussianReal ht2_pos (by linarith),
        integral_bump_gaussianReal ht2_pos (by linarith)]
    rw [hint_ms, integral_bump_bsMeasure ht2_pos (by unfold svTotVar; positivity)] at hbmp
    exact hbmp.trans hconv_le
  -- Step B: 1D `Jet2` soundness on `Dom` for `g1f + g2f`!
  have hxJS : SoundEx (Jet2.var xI) id Dom := SoundEx.var
  have huJS : SoundEx uJ svSpread Dom := svSpreadJet_sound huJ hxJS
  have haJS : SoundEx asvJ svAmp Dom := svAmpJet_sound haJ hxJS huJS
  have ⟨_, hvsv0JS⟩ := svVVsvJet_sound hxJS (SoundEx.const (mem_pt v0)) huJS haJS
  have ⟨hV1JS, hvsv1JS⟩ := svVVsvJet_sound hxJS (SoundEx.const (mem_pt v1)) huJS haJS
  have ⟨_, hsv0WfsS⟩ := svLawJet_sound hsv0J hvsv0JS haJS
  have ⟨_, hms0WfsS⟩ := msLawJet_sound (fun _ _ => hv0_pos) hms0J hxJS (SoundEx.const (mem_pt v0)) huJS
  have ⟨hsv1JS, _⟩ := svLawJet_sound hsv1J hvsv1JS haJS
  have ⟨hms1JS, _⟩ := msLawJet_sound (fun _ _ => hv1_pos) hms1J hxJS (SoundEx.const (mem_pt v1)) huJS
  have hjb1S : SoundEx jb1 g1f Dom := by
    convert jetBumpSigned_sound hjb1 hsv1JS hV1JS using 1
    ext y; dsimp only [g1f, s1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hjb2S : SoundEx jb2 g2f Dom := by
    convert jetBumpSigned_sound hjb2 hms1JS hV1JS using 1
    ext y; dsimp only [g2f, s2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc, id_eq]
  obtain ⟨g1', g1'', hg1d⟩ := hjb1S.deriv2_bound
  obtain ⟨g2', g2'', hg2d⟩ := hjb2S.deriv2_bound
  set Mlb_I := jb1.d2.iabs.add jb2.d2.iabs
  have hg_lerp := lerp_error_1d hx01_R hx_mem
    (f := fun y => g1f y + g2f y) (f' := fun y => g1' y + g2' y) (f'' := fun y => g1'' y + g2'' y)
    (M := toReal Mlb_I.hi)
    (fun z hz => (hg1d z hz).1.add (hg2d z hz).1)
    (fun z hz => (hg1d z hz).2.1.add (hg2d z hz).2.1)
    (fun z hz => by
      have h1 := (hg1d z ⟨hz.1.le, hz.2.le⟩).2.2
      have h2 := (hg2d z ⟨hz.1.le, hz.2.le⟩).2.2
      calc |g1'' z + g2'' z| ≤ |g1'' z| + |g2'' z| := abs_add_le _ _
        _ ≤ toReal jb1.d2.iabs.hi + toReal jb2.d2.iabs.hi := add_le_add h1 h2
        _ = toReal Mlb_I.hi := by simp [Mlb_I, Ival.add, toReal_add])
  -- Step C: Uniform-in-`K'` bound at `v0`:
  -- `∀ K' > 0, |C_sv0(K') - C_ms0(K')| ≤ (3/4) * (g1f x + g2f x)`
  have hB_unif : ∀ K' : ℝ, 0 < K' →
      |callPrice (svMeasure (svBaseVar x (toReal v0)) (svAmp x / svBaseVar x (toReal v0))) 1 K' -
       callPrice (multiScaleMeasure (toReal v0) (svSpread x / toReal v0) (-x)) 1 K'| ≤
      (3 / 4 : ℝ) * (g1f x + g2f x) := by
    intro K' hK'
    let fK : ℝ → ℝ := fun y =>
      callPrice (svMeasure (svBaseVar y (toReal v0)) (svAmp y / svBaseVar y (toReal v0))) 1 K' -
      callPrice (multiScaleMeasure (toReal v0) (svSpread y / toReal v0) (-y)) 1 K'
    let e1 : ℝ → ℝ := fun _ => Real.exp (toReal v0 / 2)
    let e2 : ℝ → ℝ := fun y => Real.exp (-y + (toReal v0 + svSpread y) / 2)
    let e3 : ℝ → ℝ := fun y => Real.exp (y / 2 + (toReal v0 - svSpread y / 2) / 2)
    let Sms : ℝ → ℝ := fun y => (1 / 2 : ℝ) * e1 y + (1 / 4 : ℝ) * e2 y + (1 / 4 : ℝ) * e3 y
    let wfsR : List (ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) :=
      [(1, fun _ => 1 / 2, fun _ => 1, fun y => Real.sqrt (svBaseVar y (toReal v0) - svAmp y)),
       (1, fun _ => 1 / 2, fun _ => 1, fun y => Real.sqrt (svBaseVar y (toReal v0) + svAmp y)),
       (-1, fun _ => 1 / 2, fun y => e1 y / Sms y, fun _ => Real.sqrt (toReal v0)),
       (-1, fun _ => 1 / 4, fun y => e2 y / Sms y, fun y => Real.sqrt (toReal v0 + svSpread y)),
       (-1, fun _ => 1 / 4, fun y => e3 y / Sms y, fun y => Real.sqrt (toReal v0 - svSpread y / 2))]
    have hfK_eq : ∀ y ∈ Dom, fK y =
        (wfsR.map fun w => w.1 * (w.2.1 y * gCall (w.2.2.1 y) (w.2.2.2 y) K')).sum := by
      intro y hy
      obtain ⟨huy, hay, hv3y, hv1y⟩ := hdom_pos y hy
      have hvsv0y : 0 < svBaseVar y (toReal v0) := by linarith
      dsimp only [fK, wfsR]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [callPrice_svMeasure_eq_gCall hv1y (by linarith) hvsv0y,
          callPrice_multiScaleMeasure_eq_gCall hv0_pos (by linarith) hv3y]
      dsimp only [e1, e2, e3, Sms]; ring
    obtain ⟨d1, d2, hd⟩ := jetCallCurv_sound hK' hMub (forall₂_append hsv0WfsS hms0WfsS)
    let gK : ℝ → ℝ := fun y =>
      (wfsR.map fun w => w.1 * (w.2.1 y * gCall (w.2.2.1 y) (w.2.2.2 y) K')).sum
    have hf_lerp := lerp_error_1d hx01_R hx_mem
      (f := gK) (f' := d1) (f'' := d2) (M := toReal Mub.hi)
      (fun z hz => (hd z hz).1)
      (fun z hz => (hd z hz).2.1)
      (fun z hz => (hd z ⟨hz.1.le, hz.2.le⟩).2.2)
    set lam := if toReal x0 = toReal x1 then (0 : ℝ) else
      (x - toReal x0) / (toReal x1 - toReal x0)
    have hlam0 : 0 ≤ lam := by
      dsimp [lam]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hx_mem.1) (sub_nonneg.mpr hx01_R)
    have hlam1 : lam ≤ 1 := by
      dsimp [lam]; split_ifs with h
      · exact zero_le_one
      · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne hx01_R h))]; linarith [hx_mem.2]
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    have hgx0 : gK (toReal x0) = fK (toReal x0) := (hfK_eq _ ⟨le_rfl, hx01_R⟩).symm
    have hgx1 : gK (toReal x1) = fK (toReal x1) := (hfK_eq _ ⟨hx01_R, le_rfl⟩).symm
    have hgx : gK x = fK x := (hfK_eq x hx_mem).symm
    have hf_abs : |fK x| ≤ (1 - lam) * |fK (toReal x0)| + lam * |fK (toReal x1)| +
        (toReal x1 - toReal x0) ^ 2 / 8 * toReal Mub.hi := by
      rw [← hgx]
      have h1 : |gK x| - |(1 - lam) * gK (toReal x0) + lam * gK (toReal x1)| ≤
          |gK x - ((1 - lam) * gK (toReal x0) + lam * gK (toReal x1))| :=
        abs_sub_abs_le_abs_sub _ _
      have h2 : |(1 - lam) * gK (toReal x0) + lam * gK (toReal x1)| ≤
          (1 - lam) * |gK (toReal x0)| + lam * |gK (toReal x1)| := by
        calc |(1 - lam) * gK (toReal x0) + lam * gK (toReal x1)|
            ≤ |(1 - lam) * gK (toReal x0)| + |lam * gK (toReal x1)| := abs_add_le _ _
          _ = (1 - lam) * |gK (toReal x0)| + lam * |gK (toReal x1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1lam, abs_of_nonneg hlam0]
      rw [hgx0, hgx1] at h1 h2 hf_lerp
      linarith [hf_lerp]
    have hg_low : (1 - lam) * (g1f (toReal x0) + g2f (toReal x0)) +
        lam * (g1f (toReal x1) + g2f (toReal x1)) -
        (toReal x1 - toReal x0) ^ 2 / 8 * toReal Mlb_I.hi ≤ g1f x + g2f x := by
      have h1 := (abs_le.mp hg_lerp).1
      linarith
    obtain ⟨hu0, ha0, hv30, hv10⟩ := hdom_pos (toReal x0) ⟨le_rfl, hx01_R⟩
    obtain ⟨hu1, ha1, hv31, hv11⟩ := hdom_pos (toReal x1) ⟨hx01_R, le_rfl⟩
    have hc0 := checkSVCorner_sound hv0_pos hv01_R hu0 ha0 hv30 hv10 hm0 hK'
    have hc1 := checkSVCorner_sound hv0_pos hv01_R hu1 ha1 hv31 hv11 hm1 hK'
    have hm0_ge : toReal (min m0 m1) ≤ toReal m0 := toReal_mono (min_le_left _ _)
    have hm1_ge : toReal (min m0 m1) ≤ toReal m1 := toReal_mono (min_le_right _ _)
    have hcomb : toReal (min m0 m1) ≤
        (1 - lam) * ((3 / 4 : ℝ) * (g1f (toReal x0) + g2f (toReal x0)) - |fK (toReal x0)|) +
        lam * ((3 / 4 : ℝ) * (g1f (toReal x1) + g2f (toReal x1)) - |fK (toReal x1)|) := by
      calc toReal (min m0 m1) = (1 - lam) * toReal (min m0 m1) + lam * toReal (min m0 m1) := by ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (hm0_ge.trans hc0) h1lam)
          (mul_le_mul_of_nonneg_left (hm1_ge.trans hc1) hlam0)
    -- Show `(x1 - x0)^2 / 8 * (Mub.hi + 3/4 * Mlb.hi) ≤ toReal rem.hi ≤ toReal (min m0 m1)`!
    have hdx_mem : (Ival.mk (x1 - x0) (x1 - x0)).mem (toReal x1 - toReal x0) := by
      rw [← toReal_sub]; exact mem_pt (x1 - x0)
    have hdx2_mem : ((Ival.mk (x1 - x0) (x1 - x0)).sq.divInt 8).mem
        ((toReal x1 - toReal x0) ^ 2 / 8) := by
      simpa using Ival.divInt_mem (d := 8) (by decide) (Ival.sq_mem hdx_mem)
    have hMub_nn : 0 ≤ toReal Mub.hi := by
      have := (hd x hx_mem).2.2; exact (abs_nonneg _).trans this
    have hMlb_nn : 0 ≤ toReal Mlb_I.hi := by
      have := (hg1d x hx_mem).2.2; have := (hg2d x hx_mem).2.2
      simp only [Mlb_I, Ival.add, fastAdd_eq, toReal_add]; linarith [abs_nonneg (g1'' x), abs_nonneg (g2'' x)]
    have hrem_le : (toReal x1 - toReal x0) ^ 2 / 8 *
        (toReal Mub.hi + (3 / 4 : ℝ) * toReal Mlb_I.hi) ≤ toReal (min m0 m1) := by
      have h1 : ((toReal x1 - toReal x0) ^ 2 / 8) ≤ toReal ((Ival.mk (x1 - x0) (x1 - x0)).sq.divInt 8).hi :=
        hdx2_mem.2
      have h2 : (3 / 4 : ℝ) ≤ toReal I_THREE_QUARTERS.hi := I_THREE_QUARTERS_mem.2
      have h3 : (3 / 4 : ℝ) * toReal Mlb_I.hi ≤ toReal (I_THREE_QUARTERS.mul Mlb_I).hi := by
        calc (3 / 4 : ℝ) * toReal Mlb_I.hi
            ≤ toReal I_THREE_QUARTERS.hi * toReal Mlb_I.hi :=
              mul_le_mul_of_nonneg_right h2 hMlb_nn
          _ ≤ toReal (mulHi I_THREE_QUARTERS.hi Mlb_I.hi) := toReal_mulHi _ _
          _ ≤ toReal (I_THREE_QUARTERS.mul Mlb_I).hi := by
              apply toReal_mono
              exact Ival.mulHi_hi_le_mul_hi (nonneg_of_toReal_nonneg (by linarith [h2]))
                (nonneg_of_toReal_nonneg hMlb_nn)
      have h4 : toReal Mub.hi + (3 / 4 : ℝ) * toReal Mlb_I.hi ≤
          toReal (Mub.add (I_THREE_QUARTERS.mul Mlb_I)).hi := by
        simp only [Ival.add, fastAdd_eq, toReal_add]; linarith
      have h5 : (toReal x1 - toReal x0) ^ 2 / 8 * (toReal Mub.hi + (3 / 4 : ℝ) * toReal Mlb_I.hi) ≤
          toReal (((Ival.mk (x1 - x0) (x1 - x0)).sq.divInt 8).mul
            (Mub.add (I_THREE_QUARTERS.mul Mlb_I))).hi := by
        calc (toReal x1 - toReal x0) ^ 2 / 8 * (toReal Mub.hi + (3 / 4 : ℝ) * toReal Mlb_I.hi)
            ≤ toReal ((Ival.mk (x1 - x0) (x1 - x0)).sq.divInt 8).hi *
                toReal (Mub.add (I_THREE_QUARTERS.mul Mlb_I)).hi :=
              mul_le_mul h1 h4 (by linarith) (le_trans (by positivity) h1)
          _ ≤ toReal (mulHi ((Ival.mk (x1 - x0) (x1 - x0)).sq.divInt 8).hi
                (Mub.add (I_THREE_QUARTERS.mul Mlb_I)).hi) := toReal_mulHi _ _
          _ ≤ toReal (((Ival.mk (x1 - x0) (x1 - x0)).sq.divInt 8).mul
                (Mub.add (I_THREE_QUARTERS.mul Mlb_I))).hi := by
              apply toReal_mono
              exact Ival.mulHi_hi_le_mul_hi (nonneg_of_toReal_nonneg (le_trans (by positivity) h1))
                (nonneg_of_toReal_nonneg (by linarith))
      exact h5.trans (toReal_mono hchk)
    linarith
  -- Step D: Convolve `v0` -> `v` and conclude `compatible a.law b.law`!
  intro K hK
  have ha_eq : a.law = svMeasure (svBaseVar x (toReal v0)) (svAmp x / svBaseVar x (toReal v0)) ∗
      bsMeasure (v - toReal v0).toNNReal := by
    have hvsv0_p : 0 < svBaseVar x (toReal v0) := by linarith
    have hη0_le : svAmp x / svBaseVar x (toReal v0) ≤ 1 := by
      rw [div_le_one hvsv0_p]; linarith
    have hc := svMeasure_add_var (v := svBaseVar x (toReal v0))
      (η := svAmp x / svBaseVar x (toReal v0)) (h := v - toReal v0)
      hvsv0_p.le (div_nonneg hax_p.le hvsv0_p.le) hη0_le hlo_nn
    rw [hc]; unfold VolatilityParams.law svMeasure
    have h1 : svBaseVar x (toReal v0) + (v - toReal v0) -
        svBaseVar x (toReal v0) * (svAmp x / svBaseVar x (toReal v0)) =
        a.v.val * (1 - a.η.val) := by
      rw [mul_sub, mul_one, hasv_eq, hav_eq]; field_simp [hvsv0_p.ne']; unfold svBaseVar svTotVar; ring
    have h2 : svBaseVar x (toReal v0) + (v - toReal v0) +
        svBaseVar x (toReal v0) * (svAmp x / svBaseVar x (toReal v0)) =
        a.v.val * (1 + a.η.val) := by
      rw [mul_add, mul_one, hasv_eq, hav_eq]; field_simp [hvsv0_p.ne']; unfold svBaseVar svTotVar; ring
    rw [h1, h2]
  have hb_eq : b.law = multiScaleMeasure (toReal v0) (svSpread x / toReal v0) (-x) ∗
      bsMeasure (v - toReal v0).toNNReal := by
    have hc := multiScaleMeasure_add_var (v := toReal v0) (u := svSpread x) (J := -x)
      (h := v - toReal v0) hv0_pos hv3x_p.le (by linarith) hlo_nn
    have hv_p : 0 < v := by linarith [b.v.2.1]
    have hη_eq : b.η.val = svSpread x / v := by rw [← hu_eq]; field_simp [hv_p.ne']
    have hJ_eq : b.J.val = -x := by dsimp [x]; ring
    have hvv : toReal v0 + (v - toReal v0) = v := by ring
    unfold MultiParams.law
    rw [hη_eq, hJ_eq, hc, hvv]
  have hdiff_le : |callPrice a.law 1 K - callPrice b.law 1 K| ≤ (3 / 4 : ℝ) * (g1f x + g2f x) := by
    rw [ha_eq, hb_eq]
    exact sup_diff_conv_bsMeasure_le
      (svMeasure_isMartingaleLaw _ _)
      (multiScaleMeasure_isMartingaleLaw' (u := svSpread x) (J := -x) hv0_pos (by linarith) hv3x_p.le)
      (v - toReal v0).toNNReal hB_unif hK
  unfold radius
  linarith [hdiff_le, hlb_a, hlb_b]

/-- Structural induction proving soundness of the entire `SVTree`. -/
theorem checkSVTree_sound :
    ∀ (tr : SVTree) {x0 x1 v0 v1 : Int} {a : VolatilityParams} {b : MultiParams},
      signature a.law = signature b.law →
      (Ival.mk x0 x1).mem (-b.J.val) → (Ival.mk v0 v1).mem b.v.val →
      checkSVTree tr x0 x1 v0 v1 = true →
      compatible a.law b.law
  | .exclude, _, _, _, _, _, _, hsig, hx, hv, hchk =>
      False.elim (checkSVExclude_sound hsig hx hv hchk)
  | .accept _ _ _ _ _ _ _ _, _, _, _, _, _, _, hsig, hx, hv, hchk =>
      checkSVAccept_sound hsig hx hv hchk
  | .splitX xm lo hi, x0, x1, v0, v1, a, b, hsig, hx, hv, hchk => by
      simp only [checkSVTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases le_total (-b.J.val) (toReal xm) with hle | hge
      · exact checkSVTree_sound lo (x0 := x0) (x1 := xm) hsig ⟨hx.1, hle⟩ hv hchk.1.2
      · exact checkSVTree_sound hi (x0 := xm) (x1 := x1) hsig ⟨hge, hx.2⟩ hv hchk.2
  | .splitV vm lo hi, x0, x1, v0, v1, a, b, hsig, hx, hv, hchk => by
      simp only [checkSVTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases le_total b.v.val (toReal vm) with hle | hge
      · exact checkSVTree_sound lo (v0 := v0) (v1 := vm) hsig hx ⟨hv.1, hle⟩ hchk.1.2
      · exact checkSVTree_sound hi (v0 := vm) (v1 := v1) hsig hx ⟨hge, hv.2⟩ hchk.2

/-- Master SV-MS bridge theorem: any verified `SVTree` on `[X0_SV, X1_SV] × [V0_SV, V1_SV]`
closes `sv_ms_compatible` globally! -/
def X0_SV : Int := fdiv (1 * SCALE) 10
def X1_SV : Int := cdiv (1 * SCALE) 2
def V0_SV : Int := fdiv (1 * SCALE) 25
def V1_SV : Int := SCALE

theorem sv_ms_compatible_of_tree (tr : SVTree)
    (hok : checkSVTree tr X0_SV X1_SV V0_SV V1_SV = true) :
    ∀ (a : VolatilityParams) (b : MultiParams),
      signature a.law = signature b.law → compatible a.law b.law := by
  intro a b hsig
  obtain ⟨hx0, hx1, hv0, hv1, _, _, _, _, _⟩ := sv_overlap_eqs hsig
  have hx : (Ival.mk X0_SV X1_SV).mem (-b.J.val) := by
    have hlo : toReal X0_SV ≤ 1 / 10 := by
      simpa [X0_SV, Ival.ofRat] using (Ival.ofRat_mem (p := 1) (q := 10) (by decide)).1
    have hhi : (1 / 2 : ℝ) ≤ toReal X1_SV := by
      simpa [X1_SV, Ival.ofRat] using (Ival.ofRat_mem (p := 1) (q := 2) (by decide)).2
    exact ⟨hlo.trans hx0, hx1.trans hhi⟩
  have hv : (Ival.mk V0_SV V1_SV).mem b.v.val := by
    have hlo : toReal V0_SV ≤ 1 / 25 := by
      simpa [V0_SV, Ival.ofRat] using (Ival.ofRat_mem (p := 1) (q := 25) (by decide)).1
    have hhi : (1 : ℝ) ≤ toReal V1_SV := by rw [V1_SV, toReal_scale]
    exact ⟨hlo.trans hv0, hv1.trans hhi⟩
  exact checkSVTree_sound tr hsig hx hv hok

end FourMomentOptionPricing.SVCore
