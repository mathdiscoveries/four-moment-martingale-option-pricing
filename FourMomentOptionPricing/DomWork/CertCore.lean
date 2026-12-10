/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.IntervalJet
public import FourMomentOptionPricing.DomWork.BumpWitness
public import FourMomentOptionPricing.DomWork.CallCurvature
public import FourMomentOptionPricing.DomWork.HermiteBound
public import FourMomentOptionPricing.MarketLaws

@[expose] public section

/-!
# Shared Verified Interval/Jet Core for SV-MS and Jump-MS Certificates

Connects `IntervalJet` (`Ival`, `Jet2`) directly to the three analytic engines:
1. `ivalHermiteUB` + `ivalHermiteUB_sound` -> `HermiteBound.sup_call_diff_le_hermite`
2. `ivalBumpSigned`, `jetBumpSigned` + soundness -> `BumpWitness.bump_lower_bound_martingale`
3. `jetCallCurv` + `jetCallCurv_sound` -> `CallCurvature.gCall_comp_deriv2`
4. Shared `multiScaleMeasure` / `svMeasure` / `jumpMeasure` martingale, variance-contraction,
   and `callPrice` sum lemmas.

Every partial operation returns `Option` so invalid intermediate domains propagate automatically
and `some res` guarantees all mathematical side conditions hold.
-/

open MeasureTheory ProbabilityTheory Set

namespace FourMomentOptionPricing.CertCore

open FourMomentOptionPricing.IntervalJet
open FourMomentOptionPricing.BumpWitness
open FourMomentOptionPricing.CallCurvature
open FourMomentOptionPricing.HermiteBound

/-! ### 1. Exact Constants and Option-Safe `Ival` & `Jet2` Combinators -/

def I_HALF : Ival := ⟨Int.ofNat 2251799813685248, Int.ofNat 2251799813685248⟩
def I_QUARTER : Ival := ⟨Int.ofNat 1125899906842624, Int.ofNat 1125899906842624⟩
def I_FIFTH : Ival := ⟨Int.ofNat 900719925474099, Int.ofNat 900719925474100⟩
def I_FOUR_FIFTHS : Ival := ⟨Int.ofNat 3602879701896396, Int.ofNat 3602879701896397⟩
def I_THREE_QUARTERS : Ival := ⟨Int.ofNat 3377699720527872, Int.ofNat 3377699720527872⟩
def I_TWENTIETH : Ival := ⟨Int.ofNat 225179981368524, Int.ofNat 225179981368525⟩
def I_TENTH : Ival := ⟨Int.ofNat 450359962737049, Int.ofNat 450359962737050⟩
def I_TWENTY_FIFTH : Ival := ⟨Int.ofNat 180143985094819, Int.ofNat 180143985094820⟩
def I_TWO_FIFTHS : Ival := ⟨Int.ofNat 1801439850948198, Int.ofNat 1801439850948199⟩
def I_THREE_TENTHS : Ival := ⟨Int.ofNat 1351079888211148, Int.ofNat 1351079888211149⟩

lemma I_HALF_mem : I_HALF.mem (1 / 2 : ℝ) := by rw [show I_HALF = Ival.ofRat 1 2 by decide]; simpa using Ival.ofRat_mem (p := 1) (q := 2) (by decide)
lemma I_QUARTER_mem : I_QUARTER.mem (1 / 4 : ℝ) := by rw [show I_QUARTER = Ival.ofRat 1 4 by decide]; simpa using Ival.ofRat_mem (p := 1) (q := 4) (by decide)
lemma I_FIFTH_mem : I_FIFTH.mem (1 / 5 : ℝ) := by rw [show I_FIFTH = Ival.ofRat 1 5 by decide]; simpa using Ival.ofRat_mem (p := 1) (q := 5) (by decide)
lemma I_FOUR_FIFTHS_mem : I_FOUR_FIFTHS.mem (4 / 5 : ℝ) := by rw [show I_FOUR_FIFTHS = Ival.ofRat 4 5 by decide]; simpa using Ival.ofRat_mem (p := 4) (q := 5) (by decide)
lemma I_THREE_QUARTERS_mem : I_THREE_QUARTERS.mem (3 / 4 : ℝ) := by rw [show I_THREE_QUARTERS = Ival.ofRat 3 4 by decide]; simpa using Ival.ofRat_mem (p := 3) (q := 4) (by decide)
lemma I_TWENTIETH_mem : I_TWENTIETH.mem (1 / 20 : ℝ) := by rw [show I_TWENTIETH = Ival.ofRat 1 20 by decide]; simpa using Ival.ofRat_mem (p := 1) (q := 20) (by decide)
lemma I_TENTH_mem : I_TENTH.mem (1 / 10 : ℝ) := by rw [show I_TENTH = Ival.ofRat 1 10 by decide]; simpa using Ival.ofRat_mem (p := 1) (q := 10) (by decide)
lemma I_TWENTY_FIFTH_mem : I_TWENTY_FIFTH.mem (1 / 25 : ℝ) := by rw [show I_TWENTY_FIFTH = Ival.ofRat 1 25 by decide]; simpa using Ival.ofRat_mem (p := 1) (q := 25) (by decide)
lemma I_TWO_FIFTHS_mem : I_TWO_FIFTHS.mem (2 / 5 : ℝ) := by rw [show I_TWO_FIFTHS = Ival.ofRat 2 5 by decide]; simpa using Ival.ofRat_mem (p := 2) (q := 5) (by decide)
lemma I_THREE_TENTHS_mem : I_THREE_TENTHS.mem (3 / 10 : ℝ) := by rw [show I_THREE_TENTHS = Ival.ofRat 3 10 by decide]; simpa using Ival.ofRat_mem (p := 3) (q := 10) (by decide)

def sinv (I : Ival) : Option Ival :=
  if (fastBle 1 I.lo && fastBle I.lo I.hi) || (fastBle I.lo I.hi && fastBle I.hi (-1)) then
    some I.inv
  else none

def sdiv (I J : Ival) : Option Ival :=
  match sinv J with
  | some jv => some (I.mul jv)
  | none => none

def ssqrtPos (I : Ival) : Option Ival :=
  if fastBle 1 I.lo && fastBle I.lo I.hi then
    let s := I.isqrt
    if fastBle 1 s.lo && fastBle s.lo s.hi then some s else none
  else none

def ssqrtNN (I : Ival) : Option Ival :=
  if fastBle 0 I.lo && fastBle I.lo I.hi then
    let s := I.isqrt
    if fastBle s.lo s.hi then some s else none
  else none

def sexp (I : Ival) : Option Ival :=
  if fastBle I.lo I.hi && fastBle I.hi POS64_SCALE then some I.iexp else none

def slog (I : Ival) : Option Ival :=
  if fastBle 1 I.lo && fastBle I.lo I.hi then
    let l := I.ilog
    if fastBle l.lo l.hi then some l else none
  else none

lemma sinv_sound {I R : Ival} {x : ℝ} (h : sinv I = some R) (hx : I.mem x) :
    R.mem x⁻¹ ∧ (0 < I.lo ∨ I.hi < 0) := by
  simp only [sinv] at h
  split_ifs at h with hd
  cases h
  simp only [Bool.or_eq_true, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hd
  have hpos : 0 < I.lo ∨ I.hi < 0 := hd.imp (fun a => by omega) (fun a => by omega)
  exact ⟨Ival.inv_mem hx hpos, hpos⟩

lemma sdiv_sound {I J R : Ival} {x y : ℝ} (h : sdiv I J = some R) (hx : I.mem x) (hy : J.mem y) :
    R.mem (x / y) := by
  unfold sdiv at h
  cases hj : sinv J with
  | none => simp [hj] at h
  | some jv =>
    simp [hj] at h; subst h
    rw [div_eq_mul_inv]
    exact Ival.mul_mem hx (sinv_sound hj hy).1

lemma ssqrtPos_sound {I R : Ival} {x : ℝ} (h : ssqrtPos I = some R) (hx : I.mem x) :
    R.mem (Real.sqrt x) ∧ 0 < I.lo ∧ 0 < R.lo ∧ R.lo ≤ R.hi := by
  simp only [ssqrtPos] at h
  split_ifs at h with h1 h2
  cases h
  simp only [Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at h1 h2
  exact ⟨Ival.isqrt_mem hx h2.2, by omega, by omega, h2.2⟩

lemma ssqrtNN_sound {I R : Ival} {x : ℝ} (h : ssqrtNN I = some R) (hx : I.mem x) :
    R.mem (Real.sqrt x) := by
  simp only [ssqrtNN] at h
  split_ifs at h with h1 h2
  cases h
  simp only [Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at h1 h2
  exact Ival.isqrt_mem hx h2

lemma sexp_sound {I R : Ival} {x : ℝ} (h : sexp I = some R) (hx : I.mem x) :
    R.mem (Real.exp x) ∧ I.hi ≤ 64 * SCALE := by
  simp only [sexp] at h
  split_ifs at h with h1
  cases h
  have hp64 : POS64_SCALE = 64 * SCALE := rfl
  simp only [Bool.and_eq_true, fastBle_eq, decide_eq_true_eq, hp64] at h1
  exact ⟨Ival.iexp_mem hx h1.2, h1.2⟩

lemma slog_sound {I R : Ival} {x : ℝ} (h : slog I = some R) (hx : I.mem x) :
    R.mem (Real.log x) ∧ 0 < I.lo := by
  simp only [slog] at h
  split_ifs at h with h1 h2
  cases h
  simp only [Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at h1 h2
  exact ⟨Ival.ilog_mem hx h2, by omega⟩

lemma mem_pos_of_lo_pos {I : Ival} {x : ℝ} (hx : I.mem x) (h : 0 < I.lo) : 0 < x :=
  lt_of_lt_of_le (by rw [← toReal_zero]; exact toReal_lt h) hx.1

lemma mem_nonneg_of_lo_nonneg {I : Ival} {x : ℝ} (hx : I.mem x) (h : 0 ≤ I.lo) : 0 ≤ x :=
  (by rw [← toReal_zero]; exact toReal_mono h : (0 : ℝ) ≤ toReal I.lo).trans hx.1

lemma mem_pt (a : Int) : (Ival.mk a a).mem (toReal a) := ⟨le_rfl, le_rfl⟩

/-! ### 2. `Jet2.SoundEx` and Option-Safe `Jet2` Combinators -/

def SoundEx (J : Jet2) (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ f' f'' : ℝ → ℝ, J.Sound f f' f'' S

def jsmul (n : Int) (A : Jet2) : Jet2 :=
  ⟨Ival.smulInt n A.v, Ival.smulInt n A.d1, Ival.smulInt n A.d2⟩

def jdivInt (A : Jet2) (d : Int) : Jet2 :=
  ⟨Ival.divInt A.v d, Ival.divInt A.d1 d, Ival.divInt A.d2 d⟩

def jinv (A : Jet2) : Option Jet2 :=
  if (fastBle 1 A.v.lo && fastBle A.v.lo A.v.hi) || (fastBle A.v.lo A.v.hi && fastBle A.v.hi (-1)) then
    some A.inv
  else none

def jdiv (A B : Jet2) : Option Jet2 :=
  match jinv B with
  | some bi => some (A.mul bi)
  | none => none

def jsqrt (A : Jet2) : Option Jet2 :=
  if fastBle 1 A.v.lo && fastBle A.v.lo A.v.hi then
    let s := A.v.isqrt
    if fastBle 1 s.lo && fastBle s.lo s.hi then some (Jet2.sqrtWith A s) else none
  else none

def jexp (A : Jet2) : Option Jet2 :=
  if fastBle A.v.lo A.v.hi && fastBle A.v.hi POS64_SCALE then some A.exp else none

def jlog (A : Jet2) : Option Jet2 :=
  if fastBle 1 A.v.lo && fastBle A.v.lo A.v.hi then
    let l := A.v.ilog
    if fastBle l.lo l.hi then some (Jet2.logWith A l) else none
  else none

lemma SoundEx.const {I : Ival} {c : ℝ} {S : Set ℝ} (hc : I.mem c) :
    SoundEx (Jet2.const I) (fun _ => c) S :=
  ⟨_, _, Jet2.const_sound hc⟩

lemma SoundEx.var {X : Ival} : SoundEx (Jet2.var X) id {x | X.mem x} :=
  ⟨_, _, Jet2.var_sound⟩

lemma SoundEx.mono {J : Jet2} {f : ℝ → ℝ} {S T : Set ℝ} (h : SoundEx J f S) (hTS : T ⊆ S) :
    SoundEx J f T := by
  obtain ⟨f', f'', hs⟩ := h
  exact ⟨f', f'', fun x hx => hs x (hTS hx)⟩

lemma SoundEx.add {A B : Jet2} {f g : ℝ → ℝ} {S : Set ℝ}
    (hA : SoundEx A f S) (hB : SoundEx B g S) :
    SoundEx (A.add B) (fun x => f x + g x) S := by
  obtain ⟨f', f'', h1⟩ := hA; obtain ⟨g', g'', h2⟩ := hB
  exact ⟨_, _, Jet2.add_sound h1 h2⟩

lemma SoundEx.neg {A : Jet2} {f : ℝ → ℝ} {S : Set ℝ} (hA : SoundEx A f S) :
    SoundEx A.neg (fun x => -f x) S := by
  obtain ⟨f', f'', h1⟩ := hA; exact ⟨_, _, Jet2.neg_sound h1⟩

lemma SoundEx.sub {A B : Jet2} {f g : ℝ → ℝ} {S : Set ℝ}
    (hA : SoundEx A f S) (hB : SoundEx B g S) :
    SoundEx (A.sub B) (fun x => f x - g x) S := by
  obtain ⟨f', f'', h1⟩ := hA; obtain ⟨g', g'', h2⟩ := hB
  exact ⟨_, _, Jet2.sub_sound h1 h2⟩

lemma SoundEx.mul {A B : Jet2} {f g : ℝ → ℝ} {S : Set ℝ}
    (hA : SoundEx A f S) (hB : SoundEx B g S) :
    SoundEx (A.mul B) (fun x => f x * g x) S := by
  obtain ⟨f', f'', h1⟩ := hA; obtain ⟨g', g'', h2⟩ := hB
  exact ⟨_, _, Jet2.mul_sound h1 h2⟩

lemma SoundEx.sq {A : Jet2} {f : ℝ → ℝ} {S : Set ℝ} (hA : SoundEx A f S) :
    SoundEx A.sq (fun x => (f x) ^ 2) S := by
  obtain ⟨f', f'', h1⟩ := hA; exact ⟨_, _, Jet2.sq_sound h1⟩

lemma SoundEx.smul {A : Jet2} {f : ℝ → ℝ} {S : Set ℝ} (n : Int) (hA : SoundEx A f S) :
    SoundEx (jsmul n A) (fun x => (n : ℝ) * f x) S := by
  obtain ⟨f', f'', h1⟩ := hA
  refine ⟨fun x => (n : ℝ) * f' x, fun x => (n : ℝ) * f'' x, fun x hx => ?_⟩
  obtain ⟨v, d1, d2, hd1, hd2⟩ := h1 x hx
  exact ⟨Ival.smulInt_mem n v, Ival.smulInt_mem n d1, Ival.smulInt_mem n d2,
         hd1.const_mul _, hd2.const_mul _⟩

lemma SoundEx.divInt {A : Jet2} {f : ℝ → ℝ} {S : Set ℝ} {d : Int} (hd : 0 < d) (hA : SoundEx A f S) :
    SoundEx (jdivInt A d) (fun x => f x / (d : ℝ)) S := by
  obtain ⟨f', f'', h1⟩ := hA
  refine ⟨fun x => f' x / (d : ℝ), fun x => f'' x / (d : ℝ), fun x hx => ?_⟩
  obtain ⟨v, d1, d2, hd1, hd2⟩ := h1 x hx
  exact ⟨Ival.divInt_mem hd v, Ival.divInt_mem hd d1, Ival.divInt_mem hd d2,
         hd1.div_const _, hd2.div_const _⟩

lemma SoundEx.jinv {A R : Jet2} {f : ℝ → ℝ} {S : Set ℝ}
    (h : CertCore.jinv A = some R) (hA : SoundEx A f S) :
    SoundEx R (fun x => (f x)⁻¹) S := by
  simp only [CertCore.jinv] at h
  split_ifs at h with hd
  cases h
  simp only [Bool.or_eq_true, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hd
  obtain ⟨f', f'', h1⟩ := hA
  exact ⟨_, _, Jet2.inv_sound h1 (hd.imp (fun a => by omega) (fun a => by omega))⟩

lemma SoundEx.jdiv {A B R : Jet2} {f g : ℝ → ℝ} {S : Set ℝ}
    (h : CertCore.jdiv A B = some R) (hA : SoundEx A f S) (hB : SoundEx B g S) :
    SoundEx R (fun x => f x / g x) S := by
  unfold CertCore.jdiv at h
  cases hb : CertCore.jinv B with
  | none => simp [hb] at h
  | some bi =>
    simp [hb] at h; subst h
    have hi := SoundEx.jinv hb hB
    simpa [div_eq_mul_inv] using hA.mul hi

lemma SoundEx.jsqrt {A R : Jet2} {f : ℝ → ℝ} {S : Set ℝ}
    (h : CertCore.jsqrt A = some R) (hA : SoundEx A f S) :
    SoundEx R (fun x => Real.sqrt (f x)) S ∧ 0 < R.v.lo := by
  simp only [CertCore.jsqrt] at h
  split_ifs at h with h1 h2
  cases h
  simp only [Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at h1 h2
  obtain ⟨f', f'', hA'⟩ := hA
  exact ⟨Jet2.sqrt_sound hA' (by omega) h2.2 (by omega), by dsimp [Jet2.sqrtWith]; omega⟩

lemma SoundEx.jexp {A R : Jet2} {f : ℝ → ℝ} {S : Set ℝ}
    (h : CertCore.jexp A = some R) (hA : SoundEx A f S) :
    SoundEx R (fun x => Real.exp (f x)) S := by
  simp only [CertCore.jexp] at h
  split_ifs at h with h1
  cases h
  have hp64 : POS64_SCALE = 64 * SCALE := rfl
  simp only [Bool.and_eq_true, fastBle_eq, decide_eq_true_eq, hp64] at h1
  obtain ⟨f', f'', hA'⟩ := hA
  exact Jet2.exp_sound hA' h1.2

lemma SoundEx.jlog {A R : Jet2} {f : ℝ → ℝ} {S : Set ℝ}
    (h : CertCore.jlog A = some R) (hA : SoundEx A f S) :
    SoundEx R (fun x => Real.log (f x)) S := by
  simp only [CertCore.jlog] at h
  split_ifs at h with h1 h2
  cases h
  simp only [Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at h1 h2
  obtain ⟨f', f'', hA'⟩ := hA
  exact Jet2.log_sound hA' (by omega) h2

/-- Extract a 2nd-derivative bound ready for `lerp_error_1d` / `lerp_error_2d` directly from `SoundEx`. -/
lemma SoundEx.deriv2_bound {J : Jet2} {f : ℝ → ℝ} {S : Set ℝ} (hJ : SoundEx J f S) :
    ∃ f' f'' : ℝ → ℝ, ∀ z ∈ S,
      HasDerivAt f (f' z) z ∧ HasDerivAt f' (f'' z) z ∧ |f'' z| ≤ toReal (J.d2.iabs.hi) := by
  obtain ⟨f', f'', hs⟩ := hJ
  refine ⟨f', f'', fun z hz => ?_⟩
  obtain ⟨_, _, hd2, h1, h2⟩ := hs z hz
  exact ⟨h1, h2, (Ival.iabs_mem hd2).2⟩

/-! ### 3. Symmetric `hermiteChi` and Computable `ivalHermiteUB` + Soundness -/

lemma gaussKernel_symm (d1 t1 d2 t2 : ℝ) :
    gaussKernel d1 t1 d2 t2 = gaussKernel d2 t2 d1 t1 := by
  unfold gaussKernel
  congr 1
  · congr 1; ring
  · congr 1; ring

lemma gaussKernel_diag (d : ℝ) {t : ℝ} (ht : t ≠ 0) :
    gaussKernel d t d t = Real.exp (d ^ 2 / (2 - t)) / Real.sqrt (t * (2 - t)) := by
  unfold gaussKernel
  have hD : t + t - t * t = t * (2 - t) := by ring
  rw [hD]
  congr 2
  have hnum : (t - 1) * d ^ 2 + (t - 1) * d ^ 2 + 2 * d * d = 2 * t * d ^ 2 := by ring
  rw [hnum]
  by_cases h2 : 2 - t = 0
  · simp [h2]
  · field_simp [ht, h2]

/-- Symmetric O(m(m+1)/2) computation of `hermiteChi` matching `lean_ival_mirror.py`. -/
noncomputable def chiSym : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | (w, d, t) :: rest =>
    w ^ 2 * gaussKernel d t d t +
    2 * (rest.map fun (wj, dj, tj) => w * wj * gaussKernel d t dj tj).sum +
    chiSym rest

lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma chiSym_eq_double_sum : ∀ L : List (ℝ × ℝ × ℝ),
    chiSym L =
      (L.map fun a1 => (L.map fun a2 => a1.1 * a2.1 * gaussKernel a1.2.1 a1.2.2 a2.2.1 a2.2.2).sum).sum
  | [] => by simp [chiSym]
  | (w, d, t) :: rest => by
    simp only [chiSym, List.map_cons, List.sum_cons]
    rw [chiSym_eq_double_sum rest]
    have hsplit :
        (rest.map fun a1 =>
          a1.1 * w * gaussKernel a1.2.1 a1.2.2 d t +
          (rest.map fun a2 => a1.1 * a2.1 * gaussKernel a1.2.1 a1.2.2 a2.2.1 a2.2.2).sum).sum =
        (rest.map fun a1 => a1.1 * w * gaussKernel a1.2.1 a1.2.2 d t).sum +
        (rest.map fun a1 =>
          (rest.map fun a2 => a1.1 * a2.1 * gaussKernel a1.2.1 a1.2.2 a2.2.1 a2.2.2).sum).sum :=
      list_sum_map_add rest _ _
    have hsym :
        (rest.map fun a1 => a1.1 * w * gaussKernel a1.2.1 a1.2.2 d t).sum =
        (rest.map fun a2 => w * a2.1 * gaussKernel d t a2.2.1 a2.2.2).sum := by
      congr 1; apply List.map_congr_left; intro ⟨wj, dj, tj⟩ _
      rw [gaussKernel_symm, mul_comm wj w]
    rw [hsplit, hsym]
    ring

/-- Computable `Ival` evaluation of `shareAtom` list. -/
def shareAtomIval (cI sI s2I : Ival) (atom : Ival × Ival × Ival) :
    Option (Ival × Ival × Ival) :=
  let (wI, mI, vI) := atom
  if fastBle 1 vI.lo && fastBle vI.lo vI.hi && fastBle wI.lo wI.hi && fastBle mI.lo mI.hi then do
    let tI ← sdiv vI s2I
    if fastBle 1 tI.lo && !(fastBle (Int.ofNat 9007199254740992) tI.hi) then do
      let ev ← sexp (mI.add (vI.divInt 2))
      let twI := wI.mul ev
      let dI ← sdiv ((mI.add vI).sub cI) sI
      return (twI, dI, tI)
    else none
  else none

def shareAtomsIval (cI sI s2I : Ival) : List (Ival × Ival × Ival) →
    Option (List (Ival × Ival × Ival))
  | [] => some []
  | a :: rest => do
    let sa ← shareAtomIval cI sI s2I a
    let srest ← shareAtomsIval cI sI s2I rest
    return sa :: srest

/-- Computable symmetric `chi` in `Ival` matching `lean_ival_mirror.py`. -/
def chiOffDiagIval (wi di ti : Ival) : List (Ival × Ival × Ival) → Option Ival
  | [] => some Ival.zero
  | (wj, dj, tj) :: rest => do
    let det := (ti.add tj).sub (ti.mul tj)
    let rdet ← ssqrtPos det
    let num := ((tj.sub Ival.one).mul di.sq).add ((ti.sub Ival.one).mul dj.sq)
      |>.add (Ival.smulInt 2 (di.mul dj))
    let expo ← sdiv num (Ival.smulInt 2 det)
    let e ← sexp expo
    let kij ← sdiv e rdet
    let term := (wi.mul wj).mul kij
    let tail ← chiOffDiagIval wi di ti rest
    return term.add tail

def chiSymIval : List (Ival × Ival × Ival) → Option Ival
  | [] => some Ival.zero
  | (wi, di, ti) :: rest => do
    let twoMt := (Ival.ofInt 2).sub ti
    let det := ti.mul twoMt
    let rdet ← ssqrtPos det
    let expo ← sdiv di.sq twoMt
    let e ← sexp expo
    let kii ← sdiv e rdet
    let diag := wi.sq.mul kii
    let off ← chiOffDiagIval wi di ti rest
    let tail ← chiSymIval rest
    return (diag.add (Ival.smulInt 2 off)).add tail

/-- Weighted sum of a list of `(wI, _, _)` against `hI` list. -/
def dotW : List (Ival × Ival × Ival) → List Ival → Ival
  | [], _ => Ival.zero
  | _, [] => Ival.zero
  | (w, _, _) :: ws, h :: hs => (w.mul h).add (dotW ws hs)

def nextHeList (kPrev : Int) : List (Ival × Ival × Ival) → List Ival → List Ival → List Ival
  | (_, d, t) :: rest, a :: as, b :: bs =>
    ((d.mul b).add (Ival.smulInt kPrev ((t.sub Ival.one).mul a))) :: nextHeList kPrev rest as bs
  | _, _, _ => []

def hermiteLoopIval (sa : List (Ival × Ival × Ival)) (n : Nat) :
    Nat → Nat → Int → List Ival → List Ival → Ival → Ival
  | 0, _, _, _, _, acc => acc
  | steps + 1, k, fact, h0, h1, acc =>
    let fact' := fact * (k : Int)
    let h2 := nextHeList (k - 1 : Int) sa h0 h1
    let ck := dotW sa h2
    let coeffNum : Int := (n + 1 - k : Int)
    let coeffDen : Int := (k : Int) * (n + 1 : Int) * fact'
    let term := (Ival.smulInt coeffNum ck.sq).divInt coeffDen
    hermiteLoopIval sa n steps (k + 1) fact' h1 h2 (acc.add term)

/-- Exact bit-for-bit computable Hermite upper bound in `Ival` (`n ≥ 1`). -/
def ivalHermiteUB (atomsI : List (Ival × Ival × Ival)) (cInt sInt : Int) (n : Nat) : Option Ival :=
  if fastBle 1 sInt && Nat.ble 1 n then do
    let cI : Ival := ⟨cInt, cInt⟩
    let sI : Ival := ⟨sInt, sInt⟩
    let s2I := sI.sq
    let sa ← shareAtomsIval cI sI s2I atomsI
    let chi ← chiSymIval sa
    let h0 := sa.map fun _ => Ival.one
    let h1 := sa.map fun (_, d, _) => d
    let c1 := dotW sa h1
    let err0 := (chi.divInt (n + 1 : Int)).add ((Ival.smulInt (n : Int) c1.sq).divInt (n + 1 : Int))
    let err := hermiteLoopIval sa n (n - 1) 2 1 h0 h1 err0
    let f2 ← sdiv sI (Ival.smulInt 2 Ival.isqrt2pi)
    let fac : Ival := ⟨fastMin s2I.lo f2.lo, fastMin s2I.hi f2.hi⟩
    let prod0 := fac.mul err
    let prod : Ival := ⟨fastMax 0 prod0.lo, prod0.hi⟩
    ssqrtNN prod
  else none

/-- Relation: `atomsI` encloses `atoms : List GaussComp`. -/
def AtomsMem : List (Ival × Ival × Ival) → List GaussComp → Prop
  | [], [] => True
  | (wI, mI, vI) :: rs, g :: gs => wI.mem g.w ∧ mI.mem g.m ∧ vI.mem g.v ∧ AtomsMem rs gs
  | _, _ => False

def ShareMem : List (Ival × Ival × Ival) → List (ℝ × ℝ × ℝ) → Prop
  | [], [] => True
  | (wI, dI, tI) :: rs, (w, d, t) :: gs =>
    wI.mem w ∧ dI.mem d ∧ tI.mem t ∧ 0 < t ∧ t < 2 ∧ ShareMem rs gs
  | _, _ => False

lemma shareAtomsIval_sound {cI sI s2I : Ival} {c s : ℝ} (hc : cI.mem c) (hs : sI.mem s)
    (hs2 : s2I.mem (s ^ 2)) :
    ∀ {atomsI atoms sa}, shareAtomsIval cI sI s2I atomsI = some sa → AtomsMem atomsI atoms →
      ShareMem sa (atoms.map (shareAtom c s)) ∧ (∀ g ∈ atoms, 0 < g.v ∧ g.v / s ^ 2 < 2)
  | [], [], _, h, _ => by
    simp [shareAtomsIval] at h; subst h; exact ⟨trivial, by simp⟩
  | (wI, mI, vI) :: rs, g :: gs, sa, h, ⟨hw, hm, hv, hrest⟩ => by
    unfold shareAtomsIval at h
    cases ha : shareAtomIval cI sI s2I (wI, mI, vI) with
    | none => simp [ha] at h
    | some sa0 =>
      cases hr : shareAtomsIval cI sI s2I rs with
      | none => simp [ha, hr] at h
      | some srest =>
        simp [ha, hr] at h; subst h
        obtain ⟨hsm_rest, hval_rest⟩ := shareAtomsIval_sound hc hs hs2 hr hrest
        simp only [shareAtomIval] at ha
        split_ifs at ha with hok1
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
        rcases ha with ⟨tI, ht, ha⟩
        split_ifs at ha with hok2
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at ha
        rcases ha with ⟨ev, he, dI, hd, rfl⟩
        simp only [Bool.and_eq_true, and_assoc, fastBle_eq, decide_eq_true_eq] at hok1
        simp only [Bool.and_eq_true, Bool.not_eq_true', fastBle_eq, decide_eq_true_eq,
          decide_eq_false_iff_not, not_le] at hok2
        have hv_pos : 0 < g.v := mem_pos_of_lo_pos hv (by omega)
        have ht_mem : tI.mem (g.v / s ^ 2) := sdiv_sound ht hv hs2
        have ht_pos : 0 < g.v / s ^ 2 := mem_pos_of_lo_pos ht_mem (by omega)
        have ht_lt2 : g.v / s ^ 2 < 2 := by
          have h2 : toReal (Int.ofNat 9007199254740992) = 2 := by
            unfold toReal SCALE_R SCALE; norm_num
          exact lt_of_le_of_lt ht_mem.2 (h2 ▸ toReal_lt hok2.2)
        have hev_mem : ev.mem (Real.exp (g.m + g.v / 2)) :=
          (sexp_sound he (Ival.add_mem hm (by simpa using Ival.divInt_mem (d := 2) (by decide) hv))).1
        have htw_mem : (wI.mul ev).mem (g.w * Real.exp (g.m + g.v / 2)) :=
          Ival.mul_mem hw hev_mem
        have hd_mem : dI.mem ((g.m + g.v - c) / s) :=
          sdiv_sound hd (Ival.sub_mem (Ival.add_mem hm hv) hc) hs
        refine ⟨⟨htw_mem, hd_mem, ht_mem, ht_pos, ht_lt2, hsm_rest⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hv_pos, ht_lt2⟩
        · exact hval_rest x hx'
  | [], _ :: _, _, _, hm => by cases hm
  | _ :: _, [], _, _, hm => by cases hm

lemma chiOffDiagIval_sound {wi di ti : Ival} {w d t : ℝ} (hw : wi.mem w) (hd : di.mem d)
    (ht : ti.mem t) :
    ∀ {sa L R}, chiOffDiagIval wi di ti sa = some R → ShareMem sa L →
      R.mem (L.map fun (wj, dj, tj) => w * wj * gaussKernel d t dj tj).sum
  | [], [], R, h, _ => by simp [chiOffDiagIval] at h; subst h; exact Ival.zero_mem
  | (wjI, djI, tjI) :: rs, (wj, dj, tj) :: gs, R, h, ⟨hwj, hdj, htj, _, _, hrest⟩ => by
    simp only [chiOffDiagIval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨rdet, hrdet, expo, hexpo, e, he, kij, hk, tail, htail, rfl⟩
    have hdet_m : ((ti.add tjI).sub (ti.mul tjI)).mem (t + tj - t * tj) :=
      Ival.sub_mem (Ival.add_mem ht htj) (Ival.mul_mem ht htj)
    have hrdet_m := (ssqrtPos_sound hrdet hdet_m).1
    have hnum_m : ((((tjI.sub Ival.one).mul di.sq).add ((ti.sub Ival.one).mul djI.sq)).add
        (Ival.smulInt 2 (di.mul djI))).mem ((tj - 1) * d ^ 2 + (t - 1) * dj ^ 2 + 2 * (d * dj)) :=
      Ival.add_mem
        (Ival.add_mem (Ival.mul_mem (Ival.sub_mem htj Ival.one_mem) (Ival.sq_mem hd))
          (Ival.mul_mem (Ival.sub_mem ht Ival.one_mem) (Ival.sq_mem hdj)))
        (by simpa using Ival.smulInt_mem 2 (Ival.mul_mem hd hdj))
    have hexpo_m : expo.mem (((tj - 1) * d ^ 2 + (t - 1) * dj ^ 2 + 2 * d * dj) /
        (2 * (t + tj - t * tj))) := by
      have h2d : (Ival.smulInt 2 ((ti.add tjI).sub (ti.mul tjI))).mem (2 * (t + tj - t * tj)) := by
        simpa using Ival.smulInt_mem 2 hdet_m
      simpa [mul_assoc] using sdiv_sound hexpo hnum_m h2d
    have hk_m : kij.mem (gaussKernel d t dj tj) :=
      sdiv_sound hk (sexp_sound he hexpo_m).1 hrdet_m
    have ht_m := chiOffDiagIval_sound hw hd ht htail hrest
    simpa [List.map_cons, List.sum_cons] using
      Ival.add_mem (Ival.mul_mem (Ival.mul_mem hw hwj) hk_m) ht_m
  | [], _ :: _, _, _, hm => by cases hm
  | _ :: _, [], _, _, hm => by cases hm

lemma chiSymIval_sound :
    ∀ {sa L R}, chiSymIval sa = some R → ShareMem sa L → R.mem (chiSym L)
  | [], [], R, h, _ => by simp [chiSymIval] at h; subst h; exact Ival.zero_mem
  | (wi, di, ti) :: rs, (w, d, t) :: gs, R, h, ⟨hw, hd, ht, ht0, _, hrest⟩ => by
    simp only [chiSymIval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨rdet, hrdet, expo, hexpo, e, he, kii, hk, off, hoff, tail, htail, rfl⟩
    have h2mt_m : ((Ival.ofInt 2).sub ti).mem (2 - t) :=
      Ival.sub_mem (by simpa using Ival.ofInt_mem 2) ht
    have hdet_m : (ti.mul ((Ival.ofInt 2).sub ti)).mem (t * (2 - t)) := Ival.mul_mem ht h2mt_m
    have hrdet_m := (ssqrtPos_sound hrdet hdet_m).1
    have hexpo_m : expo.mem (d ^ 2 / (2 - t)) := sdiv_sound hexpo (Ival.sq_mem hd) h2mt_m
    have hk_m : kii.mem (gaussKernel d t d t) := by
      rw [gaussKernel_diag d ht0.ne']
      exact sdiv_sound hk (sexp_sound he hexpo_m).1 hrdet_m
    have hdiag_m := Ival.mul_mem (Ival.sq_mem hw) hk_m
    have hoff_m := chiOffDiagIval_sound hw hd ht hoff hrest
    have htail_m := chiSymIval_sound htail hrest
    simp only [chiSym]
    exact Ival.add_mem (Ival.add_mem hdiag_m (by simpa using Ival.smulInt_mem 2 hoff_m)) htail_m
  | [], _ :: _, _, _, hm => by cases hm
  | _ :: _, [], _, _, hm => by cases hm

def ListMem : List Ival → List ℝ → Prop
  | [], [] => True
  | i :: is, x :: xs => i.mem x ∧ ListMem is xs
  | _, _ => False

lemma dotW_mem : ∀ {sa L hI hR}, ShareMem sa L → ListMem hI hR →
    (dotW sa hI).mem ((L.zipWith (fun a h => a.1 * h) hR).sum)
  | [], [], [], [], _, _ => Ival.zero_mem
  | (wI, _, _) :: ws, (w, _, _) :: L, h :: hs, x :: xs, ⟨hw, _, _, _, _, hws⟩, ⟨hx, hxs⟩ => by
    simp only [dotW, List.zipWith_cons_cons, List.sum_cons]
    exact Ival.add_mem (Ival.mul_mem hw hx) (dotW_mem hws hxs)
  | [], _ :: _, _, _, hm, _ => by cases hm
  | _ :: _, [], _, _, hm, _ => by cases hm
  | _, _, [], _ :: _, _, hm => by cases hm
  | _, _, _ :: _, [], _, hm => by cases hm
  | [], [], _ :: _, _ :: _, _, _ => Ival.zero_mem
  | _ :: _, _ :: _, [], [], _, _ => Ival.zero_mem

lemma zipWith_heMom_eq (atoms : List GaussComp) (c s : ℝ) (k : ℕ) :
    ((atoms.map (shareAtom c s)).zipWith (fun a h => a.1 * h)
      ((atoms.map (shareAtom c s)).map fun a => heMom k a.2.1 a.2.2)).sum =
    hermiteCoeff atoms c s k := by
  induction atoms with
  | nil => simp [hermiteCoeff]
  | cons g gs ih => simp [hermiteCoeff, ih]

lemma nextHeList_mem (k : ℕ) :
    ∀ {sa L h0 h1}, ShareMem sa L →
      ListMem h0 (L.map fun a => heMom k a.2.1 a.2.2) →
      ListMem h1 (L.map fun a => heMom (k + 1) a.2.1 a.2.2) →
      ListMem (nextHeList (k + 1 : Int) sa h0 h1) (L.map fun a => heMom (k + 2) a.2.1 a.2.2)
  | [], [], [], [], _, _, _ => trivial
  | (_, dI, tI) :: rs, (_, d, t) :: L, a :: as, b :: bs,
      ⟨_, hd, ht, _, _, hrest⟩, ⟨ha, has⟩, ⟨hb, hbs⟩ => by
    simp only [nextHeList, List.map_cons, heMom]
    refine ⟨?_, nextHeList_mem k hrest has hbs⟩
    have h1 := Ival.mul_mem hd hb
    have h2 : (Ival.smulInt (k + 1 : Int) ((tI.sub Ival.one).mul a)).mem
        ((k + 1 : ℝ) * ((t - 1) * heMom k d t)) := by
      have hm := Ival.smulInt_mem (k + 1 : Int) (Ival.mul_mem (Ival.sub_mem ht Ival.one_mem) ha)
      simpa using hm
    simpa [mul_assoc] using Ival.add_mem h1 h2
  | [], _ :: _, _, _, hm, _, _ => by cases hm
  | _ :: _, [], _, _, hm, _, _ => by cases hm
  | _ :: _, _ :: _, [], _, _, hm, _ => by cases hm
  | _ :: _, _ :: _, _ :: _, [], _, _, hm => by cases hm

lemma hermiteLoopIval_sound {sa : List (Ival × Ival × Ival)} {atoms : List GaussComp} {c s : ℝ}
    (hsm : ShareMem sa (atoms.map (shareAtom c s))) (n : ℕ) :
    ∀ (steps k : ℕ) (fact : Int) (h0 h1 : List Ival) (acc : Ival) (accR : ℝ),
      2 ≤ k → k + steps = n + 1 → fact = ((k - 1).factorial : Int) →
      ListMem h0 ((atoms.map (shareAtom c s)).map fun a => heMom (k - 2) a.2.1 a.2.2) →
      ListMem h1 ((atoms.map (shareAtom c s)).map fun a => heMom (k - 1) a.2.1 a.2.2) →
      acc.mem accR →
      (hermiteLoopIval sa n steps k fact h0 h1 acc).mem
        (accR + ∑ j ∈ Finset.Icc k n,
          (1 / (j : ℝ) - 1 / (n + 1 : ℝ)) * (hermiteCoeff atoms c s j) ^ 2 / (j.factorial : ℝ))
  | 0, k, _, _, _, acc, accR, _, hks, _, _, _, hacc => by
    have hlt : n < k := by omega
    simp [hermiteLoopIval, Finset.Icc_eq_empty_of_lt hlt, hacc]
  | steps + 1, k, fact, h0, h1, acc, accR, hk2, hks, hfact, hh0, hh1, hacc => by
    simp only [hermiteLoopIval]
    have hkn : k ≤ n := by omega
    have hkm2 : k - 2 + 1 = k - 1 := by omega
    have hkm2' : k - 2 + 2 = k := by omega
    have hh0' : ListMem h0 ((atoms.map (shareAtom c s)).map fun a => heMom (k - 2) a.2.1 a.2.2) := hh0
    have hh1' : ListMem h1 ((atoms.map (shareAtom c s)).map fun a => heMom (k - 2 + 1) a.2.1 a.2.2) := by
      simpa [hkm2] using hh1
    have hnext_cast : ((k : Int) - 1) = ((k - 2 : ℕ) + 1 : Int) := by omega
    have hh2 : ListMem (nextHeList ((k : Int) - 1) sa h0 h1)
        ((atoms.map (shareAtom c s)).map fun a => heMom k a.2.1 a.2.2) := by
      rw [hnext_cast]
      simpa [hkm2'] using nextHeList_mem (k - 2) hsm hh0' hh1'
    have hck : (dotW sa (nextHeList ((k : Int) - 1) sa h0 h1)).mem (hermiteCoeff atoms c s k) := by
      rw [← zipWith_heMom_eq atoms c s k]
      exact dotW_mem hsm hh2
    have hfact' : fact * (k : Int) = (k.factorial : Int) := by
      rw [hfact]
      cases k with
      | zero => omega
      | succ k' => simp [Nat.factorial_succ, mul_comm]
    have hden_pos : (0 : Int) < (k : Int) * ((n : Int) + 1) * (fact * (k : Int)) := by
      rw [hfact']
      have hfpos : (0 : Int) < (k.factorial : Int) := Int.natCast_pos.mpr (Nat.factorial_pos k)
      have hkpos : (0 : Int) < (k : Int) := by omega
      have hnpos : (0 : Int) < (n : Int) + 1 := by omega
      positivity
    have hterm_mem :
        ((Ival.smulInt ((n : Int) + 1 - (k : Int)) (dotW sa (nextHeList ((k : Int) - 1) sa h0 h1)).sq).divInt
          ((k : Int) * ((n : Int) + 1) * (fact * (k : Int)))).mem
        ((1 / (k : ℝ) - 1 / (n + 1 : ℝ)) * (hermiteCoeff atoms c s k) ^ 2 / (k.factorial : ℝ)) := by
      have hm := Ival.divInt_mem hden_pos
        (Ival.smulInt_mem ((n : Int) + 1 - (k : Int)) (Ival.sq_mem hck))
      convert hm using 1
      rw [hfact']
      push_cast
      have hkR : (k : ℝ) ≠ 0 := by positivity
      have hnR : (n : ℝ) + 1 ≠ 0 := by positivity
      have hfR : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hkR, hnR, hfR]
    have hacc' := Ival.add_mem hacc hterm_mem
    have hrec := hermiteLoopIval_sound hsm n steps (k + 1) (fact * (k : Int)) h1
      (nextHeList ((k : Int) - 1) sa h0 h1)
      (acc.add ((Ival.smulInt ((n : Int) + 1 - (k : Int))
        (dotW sa (nextHeList ((k : Int) - 1) sa h0 h1)).sq).divInt
        ((k : Int) * ((n : Int) + 1) * (fact * (k : Int)))))
      (accR + (1 / (k : ℝ) - 1 / (n + 1 : ℝ)) * (hermiteCoeff atoms c s k) ^ 2 / (k.factorial : ℝ))
      (by omega) (by omega) (by simpa using hfact')
      (by simpa [show k + 1 - 2 = k - 1 by omega] using hh1)
      (by simpa [show k + 1 - 1 = k by omega] using hh2)
      hacc'
    have hsplit_sum :
        ∑ j ∈ Finset.Icc k n,
          (1 / (j : ℝ) - 1 / (n + 1 : ℝ)) * (hermiteCoeff atoms c s j) ^ 2 / (j.factorial : ℝ) =
        (1 / (k : ℝ) - 1 / (n + 1 : ℝ)) * (hermiteCoeff atoms c s k) ^ 2 / (k.factorial : ℝ) +
        ∑ j ∈ Finset.Icc (k + 1) n,
          (1 / (j : ℝ) - 1 / (n + 1 : ℝ)) * (hermiteCoeff atoms c s j) ^ 2 / (j.factorial : ℝ) := by
      have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Icc (k + 1) n := by simp
      rw [hIcc, Finset.sum_insert hnot]
    rw [hsplit_sum, ← add_assoc]
    exact hrec

/-- Master soundness of `ivalHermiteUB`: any `some ubI` gives a rigorous uniform-in-`K` upper bound. -/
theorem ivalHermiteUB_sound {atomsI : List (Ival × Ival × Ival)} {atoms : List GaussComp}
    {cInt sInt : Int} {n : ℕ} {ubI : Ival}
    (h : ivalHermiteUB atomsI cInt sInt n = some ubI)
    (hatoms : AtomsMem atomsI atoms)
    (hbal : (atoms.map fun g => g.w * Real.exp (g.m + g.v / 2)).sum = 0)
    {K : ℝ} (hK : 0 < K) :
    |(atoms.map fun g => g.w * callPrice (gaussianReal g.m g.v.toNNReal) 1 K).sum| ≤
      toReal ubI.hi := by
  simp only [ivalHermiteUB, fastMin_eq, fastMax_eq] at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, fastBle_eq, Nat.ble_eq, decide_eq_true_eq] at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨sa, hsa, chiI, hchi, f2, hf2, h⟩
  set c := toReal cInt
  set s := toReal sInt
  have hs_pos : 0 < s := by rw [← toReal_zero]; exact toReal_lt (by omega)
  obtain ⟨hsm, hvalid⟩ := shareAtomsIval_sound (mem_pt cInt) (mem_pt sInt)
    (Ival.sq_mem (mem_pt sInt)) hsa hatoms
  have hchi_mem : chiI.mem (hermiteChi atoms c s) := by
    have h1 := chiSymIval_sound hchi hsm
    have h2 := chiSym_eq_double_sum (atoms.map (shareAtom c s))
    unfold hermiteChi
    simpa [c, s, h2, List.map_map, Function.comp_def] using h1
  have hh0 : ListMem (sa.map fun _ => Ival.one)
      ((atoms.map (shareAtom c s)).map fun a => heMom 0 a.2.1 a.2.2) := by
    clear hchi hchi_mem hf2 h hsa hatoms hbal hvalid
    induction sa generalizing atoms with
    | nil => cases atoms <;> simp_all [ShareMem, ListMem]
    | cons x xs ih =>
      cases atoms with
      | nil => cases hsm
      | cons g gs =>
        simp only [List.map_cons, ListMem]
        exact ⟨by simpa [heMom] using Ival.one_mem, ih hsm.2.2.2.2.2⟩
  have hh1 : ListMem (sa.map fun (_, d, _) => d)
      ((atoms.map (shareAtom c s)).map fun a => heMom 1 a.2.1 a.2.2) := by
    clear hchi hchi_mem hf2 h hsa hatoms hbal hvalid hh0
    induction sa generalizing atoms with
    | nil => cases atoms <;> simp_all [ShareMem, ListMem]
    | cons x xs ih =>
      cases atoms with
      | nil => cases hsm
      | cons g gs =>
        rcases x with ⟨wI, dI, tI⟩
        simp only [List.map_cons, ListMem]
        exact ⟨by simpa [heMom, c, s, shareAtom] using hsm.2.1, ih hsm.2.2.2.2.2⟩
  have hc1 : (dotW sa (sa.map fun (_, d, _) => d)).mem (hermiteCoeff atoms c s 1) := by
    rw [← zipWith_heMom_eq atoms c s 1]
    exact dotW_mem hsm hh1
  have hn1_pos : (0 : Int) < (n : Int) + 1 := by omega
  have herr0_mem :
      ((chiI.divInt ((n : Int) + 1)).add
        ((Ival.smulInt (n : Int) (dotW sa (sa.map fun (_, d, _) => d)).sq).divInt
          ((n : Int) + 1))).mem
      (hermiteChi atoms c s / (n + 1 : ℝ) +
        (1 / (1 : ℝ) - 1 / (n + 1 : ℝ)) * (hermiteCoeff atoms c s 1) ^ 2 / ((1 : ℕ).factorial : ℝ)) := by
    have h1 : (chiI.divInt ((n : Int) + 1)).mem (hermiteChi atoms c s / (n + 1 : ℝ)) := by
      simpa using Ival.divInt_mem hn1_pos hchi_mem
    have h2 : ((Ival.smulInt (n : Int) (dotW sa (sa.map fun (_, d, _) => d)).sq).divInt
        ((n : Int) + 1)).mem
        ((1 / (1 : ℝ) - 1 / (n + 1 : ℝ)) * (hermiteCoeff atoms c s 1) ^ 2 / ((1 : ℕ).factorial : ℝ)) := by
      have hm := Ival.divInt_mem hn1_pos (Ival.smulInt_mem (n : Int) (Ival.sq_mem hc1))
      convert hm using 1
      have hnR : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.factorial_one, Nat.cast_one, div_one, Int.cast_add, Int.cast_natCast, Int.cast_one]
      field_simp [hnR]; ring
    exact Ival.add_mem h1 h2
  set err0 := (chiI.divInt ((n : Int) + 1)).add
    ((Ival.smulInt (n : Int) (dotW sa (sa.map fun (_, d, _) => d)).sq).divInt ((n : Int) + 1))
  have herr_mem :
      (hermiteLoopIval sa n (n - 1) 2 1 (sa.map fun _ => Ival.one)
        (sa.map fun (_, d, _) => d) err0).mem (hermiteErr atoms c s n) := by
    have hloop := hermiteLoopIval_sound hsm n (n - 1) 2 1
      (sa.map fun _ => Ival.one) (sa.map fun (_, d, _) => d) err0 _
      le_rfl (by omega) (by decide) hh0 hh1 herr0_mem
    have hIcc1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    unfold hermiteErr
    rw [hIcc1, Finset.sum_insert hnot1, ← add_assoc]
    simpa using hloop
  have hf1_mem : (Ival.mk sInt sInt).sq.mem (s ^ 2) := Ival.sq_mem (mem_pt sInt)
  have hf2_mem : f2.mem (s / (2 * Real.sqrt (2 * Real.pi))) :=
    sdiv_sound hf2 (mem_pt sInt) (by simpa using Ival.smulInt_mem 2 Ival.isqrt2pi_mem)
  have hfac_mem :
      (Ival.mk (min (Ival.mk sInt sInt).sq.lo f2.lo)
               (min (Ival.mk sInt sInt).sq.hi f2.hi)).mem
      (s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s))) := by
    have heq : s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s)) =
        min (s ^ 2) (s / (2 * Real.sqrt (2 * Real.pi))) := by
      rw [mul_min_of_nonneg _ _ (sq_nonneg s), mul_one]
      congr 1; field_simp [hs_pos.ne']
    rw [heq]
    refine ⟨?_, ?_⟩
    · exact le_min ((toReal_mono (min_le_left _ _)).trans hf1_mem.1)
                   ((toReal_mono (min_le_right _ _)).trans hf2_mem.1)
    · rcases le_total (Ival.mk sInt sInt).sq.hi f2.hi with hle | hle
      · rw [min_eq_left hle]; exact (min_le_left _ _).trans hf1_mem.2
      · rw [min_eq_right hle]; exact (min_le_right _ _).trans hf2_mem.2
  set prod0 := (Ival.mk (min (Ival.mk sInt sInt).sq.lo f2.lo)
                        (min (Ival.mk sInt sInt).sq.hi f2.hi)).mul
    (hermiteLoopIval sa n (n - 1) 2 1 (sa.map fun _ => Ival.one)
      (sa.map fun (_, d, _) => d) err0)
  have hprod0_mem : prod0.mem
      (s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s)) * hermiteErr atoms c s n) :=
    Ival.mul_mem hfac_mem herr_mem
  have hbound := sup_call_diff_le_hermite atoms (c := c) hs_pos hK n hvalid hbal
  have hrhs_nn : 0 ≤ s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s)) *
      hermiteErr atoms c s n := (sq_nonneg _).trans hbound
  have hprod_mem : (Ival.mk (max 0 prod0.lo) prod0.hi).mem
      (s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s)) * hermiteErr atoms c s n) := by
    refine ⟨?_, hprod0_mem.2⟩
    rcases le_total 0 prod0.lo with hle | hle
    · change toReal (max 0 prod0.lo) ≤ _
      rw [max_eq_right hle]; exact hprod0_mem.1
    · change toReal (max 0 prod0.lo) ≤ _
      rw [max_eq_left hle, toReal_zero]; exact hrhs_nn
  have hub_mem := ssqrtNN_sound h hprod_mem
  have habs_le : |(atoms.map fun g => g.w * callPrice (gaussianReal g.m g.v.toNNReal) 1 K).sum| ≤
      Real.sqrt (s ^ 2 * min 1 (1 / (2 * Real.sqrt (2 * Real.pi) * s)) *
        hermiteErr atoms c s n) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hbound
  exact habs_le.trans hub_mem.2

/-! ### 4. Computable Gaussian Bump Evaluators (`Ival` and `Jet2`) + Soundness -/

def ivalBumpTV (zInt tInt : Int) : Option Ival :=
  if fastBle 1 tInt then do
    let zI : Ival := ⟨zInt, zInt⟩
    let tI : Ival := ⟨tInt, tInt⟩
    let rt ← ssqrtPos (tI.sq.add (Ival.ofInt 4))
    let d1 := (tI.neg.sub rt).divInt 2
    let d2 := (tI.neg.add rt).divInt 2
    let e1 ← sexp ((zI.neg.sub (tI.mul d1)).sub (d1.sq.divInt 2))
    let e2 ← sexp ((zI.neg.sub (tI.mul d2)).sub (d2.sq.divInt 2))
    let q1 ← sdiv d1.neg tI
    let q2 ← sdiv d2 tI
    let tv := Ival.smulInt 2 ((q1.mul e1).add (q2.mul e2))
    if fastBle 1 tv.lo && fastBle tv.lo tv.hi then some tv else none
  else none

lemma ivalBumpTV_sound {zInt tInt : Int} {tvI : Ival} (h : ivalBumpTV zInt tInt = some tvI) :
    tvI.mem (bumpTV (toReal zInt) (toReal tInt)) ∧ 0 < tvI.lo ∧ 0 < toReal tInt := by
  simp only [ivalBumpTV] at h
  split_ifs at h with ht0
  simp only [fastBle_eq, decide_eq_true_eq] at ht0
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨rt, hrt, e1, he1, e2, he2, q1, hq1, q2, hq2, h⟩
  split_ifs at h with htv
  cases h
  simp only [Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at htv
  have ht_pos : 0 < toReal tInt := by rw [← toReal_zero]; exact toReal_lt (by omega)
  set z := toReal zInt; set t := toReal tInt
  have hrt_m : rt.mem (Real.sqrt (t ^ 2 + 4)) :=
    (ssqrtPos_sound hrt (Ival.add_mem (Ival.sq_mem (mem_pt tInt)) (by simpa using Ival.ofInt_mem 4))).1
  have hd1_m : (((Ival.mk tInt tInt).neg.sub rt).divInt 2).mem (d1 t) := by
    simpa [d1] using Ival.divInt_mem (d := 2) (by decide) (Ival.sub_mem (Ival.neg_mem (mem_pt tInt)) hrt_m)
  have hd2_m : (((Ival.mk tInt tInt).neg.add rt).divInt 2).mem (d2 t) := by
    simpa [d2] using Ival.divInt_mem (d := 2) (by decide) (Ival.add_mem (Ival.neg_mem (mem_pt tInt)) hrt_m)
  have he1_m : e1.mem (Real.exp (-z - t * d1 t - (d1 t) ^ 2 / 2)) :=
    (sexp_sound he1 (Ival.sub_mem (Ival.sub_mem (Ival.neg_mem (mem_pt zInt))
      (Ival.mul_mem (mem_pt tInt) hd1_m))
      (by simpa using Ival.divInt_mem (d := 2) (by decide) (Ival.sq_mem hd1_m)))).1
  have he2_m : e2.mem (Real.exp (-z - t * d2 t - (d2 t) ^ 2 / 2)) :=
    (sexp_sound he2 (Ival.sub_mem (Ival.sub_mem (Ival.neg_mem (mem_pt zInt))
      (Ival.mul_mem (mem_pt tInt) hd2_m))
      (by simpa using Ival.divInt_mem (d := 2) (by decide) (Ival.sq_mem hd2_m)))).1
  have hq1_m : q1.mem (-d1 t / t) := sdiv_sound hq1 (Ival.neg_mem hd1_m) (mem_pt tInt)
  have hq2_m : q2.mem (d2 t / t) := sdiv_sound hq2 hd2_m (mem_pt tInt)
  refine ⟨?_, by omega, ht_pos⟩
  unfold bumpTV
  simpa using Ival.smulInt_mem 2 (Ival.add_mem (Ival.mul_mem hq1_m he1_m) (Ival.mul_mem hq2_m he2_m))

def ivalGaussBump (zI tI t2I mI vI : Ival) : Option Ival := do
  let den := t2I.add vI
  let rden ← ssqrtPos den
  let pref ← sdiv tI rden
  let expo ← sdiv (mI.sub zI).sq (Ival.smulInt 2 den)
  let e ← sexp expo.neg
  return pref.mul e

lemma ivalGaussBump_sound {zI tI t2I mI vI R : Ival} {z t m v : ℝ}
    (h : ivalGaussBump zI tI t2I mI vI = some R)
    (hz : zI.mem z) (ht : tI.mem t) (ht2 : t2I.mem (t ^ 2)) (hm : mI.mem m) (hv : vI.mem v) :
    R.mem (gaussBump z t m v) := by
  simp only [ivalGaussBump, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  rcases h with ⟨rden, hr, pref, hp, expo, hex, e, he, rfl⟩
  have hden : (t2I.add vI).mem (t ^ 2 + v) := Ival.add_mem ht2 hv
  have hr_m := (ssqrtPos_sound hr hden).1
  have hp_m : pref.mem (t / Real.sqrt (t ^ 2 + v)) := sdiv_sound hp ht hr_m
  have hex_m : expo.mem ((m - z) ^ 2 / (2 * (t ^ 2 + v))) :=
    sdiv_sound hex (Ival.sq_mem (Ival.sub_mem hm hz)) (by simpa using Ival.smulInt_mem 2 hden)
  have he_m : e.mem (Real.exp (-(m - z) ^ 2 / (2 * (t ^ 2 + v)))) := by
    have := (sexp_sound he (Ival.neg_mem hex_m)).1
    simpa [neg_div] using this
  exact Ival.mul_mem hp_m he_m

def ivalBumpExpect (zI tI t2I : Ival) : List (Ival × Ival × Ival) → Option Ival
  | [] => some Ival.zero
  | (wI, mI, vI) :: rest => do
    let gb ← ivalGaussBump zI tI t2I mI vI
    let tail ← ivalBumpExpect zI tI t2I rest
    return (wI.mul gb).add tail

lemma ivalBumpExpect_sound {zI tI t2I : Ival} {z t : ℝ} (hz : zI.mem z) (ht : tI.mem t)
    (ht2 : t2I.mem (t ^ 2)) :
    ∀ {lawI law R}, ivalBumpExpect zI tI t2I lawI = some R → AtomsMem lawI law →
      R.mem (law.map fun g => g.w * gaussBump z t g.m g.v).sum
  | [], [], R, h, _ => by simp [ivalBumpExpect] at h; subst h; exact Ival.zero_mem
  | (wI, mI, vI) :: rs, g :: gs, R, h, ⟨hw, hm, hv, hrest⟩ => by
    unfold ivalBumpExpect at h
    cases hgb : ivalGaussBump zI tI t2I mI vI with
    | none => simp [hgb] at h
    | some gb =>
      simp [hgb] at h
      cases htail : ivalBumpExpect zI tI t2I rs with
      | none => simp [htail] at h
      | some tail =>
        simp [htail] at h; subst h
        simpa [List.map_cons, List.sum_cons] using
          Ival.add_mem (Ival.mul_mem hw (ivalGaussBump_sound hgb hz ht ht2 hm hv))
            (ivalBumpExpect_sound hz ht ht2 htail hrest)
  | [], _ :: _, _, _, hm => by cases hm
  | _ :: _, [], _, _, hm => by cases hm

def ivalBumpSigned (lawI : List (Ival × Ival × Ival)) (VI : Ival) (zInt tInt sgn : Int) : Option Ival := do
  let tv ← ivalBumpTV zInt tInt
  let zI : Ival := ⟨zInt, zInt⟩
  let tI : Ival := ⟨tInt, tInt⟩
  let t2I := tI.sq
  let el ← ivalBumpExpect zI tI t2I lawI
  let eb ← ivalGaussBump zI tI t2I (VI.divInt 2).neg VI
  let diff := el.sub eb
  let sdiff := if sgn < 0 then diff.neg else diff
  sdiv sdiff tv

lemma ivalBumpSigned_sound {lawI : List (Ival × Ival × Ival)} {law : List GaussComp}
    {VI R : Ival} {V : ℝ} {zInt tInt sgn : Int}
    (h : ivalBumpSigned lawI VI zInt tInt sgn = some R)
    (hlaw : AtomsMem lawI law) (hV : VI.mem V) :
    let s : ℝ := if sgn < 0 then -1 else 1
    R.mem (s * ((law.map fun g => g.w * gaussBump (toReal zInt) (toReal tInt) g.m g.v).sum -
                gaussBump (toReal zInt) (toReal tInt) (-V / 2) V) / bumpTV (toReal zInt) (toReal tInt)) ∧
    0 < toReal tInt := by
  intro s
  simp only [ivalBumpSigned, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨tv, htv, el, hel, eb, heb, h⟩
  obtain ⟨htv_m, _, ht_pos⟩ := ivalBumpTV_sound htv
  have hel_m := ivalBumpExpect_sound (mem_pt zInt) (mem_pt tInt) (Ival.sq_mem (mem_pt tInt)) hel hlaw
  have hmV : (VI.divInt 2).neg.mem (-V / 2) := by
    have := Ival.neg_mem (Ival.divInt_mem (d := 2) (by decide) hV)
    simpa [neg_div] using this
  have heb_m := ivalGaussBump_sound heb (mem_pt zInt) (mem_pt tInt) (Ival.sq_mem (mem_pt tInt)) hmV hV
  have hdiff_m := Ival.sub_mem hel_m heb_m
  have hsdiff_m : (if sgn < 0 then (el.sub eb).neg else el.sub eb).mem
      (s * ((law.map fun g => g.w * gaussBump (toReal zInt) (toReal tInt) g.m g.v).sum -
            gaussBump (toReal zInt) (toReal tInt) (-V / 2) V)) := by
    dsimp [s]; split_ifs
    · simpa using Ival.neg_mem hdiff_m
    · simpa using hdiff_m
  exact ⟨sdiv_sound h hsdiff_m htv_m, ht_pos⟩

/-- `Jet2` version of `gaussBump` and `bumpSigned` for 2nd-derivative curvature bounding! -/
def jetGaussBump (zJ tJ t2J mJ vJ : Jet2) : Option Jet2 := do
  let den := t2J.add vJ
  let rden ← jsqrt den
  let pref ← jdiv tJ rden
  let expo ← jdiv (mJ.sub zJ).sq (jsmul 2 den)
  let e ← jexp expo.neg
  return pref.mul e

lemma jetGaussBump_sound {zJ tJ t2J mJ vJ R : Jet2} {z t : ℝ} {m v : ℝ → ℝ} {S : Set ℝ}
    (h : jetGaussBump zJ tJ t2J mJ vJ = some R)
    (hz : SoundEx zJ (fun _ => z) S) (ht : SoundEx tJ (fun _ => t) S)
    (ht2 : SoundEx t2J (fun _ => t ^ 2) S) (hm : SoundEx mJ m S) (hv : SoundEx vJ v S) :
    SoundEx R (fun x => gaussBump z t (m x) (v x)) S := by
  simp only [jetGaussBump, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  rcases h with ⟨rden, hr, pref, hp, expo, hex, e, he, rfl⟩
  have hden := ht2.add hv
  have hr_s := (SoundEx.jsqrt hr hden).1
  have hp_s := SoundEx.jdiv hp ht hr_s
  have hex_s := SoundEx.jdiv hex (hm.sub hz).sq (hden.smul 2)
  have he_s := SoundEx.jexp he hex_s.neg
  have hmul := hp_s.mul he_s
  simpa [gaussBump, neg_div] using hmul

def JetAtomsSound : List (Jet2 × Jet2 × Jet2) → List ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) → Set ℝ → Prop
  | [], [], _ => True
  | (wJ, mJ, vJ) :: rs, (w, m, v) :: gs, S =>
    SoundEx wJ w S ∧ SoundEx mJ m S ∧ SoundEx vJ v S ∧ JetAtomsSound rs gs S
  | _, _, _ => False

def jetBumpExpect (zJ tJ t2J : Jet2) : List (Jet2 × Jet2 × Jet2) → Option Jet2
  | [] => some (Jet2.const Ival.zero)
  | (wJ, mJ, vJ) :: rest => do
    let gb ← jetGaussBump zJ tJ t2J mJ vJ
    let tail ← jetBumpExpect zJ tJ t2J rest
    return (wJ.mul gb).add tail

lemma jetBumpExpect_sound {zJ tJ t2J : Jet2} {z t : ℝ} {S : Set ℝ}
    (hz : SoundEx zJ (fun _ => z) S) (ht : SoundEx tJ (fun _ => t) S)
    (ht2 : SoundEx t2J (fun _ => t ^ 2) S) :
    ∀ {lawJ law R}, jetBumpExpect zJ tJ t2J lawJ = some R → JetAtomsSound lawJ law S →
      SoundEx R (fun x => (law.map fun g => g.1 x * gaussBump z t (g.2.1 x) (g.2.2 x)).sum) S
  | [], [], R, h, _ => by
    simp [jetBumpExpect] at h; subst h; exact SoundEx.const Ival.zero_mem
  | (wJ, mJ, vJ) :: rs, (w, m, v) :: gs, R, h, ⟨hw, hm, hv, hrest⟩ => by
    unfold jetBumpExpect at h
    cases hgb : jetGaussBump zJ tJ t2J mJ vJ with
    | none => simp [hgb] at h
    | some gb =>
      simp [hgb] at h
      cases htail : jetBumpExpect zJ tJ t2J rs with
      | none => simp [htail] at h
      | some tail =>
        simp [htail] at h; subst h
        have h1 := hw.mul (jetGaussBump_sound hgb hz ht ht2 hm hv)
        have h2 := jetBumpExpect_sound hz ht ht2 htail hrest
        simpa [List.map_cons, List.sum_cons] using h1.add h2
  | [], _ :: _, _, _, hm => by cases hm
  | _ :: _, [], _, _, hm => by cases hm

def jetBumpSigned (lawJ : List (Jet2 × Jet2 × Jet2)) (VJ : Jet2) (zInt tInt sgn : Int) : Option Jet2 := do
  let tv ← ivalBumpTV zInt tInt
  let zJ := Jet2.const ⟨zInt, zInt⟩
  let tJ := Jet2.const ⟨tInt, tInt⟩
  let t2J := tJ.sq
  let el ← jetBumpExpect zJ tJ t2J lawJ
  let eb ← jetGaussBump zJ tJ t2J (jdivInt VJ 2).neg VJ
  let diff := el.sub eb
  let sdiff := if sgn < 0 then diff.neg else diff
  jdiv sdiff (Jet2.const tv)

lemma jetBumpSigned_sound {lawJ : List (Jet2 × Jet2 × Jet2)}
    {law : List ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ))} {VJ R : Jet2} {V : ℝ → ℝ} {S : Set ℝ}
    {zInt tInt sgn : Int}
    (h : jetBumpSigned lawJ VJ zInt tInt sgn = some R)
    (hlaw : JetAtomsSound lawJ law S) (hV : SoundEx VJ V S) :
    let s : ℝ := if sgn < 0 then -1 else 1
    SoundEx R (fun x =>
      s * ((law.map fun g => g.1 x * gaussBump (toReal zInt) (toReal tInt) (g.2.1 x) (g.2.2 x)).sum -
           gaussBump (toReal zInt) (toReal tInt) (-V x / 2) (V x)) / bumpTV (toReal zInt) (toReal tInt)) S := by
  intro s
  simp only [jetBumpSigned, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨tv, htv, el, hel, eb, heb, h⟩
  obtain ⟨htv_m, _, _⟩ := ivalBumpTV_sound htv
  have hzS : SoundEx (Jet2.const ⟨zInt, zInt⟩) (fun _ => toReal zInt) S := SoundEx.const (mem_pt zInt)
  have htS : SoundEx (Jet2.const ⟨tInt, tInt⟩) (fun _ => toReal tInt) S := SoundEx.const (mem_pt tInt)
  have ht2S : SoundEx (Jet2.const ⟨tInt, tInt⟩).sq (fun _ => (toReal tInt) ^ 2) S := htS.sq
  have helS := jetBumpExpect_sound hzS htS ht2S hel hlaw
  have hmV : SoundEx (jdivInt VJ 2).neg (fun x => -V x / 2) S := by
    simpa [neg_div] using (hV.divInt (d := 2) (by decide)).neg
  have hebS := jetGaussBump_sound heb hzS htS ht2S hmV hV
  have hdiffS := helS.sub hebS
  have hsdiffS : SoundEx (if sgn < 0 then (el.sub eb).neg else el.sub eb)
      (fun x => s * ((law.map fun g => g.1 x * gaussBump (toReal zInt) (toReal tInt) (g.2.1 x) (g.2.2 x)).sum -
        gaussBump (toReal zInt) (toReal tInt) (-V x / 2) (V x))) S := by
    dsimp [s]; split_ifs
    · simpa using hdiffS.neg
    · simpa using hdiffS
  exact SoundEx.jdiv h hsdiffS (SoundEx.const htv_m)

/-! ### 5. Computable Uniform-in-`K` Call Curvature (`jetCallCurv`) + Soundness -/

def jetCallCurvComp (wJ FJ sJ : Jet2) : Option Ival :=
  let W := wJ.v; let dW := wJ.d1.iabs; let ddW := wJ.d2.iabs
  let F := FJ.v; let dF := FJ.d1.iabs; let ddF := FJ.d2.iabs
  let S := sJ.v; let dS := sJ.d1.iabs; let ddS := sJ.d2.iabs
  if fastBle 0 W.lo && fastBle 1 F.lo && fastBle 1 S.lo then do
    let t1 := ddW.mul F
    let t2 := Ival.smulInt 2 (dW.mul (dF.add ((I_TWO_FIFTHS.mul F).mul dS)))
    let c1 := ddF
    let c2 := (I_TWO_FIFTHS.mul F).mul ddS
    let qFS ← sdiv I_TWO_FIFTHS (F.mul S)
    let c3 := qFS.mul dF.sq
    let q4S ← sdiv Ival.one (Ival.smulInt 4 S)
    let c4 := ((Ival.smulInt 2 (I_TWO_FIFTHS.add q4S)).mul dF).mul dS
    let q3S ← sdiv I_THREE_TENTHS S
    let c5 := (F.mul (I_QUARTER.add q3S)).mul dS.sq
    let t3 := W.mul ((((c1.add c2).add c3).add c4).add c5)
    return (t1.add t2).add t3
  else none

lemma jetCallCurvComp_sound {wJ FJ sJ : Jet2} {M : Ival} {w F s : ℝ → ℝ} {Dom : Set ℝ}
    {K : ℝ} (hK : 0 < K)
    (h : jetCallCurvComp wJ FJ sJ = some M)
    (hw : SoundEx wJ w Dom) (hF : SoundEx FJ F Dom) (hs : SoundEx sJ s Dom) :
    ∃ d1 d2 : ℝ → ℝ, ∀ x ∈ Dom,
      HasDerivAt (fun y => w y * gCall (F y) (s y) K) (d1 x) x ∧
      HasDerivAt d1 (d2 x) x ∧ |d2 x| ≤ toReal M.hi := by
  simp only [jetCallCurvComp] at h
  split_ifs at h with hok
  simp only [Bool.and_eq_true, and_assoc, fastBle_eq, decide_eq_true_eq] at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  rcases h with ⟨qFS, hqFS, q4S, hq4S, q3S, hq3S, rfl⟩
  obtain ⟨w', w'', hwS⟩ := hw
  obtain ⟨F', F'', hFS⟩ := hF
  obtain ⟨s', s'', hsS⟩ := hs
  obtain ⟨d1, d2, hcd⟩ := gCall_comp_deriv2 hK
    (fun x hx => ⟨mem_nonneg_of_lo_nonneg (hwS x hx).1 hok.1, (hwS x hx).2.2.2.1, (hwS x hx).2.2.2.2⟩)
    (fun x hx => ⟨mem_pos_of_lo_pos (hFS x hx).1 (by omega), (hFS x hx).2.2.2.1, (hFS x hx).2.2.2.2⟩)
    (fun x hx => ⟨mem_pos_of_lo_pos (hsS x hx).1 (by omega), (hsS x hx).2.2.2.1, (hsS x hx).2.2.2.2⟩)
  refine ⟨d1, d2, fun x hx => ?_⟩
  obtain ⟨h1, h2, hcurv⟩ := hcd x hx
  refine ⟨h1, h2, hcurv.trans ?_⟩
  obtain ⟨mW, mdW, mddW, _, _⟩ := hwS x hx
  obtain ⟨mF, mdF, mddF, _, _⟩ := hFS x hx
  obtain ⟨mS, mdS, mddS, _, _⟩ := hsS x hx
  have maW' := Ival.iabs_mem mdW; have maW'' := Ival.iabs_mem mddW
  have maF' := Ival.iabs_mem mdF; have maF'' := Ival.iabs_mem mddF
  have maS' := Ival.iabs_mem mdS; have maS'' := Ival.iabs_mem mddS
  have ht1 := Ival.mul_mem maW'' mF
  have ht2 : (Ival.smulInt 2 (wJ.d1.iabs.mul (FJ.d1.iabs.add ((I_TWO_FIFTHS.mul FJ.v).mul sJ.d1.iabs)))).mem
      (2 * |w' x| * (|F' x| + (2 / 5 : ℝ) * F x * |s' x|)) := by
    simpa [mul_assoc] using Ival.smulInt_mem 2
      (Ival.mul_mem maW' (Ival.add_mem maF' (Ival.mul_mem (Ival.mul_mem I_TWO_FIFTHS_mem mF) maS')))
  have hc2 := Ival.mul_mem (Ival.mul_mem I_TWO_FIFTHS_mem mF) maS''
  have hqFS_m := sdiv_sound hqFS I_TWO_FIFTHS_mem (Ival.mul_mem mF mS)
  have hc3 : (qFS.mul FJ.d1.iabs.sq).mem ((2 / 5 : ℝ) / (F x * s x) * (F' x) ^ 2) := by
    simpa [sq_abs] using Ival.mul_mem hqFS_m (Ival.sq_mem maF')
  have hq4S_m : q4S.mem (1 / (4 * s x)) :=
    sdiv_sound hq4S Ival.one_mem (by simpa using Ival.smulInt_mem 4 mS)
  have hc4a : (Ival.smulInt 2 (I_TWO_FIFTHS.add q4S)).mem (2 * (2 / 5 + 1 / (4 * s x))) := by
    simpa using Ival.smulInt_mem 2 (Ival.add_mem I_TWO_FIFTHS_mem hq4S_m)
  have hc4 : (((Ival.smulInt 2 (I_TWO_FIFTHS.add q4S)).mul FJ.d1.iabs).mul sJ.d1.iabs).mem
      (2 * (2 / 5 + 1 / (4 * s x)) * |F' x| * |s' x|) :=
    Ival.mul_mem (Ival.mul_mem hc4a maF') maS'
  have hq3S_m : q3S.mem (3 / (10 * s x)) := by
    simpa [div_div] using sdiv_sound hq3S I_THREE_TENTHS_mem mS
  have hc5 : ((FJ.v.mul (I_QUARTER.add q3S)).mul sJ.d1.iabs.sq).mem
      (F x * (1 / 4 + 3 / (10 * s x)) * (s' x) ^ 2) := by
    simpa [sq_abs] using Ival.mul_mem (Ival.mul_mem mF (Ival.add_mem I_QUARTER_mem hq3S_m))
      (Ival.sq_mem maS')
  have ht3 := Ival.mul_mem mW
    (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem maF'' hc2) hc3) hc4) hc5)
  exact (Ival.add_mem (Ival.add_mem ht1 ht2) ht3).2

def jetCallCurv : List (Jet2 × Jet2 × Jet2) → Option Ival
  | [] => some Ival.zero
  | (wJ, FJ, sJ) :: rest => do
    let c ← jetCallCurvComp wJ FJ sJ
    let tail ← jetCallCurv rest
    return c.add tail

/-- Signed curvature sum: each component may enter with sign `+1` or `-1` (same `|d2|`). -/
lemma jetCallCurv_sound {K : ℝ} (hK : 0 < K) {Dom : Set ℝ} :
    ∀ {wfsJ : List (Jet2 × Jet2 × Jet2)} {wfs : List (ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ))} {M : Ival},
      jetCallCurv wfsJ = some M →
      (List.Forall₂ (fun (a : Jet2 × Jet2 × Jet2) (b : ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) =>
        |b.1| ≤ 1 ∧ SoundEx a.1 b.2.1 Dom ∧ SoundEx a.2.1 b.2.2.1 Dom ∧ SoundEx a.2.2 b.2.2.2 Dom)
        wfsJ wfs) →
      ∃ d1 d2 : ℝ → ℝ, ∀ x ∈ Dom,
        HasDerivAt (fun y => (wfs.map fun b => b.1 * (b.2.1 y * gCall (b.2.2.1 y) (b.2.2.2 y) K)).sum) (d1 x) x ∧
        HasDerivAt d1 (d2 x) x ∧ |d2 x| ≤ toReal M.hi
  | [], [], M, h, _ => by
    simp [jetCallCurv] at h; subst h
    refine ⟨fun _ => 0, fun _ => 0, fun x _ => ?_⟩
    simp [hasDerivAt_const, Ival.zero, toReal_zero]
  | (wJ, FJ, sJ) :: rs, (sg, w, F, s) :: gs, M, h, List.Forall₂.cons ⟨hsg, hw, hF, hs⟩ hrest => by
    simp only [jetCallCurv, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨c, hc, tail, htail, rfl⟩
    obtain ⟨d1a, d2a, ha⟩ := jetCallCurvComp_sound hK hc hw hF hs
    obtain ⟨d1b, d2b, hb⟩ := jetCallCurv_sound hK htail hrest
    refine ⟨fun y => sg * d1a y + d1b y, fun y => sg * d2a y + d2b y, fun x hx => ?_⟩
    obtain ⟨ha1, ha2, hab⟩ := ha x hx
    obtain ⟨hb1, hb2, hbb⟩ := hb x hx
    refine ⟨?_, (ha2.const_mul sg).add hb2, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact (ha1.const_mul sg).add hb1
    · calc |sg * d2a x + d2b x| ≤ |sg * d2a x| + |d2b x| := abs_add_le _ _
        _ = |sg| * |d2a x| + |d2b x| := by rw [abs_mul]
        _ ≤ 1 * toReal c.hi + toReal tail.hi :=
            add_le_add (mul_le_mul hsg hab (abs_nonneg _) zero_le_one) hbb
        _ = toReal (c.add tail).hi := by simp [Ival.add, toReal_add]

/-! ### 6. Variance Contraction for `supPricingError` and Law Call-Price Expansions -/

lemma multiScaleMeasure_isMartingaleLaw' {v u J : ℝ} (hv : 0 < v) (hvu : 0 ≤ v + u)
    (hv2 : 0 ≤ v - u / 2) :
    IsMartingaleLaw (multiScaleMeasure v (u / v) J) where
  prob := isProbabilityMeasure_add3_smul (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  integrable_exp := integrable_add3_smul (integrable_exp_gaussianReal _ _)
    (integrable_exp_gaussianReal _ _) (integrable_exp_gaussianReal _ _)
  integral_exp := by
    unfold multiScaleMeasure multiScaleDrift
    have h1 : v * (1 + u / v) = v + u := by field_simp [hv.ne']
    have h2 : v * (1 - u / v / 2) = v - u / 2 := by field_simp [hv.ne']
    rw [h1, h2, integral_add3_smul (by norm_num) (by norm_num) (by norm_num)
          (integrable_exp_gaussianReal _ _) (integrable_exp_gaussianReal _ _)
          (integrable_exp_gaussianReal _ _),
        integral_exp_gaussianReal, integral_exp_gaussianReal, integral_exp_gaussianReal,
        Real.coe_toNNReal v hv.le, Real.coe_toNNReal _ hvu, Real.coe_toNNReal _ hv2]
    set S := (1 / 2 : ℝ) * Real.exp (v / 2) +
      (1 / 4 : ℝ) * Real.exp (J + (v + u) / 2) +
      (1 / 4 : ℝ) * Real.exp (-(J / 2) + (v - u / 2) / 2)
    have hS : 0 < S := by positivity
    have e2 : -Real.log S + J + (v + u) / 2 = -Real.log S + (J + (v + u) / 2) := by ring
    have e3 : -Real.log S - J / 2 + (v - u / 2) / 2 =
        -Real.log S + (-(J / 2) + (v - u / 2) / 2) := by ring
    rw [e2, e3, Real.exp_add (-Real.log S), Real.exp_add (-Real.log S),
      Real.exp_add (-Real.log S), Real.exp_neg, Real.exp_log hS]
    have hfact :
        1 / 2 * (S⁻¹ * Real.exp (v / 2)) +
        1 / 4 * (S⁻¹ * Real.exp (J + (v + u) / 2)) +
        1 / 4 * (S⁻¹ * Real.exp (-(J / 2) + (v - u / 2) / 2)) = S⁻¹ * S := by
      simp only [S]; ring
    rw [hfact, inv_mul_cancel₀ hS.ne']

/-- Convolving a martingale law `μ` and its BS benchmark `bsMeasure V` by `bsMeasure h`
can only DECREASE `supPricingError`! -/
theorem supPricingError_conv_le {μ : Measure ℝ} (hμ : IsMartingaleLaw μ) (V h : NNReal) :
    supPricingError (fun S K => bsCall S K (V + h)) (μ ∗ bsMeasure h) ≤
      supPricingError (fun S K => bsCall S K V) μ := by
  have hC : IsArbitrageFreeCall (fun S K => bsCall S K V) :=
    callPrice_arbitrageFree (bsMeasure_isMartingaleLaw V)
  have hbdd : BddAbove {e : ℝ | ∃ K : ℝ, 0 < K ∧ e = |bsCall 1 K V - callPrice μ 1 K|} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hm := (callPrice_arbitrageFree hμ).1 1 k zero_lt_one hk
    have hc := hC.1 1 k zero_lt_one hk
    have h0 : 0 ≤ max (1 - k) 0 := le_max_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold supPricingError
  dsimp only
  refine csSup_le ⟨|bsCall 1 1 (V + h) - callPrice (μ ∗ bsMeasure h) 1 1|, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  have hbs : bsCall 1 K (V + h) = callPrice (bsMeasure V ∗ bsMeasure h) 1 K := by
    unfold bsCall; rw [bsMeasure_conv_bsMeasure]
  rw [hbs]
  refine sup_diff_conv_bsMeasure_le (bsMeasure_isMartingaleLaw V) hμ h ?_ hK
  intro K' hK'
  exact le_csSup hbdd ⟨K', hK', rfl⟩

lemma integrable_call_gaussianReal (m : ℝ) (v : NNReal) (K : ℝ) :
    Integrable (fun x : ℝ => max (1 * Real.exp x - K) 0) (gaussianReal m v) := by
  refine ((integrable_exp_gaussianReal m v).add (integrable_const |K|)).mono' ?_ ?_
  · exact (((continuous_const.mul Real.continuous_exp).sub continuous_const).max
      continuous_const).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hx : 1 * Real.exp x - K ≤ Real.exp x + |K| := by linarith [neg_le_abs K]
    exact max_le hx (add_nonneg (Real.exp_pos x).le (abs_nonneg K))

lemma callPrice_svMeasure {v η K : ℝ} :
    callPrice (svMeasure v η) 1 K =
      (1 / 2 : ℝ) * callPrice (gaussianReal (-(v * (1 - η)).toNNReal / 2) (v * (1 - η)).toNNReal) 1 K +
      (1 / 2 : ℝ) * callPrice (gaussianReal (-(v * (1 + η)).toNNReal / 2) (v * (1 + η)).toNNReal) 1 K := by
  unfold callPrice svMeasure bsMeasure
  exact integral_add_smul (by norm_num) (by norm_num)
    (integrable_call_gaussianReal _ _ _) (integrable_call_gaussianReal _ _ _)

lemma callPrice_svMeasure_eq_gCall {v a K : ℝ} (h1 : 0 < v - a) (h2 : 0 < v + a) (hv : 0 < v) :
    callPrice (svMeasure v (a / v)) 1 K =
      (1 / 2 : ℝ) * gCall 1 (Real.sqrt (v - a)) K +
      (1 / 2 : ℝ) * gCall 1 (Real.sqrt (v + a)) K := by
  rw [callPrice_svMeasure]
  have e1 : v * (1 - a / v) = v - a := by field_simp [hv.ne']
  have e2 : v * (1 + a / v) = v + a := by field_simp [hv.ne']
  rw [e1, e2]
  unfold gCall
  rw [Real.log_one, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le,
    Real.coe_toNNReal _ h1.le, Real.coe_toNNReal _ h2.le]
  simp only [zero_sub, neg_div]

lemma callPrice_jumpMeasure {v0 p J K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    callPrice (jumpMeasure v0 p J) 1 K =
      (1 - p) * callPrice (gaussianReal (jumpDrift v0 p J) v0.toNNReal) 1 K +
      p * callPrice (gaussianReal (jumpDrift v0 p J + J) v0.toNNReal) 1 K := by
  unfold callPrice jumpMeasure
  dsimp only
  exact integral_add_smul (by linarith) hp0
    (integrable_call_gaussianReal _ _ _) (integrable_call_gaussianReal _ _ _)

lemma callPrice_jumpMeasure_eq_gCall {v0 p J K : ℝ} (hv0 : 0 < v0) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    let S := (1 - p) + p * Real.exp J
    callPrice (jumpMeasure v0 p J) 1 K =
      (1 - p) * gCall S⁻¹ (Real.sqrt v0) K +
      p * gCall (Real.exp J / S) (Real.sqrt v0) K := by
  intro S
  have hS : 0 < S := by dsimp [S]; have : 0 ≤ p * Real.exp J := mul_nonneg hp0 (Real.exp_pos J).le; linarith
  rw [callPrice_jumpMeasure hp0 hp1.le]
  unfold gCall jumpDrift
  rw [Real.sq_sqrt hv0.le, Real.log_inv, Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp]
  congr 2 <;> congr 1 <;> congr 1 <;> dsimp [S] <;> ring

lemma callPrice_multiScaleMeasure {v η J K : ℝ} :
    callPrice (multiScaleMeasure v η J) 1 K =
      (1 / 2 : ℝ) * callPrice (gaussianReal (multiScaleDrift v η J) v.toNNReal) 1 K +
      (1 / 4 : ℝ) * callPrice (gaussianReal (multiScaleDrift v η J + J) (v * (1 + η)).toNNReal) 1 K +
      (1 / 4 : ℝ) * callPrice (gaussianReal (multiScaleDrift v η J - J / 2) (v * (1 - η / 2)).toNNReal) 1 K := by
  unfold callPrice multiScaleMeasure
  dsimp only
  exact integral_add3_smul (by norm_num) (by norm_num) (by norm_num)
    (integrable_call_gaussianReal _ _ _) (integrable_call_gaussianReal _ _ _)
    (integrable_call_gaussianReal _ _ _)

lemma callPrice_multiScaleMeasure_eq_gCall {v u x K : ℝ} (hv : 0 < v) (hvu : 0 < v + u)
    (hv2 : 0 < v - u / 2) :
    let e1 := Real.exp (v / 2)
    let e2 := Real.exp (-x + (v + u) / 2)
    let e3 := Real.exp (x / 2 + (v - u / 2) / 2)
    let S := (1 / 2 : ℝ) * e1 + (1 / 4 : ℝ) * e2 + (1 / 4 : ℝ) * e3
    callPrice (multiScaleMeasure v (u / v) (-x)) 1 K =
      (1 / 2 : ℝ) * gCall (e1 / S) (Real.sqrt v) K +
      (1 / 4 : ℝ) * gCall (e2 / S) (Real.sqrt (v + u)) K +
      (1 / 4 : ℝ) * gCall (e3 / S) (Real.sqrt (v - u / 2)) K := by
  intro e1 e2 e3 S
  have hS : 0 < S := by dsimp [S, e1, e2, e3]; positivity
  rw [callPrice_multiScaleMeasure]
  have heq1 : v * (1 + u / v) = v + u := by field_simp [hv.ne']
  have heq2 : v * (1 - u / v / 2) = v - u / 2 := by field_simp [hv.ne']
  unfold gCall multiScaleDrift
  rw [heq1, heq2, Real.sq_sqrt hv.le, Real.sq_sqrt hvu.le, Real.sq_sqrt hv2.le,
    Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_div (Real.exp_pos _).ne' hS.ne',
    Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp, Real.log_exp, Real.log_exp]
  have hS_eq : (1 / 2 : ℝ) * Real.exp (v / 2) + (1 / 4 : ℝ) * Real.exp (-x + (v + u) / 2) +
      (1 / 4 : ℝ) * Real.exp (-(-x / 2) + (v - u / 2) / 2) = S := by
    dsimp [S, e1, e2, e3]; ring_nf
  rw [hS_eq]
  congr 2 <;> congr 1 <;> congr 1 <;> ring

/-! ### 7. Shared `multiScaleMeasure` Interval & Jet Builders -/

def msLawIval (xI vI uI : Ival) : Option (List (Ival × Ival × Ival)) := do
  let v1 := vI
  let v2 := vI.add uI
  let v3 := vI.sub (uI.divInt 2)
  let e1 ← sexp (v1.divInt 2)
  let e2 ← sexp (xI.neg.add (v2.divInt 2))
  let e3 ← sexp ((xI.divInt 2).add (v3.divInt 2))
  let S := ((e1.divInt 2).add (e2.divInt 4)).add (e3.divInt 4)
  let lS ← slog S
  let d := lS.neg
  return [(I_HALF, d, v1), (I_QUARTER, d.sub xI, v2), (I_QUARTER, d.add (xI.divInt 2), v3)]

lemma msLawIval_sound {xI vI uI : Ival} {lawI : List (Ival × Ival × Ival)} {x v u : ℝ}
    (hv : 0 < v) (h : msLawIval xI vI uI = some lawI)
    (hx : xI.mem x) (hvI : vI.mem v) (hu : uI.mem u) :
    AtomsMem lawI
      [⟨1 / 2, multiScaleDrift v (u / v) (-x), v⟩,
       ⟨1 / 4, multiScaleDrift v (u / v) (-x) + (-x), v + u⟩,
       ⟨1 / 4, multiScaleDrift v (u / v) (-x) - (-x) / 2, v - u / 2⟩] := by
  simp only [msLawIval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  rcases h with ⟨e1, he1, e2, he2, e3, he3, lS, hlS, rfl⟩
  have hv2m : (vI.add uI).mem (v + u) := Ival.add_mem hvI hu
  have hv3m : (vI.sub (uI.divInt 2)).mem (v - u / 2) :=
    Ival.sub_mem hvI (by simpa using Ival.divInt_mem (d := 2) (by decide) hu)
  have he1m := (sexp_sound he1 (by simpa using Ival.divInt_mem (d := 2) (by decide) hvI)).1
  have he2m := (sexp_sound he2 (Ival.add_mem (Ival.neg_mem hx)
    (by simpa using Ival.divInt_mem (d := 2) (by decide) hv2m))).1
  have he3m := (sexp_sound he3 (Ival.add_mem (by simpa using Ival.divInt_mem (d := 2) (by decide) hx)
    (by simpa using Ival.divInt_mem (d := 2) (by decide) hv3m))).1
  have hSm : (((e1.divInt 2).add (e2.divInt 4)).add (e3.divInt 4)).mem ((1 / 2 : ℝ) * Real.exp (v / 2) +
      (1 / 4 : ℝ) * Real.exp (-x + (v + u) / 2) +
      (1 / 4 : ℝ) * Real.exp (-(-x / 2) + (v - u / 2) / 2)) := by
    have h1 : (e1.divInt 2).mem ((1 / 2 : ℝ) * Real.exp (v / 2)) := by
      simpa [div_eq_inv_mul] using Ival.divInt_mem (d := 2) (by decide) he1m
    have h2 : (e2.divInt 4).mem ((1 / 4 : ℝ) * Real.exp (-x + (v + u) / 2)) := by
      simpa [div_eq_inv_mul] using Ival.divInt_mem (d := 4) (by decide) he2m
    have h3 : (e3.divInt 4).mem ((1 / 4 : ℝ) * Real.exp (-(-x / 2) + (v - u / 2) / 2)) := by
      have := Ival.divInt_mem (d := 4) (by decide) he3m
      convert this using 1; ring_nf
    exact Ival.add_mem (Ival.add_mem h1 h2) h3
  have hd_m : lS.neg.mem (multiScaleDrift v (u / v) (-x)) := by
    unfold multiScaleDrift
    have h1 : v * (1 + u / v) = v + u := by field_simp [hv.ne']
    have h2 : v * (1 - u / v / 2) = v - u / 2 := by field_simp [hv.ne']
    rw [h1, h2]
    exact Ival.neg_mem (slog_sound hlS hSm).1
  refine ⟨I_HALF_mem, hd_m, hvI, I_QUARTER_mem, ?_, hv2m, I_QUARTER_mem, ?_, hv3m, trivial⟩
  · simpa [sub_eq_add_neg] using Ival.sub_mem hd_m hx
  · have := Ival.add_mem hd_m (by simpa using Ival.divInt_mem (d := 2) (by decide) hx)
    convert this using 1; ring

def msLawJet (xJ vJ uJ : Jet2) : Option (List (Jet2 × Jet2 × Jet2) × List (Jet2 × Jet2 × Jet2)) := do
  let v1 := vJ
  let v2 := vJ.add uJ
  let v3 := vJ.sub (jdivInt uJ 2)
  let e1 ← jexp (jdivInt v1 2)
  let e2 ← jexp (xJ.neg.add (jdivInt v2 2))
  let e3 ← jexp ((jdivInt xJ 2).add (jdivInt v3 2))
  let S := ((jdivInt e1 2).add (jdivInt e2 4)).add (jdivInt e3 4)
  let lS ← jlog S
  let d := lS.neg
  let F1 ← jdiv e1 S; let F2 ← jdiv e2 S; let F3 ← jdiv e3 S
  let s1 ← jsqrt v1; let s2 ← jsqrt v2; let s3 ← jsqrt v3
  return (
    [(Jet2.const I_HALF, d, v1),
     (Jet2.const I_QUARTER, d.sub xJ, v2),
     (Jet2.const I_QUARTER, d.add (jdivInt xJ 2), v3)],
    [(Jet2.const I_HALF, F1, s1),
     (Jet2.const I_QUARTER, F2, s2),
     (Jet2.const I_QUARTER, F3, s3)]
  )

lemma msLawJet_sound {xJ vJ uJ : Jet2}
    {lawJ wfsJ : List (Jet2 × Jet2 × Jet2)} {x v u : ℝ → ℝ} {Dom : Set ℝ}
    (hv_pos : ∀ z ∈ Dom, 0 < v z)
    (h : msLawJet xJ vJ uJ = some (lawJ, wfsJ))
    (hx : SoundEx xJ x Dom) (hv : SoundEx vJ v Dom) (hu : SoundEx uJ u Dom) :
    let e1 := fun z => Real.exp (v z / 2)
    let e2 := fun z => Real.exp (-x z + (v z + u z) / 2)
    let e3 := fun z => Real.exp (x z / 2 + (v z - u z / 2) / 2)
    let S := fun z => (1 / 2 : ℝ) * e1 z + (1 / 4 : ℝ) * e2 z + (1 / 4 : ℝ) * e3 z
    JetAtomsSound lawJ
      [(fun _ => 1 / 2, fun z => multiScaleDrift (v z) (u z / v z) (-x z), v),
       (fun _ => 1 / 4, fun z => multiScaleDrift (v z) (u z / v z) (-x z) + (-x z), fun z => v z + u z),
       (fun _ => 1 / 4, fun z => multiScaleDrift (v z) (u z / v z) (-x z) - (-x z) / 2, fun z => v z - u z / 2)] Dom ∧
    List.Forall₂ (fun (a : Jet2 × Jet2 × Jet2) (b : ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) =>
        |b.1| ≤ 1 ∧ SoundEx a.1 b.2.1 Dom ∧ SoundEx a.2.1 b.2.2.1 Dom ∧ SoundEx a.2.2 b.2.2.2 Dom)
      wfsJ
      [(-1, fun _ => 1 / 2, fun z => e1 z / S z, fun z => Real.sqrt (v z)),
       (-1, fun _ => 1 / 4, fun z => e2 z / S z, fun z => Real.sqrt (v z + u z)),
       (-1, fun _ => 1 / 4, fun z => e3 z / S z, fun z => Real.sqrt (v z - u z / 2))] := by
  intro e1 e2 e3 S
  simp only [msLawJet, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨e1J, he1, e2J, he2, e3J, he3, lS, hlS, F1, hF1, F2, hF2, F3, hF3,
    s1, hs1, s2, hs2, s3, hs3, rfl, rfl⟩
  have hv2S := hv.add hu
  have hv3S := hv.sub (hu.divInt (d := 2) (by decide))
  have he1S : SoundEx e1J e1 Dom :=
    SoundEx.jexp he1 (by simpa using hv.divInt (d := 2) (by decide))
  have he2S : SoundEx e2J e2 Dom :=
    SoundEx.jexp he2 (hx.neg.add (by simpa using hv2S.divInt (d := 2) (by decide)))
  have hx2S : SoundEx (jdivInt xJ 2) (fun z => x z / 2) Dom := by
    simpa using hx.divInt (d := 2) (by decide)
  have hv32S : SoundEx (jdivInt (vJ.sub (jdivInt uJ 2)) 2) (fun z => (v z - u z / 2) / 2) Dom := by
    simpa using hv3S.divInt (d := 2) (by decide)
  have he3S : SoundEx e3J e3 Dom := SoundEx.jexp he3 (hx2S.add hv32S)
  have hSS : SoundEx (((jdivInt e1J 2).add (jdivInt e2J 4)).add (jdivInt e3J 4)) S Dom := by
    have a1 : SoundEx (jdivInt e1J 2) (fun z => (1 / 2 : ℝ) * e1 z) Dom := by
      simpa [div_eq_inv_mul] using he1S.divInt (d := 2) (by decide)
    have a2 : SoundEx (jdivInt e2J 4) (fun z => (1 / 4 : ℝ) * e2 z) Dom := by
      simpa [div_eq_inv_mul] using he2S.divInt (d := 4) (by decide)
    have a3 : SoundEx (jdivInt e3J 4) (fun z => (1 / 4 : ℝ) * e3 z) Dom := by
      simpa [div_eq_inv_mul] using he3S.divInt (d := 4) (by decide)
    exact (a1.add a2).add a3
  have hdS : SoundEx lS.neg (fun z => multiScaleDrift (v z) (u z / v z) (-x z)) Dom := by
    have hlogS := (SoundEx.jlog hlS hSS).neg
    obtain ⟨f', f'', hs⟩ := hlogS
    refine ⟨f', f'', fun z hz => ?_⟩
    obtain ⟨m1, m2, m3, hd1, hd2⟩ := hs z hz
    have hveq : (fun y => multiScaleDrift (v y) (u y / v y) (-x y)) =ᶠ[nhds z]
        fun y => -Real.log (S y) := by
      obtain ⟨_, _, hvs⟩ := hv
      have hcont : ContinuousAt v z := (hvs z hz).2.2.2.1.continuousAt
      filter_upwards [hcont.eventually (lt_mem_nhds (hv_pos z hz))] with y hy
      unfold multiScaleDrift
      have h1 : v y * (1 + u y / v y) = v y + u y := by field_simp [hy.ne']
      have h2 : v y * (1 - u y / v y / 2) = v y - u y / 2 := by field_simp [hy.ne']
      rw [h1, h2]
      congr 1; dsimp [S, e1, e2, e3]; ring_nf
    have hz_eq : multiScaleDrift (v z) (u z / v z) (-x z) = -Real.log (S z) :=
      hveq.self_of_nhds
    exact ⟨by dsimp only; rwa [hz_eq], m2, m3, hd1.congr_of_eventuallyEq hveq, hd2⟩
  refine ⟨?_, ?_⟩
  · refine ⟨SoundEx.const I_HALF_mem, hdS, hv,
            SoundEx.const I_QUARTER_mem, ?_, hv2S,
            SoundEx.const I_QUARTER_mem, ?_, hv3S, trivial⟩
    · simpa [sub_eq_add_neg] using hdS.sub hx
    · have := hdS.add (by simpa using hx.divInt (d := 2) (by decide))
      convert this using 1; ext z; ring
  · refine List.Forall₂.cons ⟨by norm_num, SoundEx.const I_HALF_mem,
        SoundEx.jdiv hF1 he1S hSS, (SoundEx.jsqrt hs1 hv).1⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, SoundEx.const I_QUARTER_mem,
        SoundEx.jdiv hF2 he2S hSS, (SoundEx.jsqrt hs2 hv2S).1⟩ ?_
    refine List.Forall₂.cons ⟨by norm_num, SoundEx.const I_QUARTER_mem,
        SoundEx.jdiv hF3 he3S hSS, (SoundEx.jsqrt hs3 hv3S).1⟩ List.Forall₂.nil

/-- Lightweight `msLawJet` computing ONLY the call-curvature weights/forwards/vols (zero `jlog`!). -/
def msLawJetWfs (xJ vJ uJ : Jet2) : Option (List (Jet2 × Jet2 × Jet2)) := do
  let v1 := vJ
  let v2 := vJ.add uJ
  let v3 := vJ.sub (jdivInt uJ 2)
  let e1 ← jexp (jdivInt v1 2)
  let e2 ← jexp (xJ.neg.add (jdivInt v2 2))
  let e3 ← jexp ((jdivInt xJ 2).add (jdivInt v3 2))
  let S := ((jdivInt e1 2).add (jdivInt e2 4)).add (jdivInt e3 4)
  let F1 ← jdiv e1 S; let F2 ← jdiv e2 S; let F3 ← jdiv e3 S
  let s1 ← jsqrt v1; let s2 ← jsqrt v2; let s3 ← jsqrt v3
  return [(Jet2.const I_HALF, F1, s1), (Jet2.const I_QUARTER, F2, s2), (Jet2.const I_QUARTER, F3, s3)]

lemma msLawJetWfs_sound {xJ vJ uJ : Jet2}
    {wfsJ : List (Jet2 × Jet2 × Jet2)} {x v u : ℝ → ℝ} {Dom : Set ℝ}
    (h : msLawJetWfs xJ vJ uJ = some wfsJ)
    (hx : SoundEx xJ x Dom) (hv : SoundEx vJ v Dom) (hu : SoundEx uJ u Dom) :
    let e1 := fun z => Real.exp (v z / 2)
    let e2 := fun z => Real.exp (-x z + (v z + u z) / 2)
    let e3 := fun z => Real.exp (x z / 2 + (v z - u z / 2) / 2)
    let S := fun z => (1 / 2 : ℝ) * e1 z + (1 / 4 : ℝ) * e2 z + (1 / 4 : ℝ) * e3 z
    List.Forall₂ (fun (a : Jet2 × Jet2 × Jet2) (b : ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) =>
        |b.1| ≤ 1 ∧ SoundEx a.1 b.2.1 Dom ∧ SoundEx a.2.1 b.2.2.1 Dom ∧ SoundEx a.2.2 b.2.2.2 Dom)
      wfsJ
      [(-1, fun _ => 1 / 2, fun z => e1 z / S z, fun z => Real.sqrt (v z)),
       (-1, fun _ => 1 / 4, fun z => e2 z / S z, fun z => Real.sqrt (v z + u z)),
       (-1, fun _ => 1 / 4, fun z => e3 z / S z, fun z => Real.sqrt (v z - u z / 2))] := by
  intro e1 e2 e3 S
  simp only [msLawJetWfs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  rcases h with ⟨e1J, he1, e2J, he2, e3J, he3, F1, hF1, F2, hF2, F3, hF3,
    s1, hs1, s2, hs2, s3, hs3, rfl⟩
  have hv2S := hv.add hu
  have hv3S := hv.sub (hu.divInt (d := 2) (by decide))
  have he1S : SoundEx e1J e1 Dom := SoundEx.jexp he1 (by simpa using hv.divInt (d := 2) (by decide))
  have he2S : SoundEx e2J e2 Dom :=
    SoundEx.jexp he2 (hx.neg.add (by simpa using hv2S.divInt (d := 2) (by decide)))
  have hx2S : SoundEx (jdivInt xJ 2) (fun z => x z / 2) Dom := by simpa using hx.divInt (d := 2) (by decide)
  have hv32S : SoundEx (jdivInt (vJ.sub (jdivInt uJ 2)) 2) (fun z => (v z - u z / 2) / 2) Dom := by
    simpa using hv3S.divInt (d := 2) (by decide)
  have he3S : SoundEx e3J e3 Dom := SoundEx.jexp he3 (hx2S.add hv32S)
  have hSS : SoundEx (((jdivInt e1J 2).add (jdivInt e2J 4)).add (jdivInt e3J 4)) S Dom := by
    have a1 : SoundEx (jdivInt e1J 2) (fun z => (1 / 2 : ℝ) * e1 z) Dom := by
      simpa [div_eq_inv_mul] using he1S.divInt (d := 2) (by decide)
    have a2 : SoundEx (jdivInt e2J 4) (fun z => (1 / 4 : ℝ) * e2 z) Dom := by
      simpa [div_eq_inv_mul] using he2S.divInt (d := 4) (by decide)
    have a3 : SoundEx (jdivInt e3J 4) (fun z => (1 / 4 : ℝ) * e3 z) Dom := by
      simpa [div_eq_inv_mul] using he3S.divInt (d := 4) (by decide)
    exact (a1.add a2).add a3
  refine List.Forall₂.cons ⟨by norm_num, SoundEx.const I_HALF_mem,
      SoundEx.jdiv hF1 he1S hSS, (SoundEx.jsqrt hs1 hv).1⟩ ?_
  refine List.Forall₂.cons ⟨by norm_num, SoundEx.const I_QUARTER_mem,
      SoundEx.jdiv hF2 he2S hSS, (SoundEx.jsqrt hs2 hv2S).1⟩ ?_
  refine List.Forall₂.cons ⟨by norm_num, SoundEx.const I_QUARTER_mem,
      SoundEx.jdiv hF3 he3S hSS, (SoundEx.jsqrt hs3 hv3S).1⟩ List.Forall₂.nil

/-- Lightweight `msLawJet` computing ONLY the bump atoms (zero `jdiv`, zero `jsqrt`!). -/
def msLawJetAtoms (xJ vJ uJ : Jet2) : Option (List (Jet2 × Jet2 × Jet2)) := do
  let v1 := vJ
  let v2 := vJ.add uJ
  let v3 := vJ.sub (jdivInt uJ 2)
  let e1 ← jexp (jdivInt v1 2)
  let e2 ← jexp (xJ.neg.add (jdivInt v2 2))
  let e3 ← jexp ((jdivInt xJ 2).add (jdivInt v3 2))
  let S := ((jdivInt e1 2).add (jdivInt e2 4)).add (jdivInt e3 4)
  let lS ← jlog S
  let d := lS.neg
  return [(Jet2.const I_HALF, d, v1), (Jet2.const I_QUARTER, d.sub xJ, v2),
    (Jet2.const I_QUARTER, d.add (jdivInt xJ 2), v3)]

lemma msLawJetAtoms_sound {xJ vJ uJ : Jet2}
    {lawJ : List (Jet2 × Jet2 × Jet2)} {x v u : ℝ → ℝ} {Dom : Set ℝ}
    (hv_pos : ∀ z ∈ Dom, 0 < v z)
    (h : msLawJetAtoms xJ vJ uJ = some lawJ)
    (hx : SoundEx xJ x Dom) (hv : SoundEx vJ v Dom) (hu : SoundEx uJ u Dom) :
    JetAtomsSound lawJ
      [(fun _ => 1 / 2, fun z => multiScaleDrift (v z) (u z / v z) (-x z), v),
       (fun _ => 1 / 4, fun z => multiScaleDrift (v z) (u z / v z) (-x z) + (-x z), fun z => v z + u z),
       (fun _ => 1 / 4, fun z => multiScaleDrift (v z) (u z / v z) (-x z) - (-x z) / 2, fun z => v z - u z / 2)] Dom := by
  let e1 := fun z => Real.exp (v z / 2)
  let e2 := fun z => Real.exp (-x z + (v z + u z) / 2)
  let e3 := fun z => Real.exp (x z / 2 + (v z - u z / 2) / 2)
  let S := fun z => (1 / 2 : ℝ) * e1 z + (1 / 4 : ℝ) * e2 z + (1 / 4 : ℝ) * e3 z
  simp only [msLawJetAtoms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  rcases h with ⟨e1J, he1, e2J, he2, e3J, he3, lS, hlS, rfl⟩
  have hv2S := hv.add hu
  have hv3S := hv.sub (hu.divInt (d := 2) (by decide))
  have he1S : SoundEx e1J e1 Dom := SoundEx.jexp he1 (by simpa using hv.divInt (d := 2) (by decide))
  have he2S : SoundEx e2J e2 Dom :=
    SoundEx.jexp he2 (hx.neg.add (by simpa using hv2S.divInt (d := 2) (by decide)))
  have hx2S : SoundEx (jdivInt xJ 2) (fun z => x z / 2) Dom := by simpa using hx.divInt (d := 2) (by decide)
  have hv32S : SoundEx (jdivInt (vJ.sub (jdivInt uJ 2)) 2) (fun z => (v z - u z / 2) / 2) Dom := by
    simpa using hv3S.divInt (d := 2) (by decide)
  have he3S : SoundEx e3J e3 Dom := SoundEx.jexp he3 (hx2S.add hv32S)
  have hSS : SoundEx (((jdivInt e1J 2).add (jdivInt e2J 4)).add (jdivInt e3J 4)) S Dom := by
    have a1 : SoundEx (jdivInt e1J 2) (fun z => (1 / 2 : ℝ) * e1 z) Dom := by
      simpa [div_eq_inv_mul] using he1S.divInt (d := 2) (by decide)
    have a2 : SoundEx (jdivInt e2J 4) (fun z => (1 / 4 : ℝ) * e2 z) Dom := by
      simpa [div_eq_inv_mul] using he2S.divInt (d := 4) (by decide)
    have a3 : SoundEx (jdivInt e3J 4) (fun z => (1 / 4 : ℝ) * e3 z) Dom := by
      simpa [div_eq_inv_mul] using he3S.divInt (d := 4) (by decide)
    exact (a1.add a2).add a3
  have hdS : SoundEx lS.neg (fun z => multiScaleDrift (v z) (u z / v z) (-x z)) Dom := by
    have hlogS := (SoundEx.jlog hlS hSS).neg
    obtain ⟨f', f'', hs⟩ := hlogS
    refine ⟨f', f'', fun z hz => ?_⟩
    obtain ⟨m1, m2, m3, hd1, hd2⟩ := hs z hz
    have hveq : (fun y => multiScaleDrift (v y) (u y / v y) (-x y)) =ᶠ[nhds z]
        fun y => -Real.log (S y) := by
      obtain ⟨_, _, hvs⟩ := hv
      have hcont : ContinuousAt v z := (hvs z hz).2.2.2.1.continuousAt
      filter_upwards [hcont.eventually (lt_mem_nhds (hv_pos z hz))] with y hy
      unfold multiScaleDrift
      have h1 : v y * (1 + u y / v y) = v y + u y := by field_simp [hy.ne']
      have h2 : v y * (1 - u y / v y / 2) = v y - u y / 2 := by field_simp [hy.ne']
      rw [h1, h2]
      congr 1; dsimp [S, e1, e2, e3]; ring_nf
    have hz_eq : multiScaleDrift (v z) (u z / v z) (-x z) = -Real.log (S z) := hveq.self_of_nhds
    exact ⟨by dsimp only; rwa [hz_eq], m2, m3, hd1.congr_of_eventuallyEq hveq, hd2⟩
  refine ⟨SoundEx.const I_HALF_mem, hdS, hv,
          SoundEx.const I_QUARTER_mem, ?_, hv2S,
          SoundEx.const I_QUARTER_mem, ?_, hv3S, trivial⟩
  · simpa [sub_eq_add_neg] using hdS.sub hx
  · have := hdS.add (by simpa using hx.divInt (d := 2) (by decide))
    convert this using 1; ext z; ring


/-! ### 8. Precomputed-TV Bump Evaluators and Shared-Drift MS Law Helpers -/

def ivalBumpSignedTV (lawI : List (Ival × Ival × Ival)) (VI tv : Ival) (zInt tInt sgn : Int) : Option Ival := do
  let zI : Ival := ⟨zInt, zInt⟩
  let tI : Ival := ⟨tInt, tInt⟩
  let t2I := tI.sq
  let el ← ivalBumpExpect zI tI t2I lawI
  let eb ← ivalGaussBump zI tI t2I (VI.divInt 2).neg VI
  let diff := el.sub eb
  let sdiff := if fastBle sgn (-1) then diff.neg else diff
  sdiv sdiff tv

lemma ivalBumpSignedTV_sound {lawI : List (Ival × Ival × Ival)} {law : List GaussComp}
    {VI tv R : Ival} {V : ℝ} {zInt tInt sgn : Int}
    (htv : tv.mem (bumpTV (toReal zInt) (toReal tInt)))
    (h : ivalBumpSignedTV lawI VI tv zInt tInt sgn = some R)
    (hlaw : AtomsMem lawI law) (hV : VI.mem V) :
    let s : ℝ := if sgn < 0 then -1 else 1
    R.mem (s * ((law.map fun g => g.w * gaussBump (toReal zInt) (toReal tInt) g.m g.v).sum -
                gaussBump (toReal zInt) (toReal tInt) (-V / 2) V) / bumpTV (toReal zInt) (toReal tInt)) := by
  intro s
  simp only [ivalBumpSignedTV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨el, hel, eb, heb, h⟩
  have hel_m := ivalBumpExpect_sound (mem_pt zInt) (mem_pt tInt) (Ival.sq_mem (mem_pt tInt)) hel hlaw
  have hmV : (VI.divInt 2).neg.mem (-V / 2) := by
    have := Ival.neg_mem (Ival.divInt_mem (d := 2) (by decide) hV)
    simpa [neg_div] using this
  have heb_m := ivalGaussBump_sound heb (mem_pt zInt) (mem_pt tInt) (Ival.sq_mem (mem_pt tInt)) hmV hV
  have hdiff_m := Ival.sub_mem hel_m heb_m
  have hsdiff_m : (if fastBle sgn (-1) then (el.sub eb).neg else el.sub eb).mem
      (s * ((law.map fun g => g.w * gaussBump (toReal zInt) (toReal tInt) g.m g.v).sum -
            gaussBump (toReal zInt) (toReal tInt) (-V / 2) V)) := by
    dsimp [s]; rw [fastBle_eq]
    by_cases hneg : sgn < 0
    · have hle : sgn ≤ -1 := by omega
      simp only [decide_eq_true hle, ↓reduceIte, if_pos hneg]
      simpa using Ival.neg_mem hdiff_m
    · have hge : ¬ (sgn ≤ -1) := by omega
      simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, if_neg hneg]
      simpa using hdiff_m
  exact sdiv_sound h hsdiff_m htv

def jetBumpSignedTV (lawJ : List (Jet2 × Jet2 × Jet2)) (VJ : Jet2) (tv : Ival) (zInt tInt sgn : Int) : Option Jet2 := do
  let zJ := Jet2.const ⟨zInt, zInt⟩
  let tJ := Jet2.const ⟨tInt, tInt⟩
  let t2J := tJ.sq
  let el ← jetBumpExpect zJ tJ t2J lawJ
  let eb ← jetGaussBump zJ tJ t2J (jdivInt VJ 2).neg VJ
  let diff := el.sub eb
  let sdiff := if fastBle sgn (-1) then diff.neg else diff
  jdiv sdiff (Jet2.const tv)

lemma jetBumpSignedTV_sound {lawJ : List (Jet2 × Jet2 × Jet2)}
    {law : List ((ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ))} {VJ R : Jet2} {tv : Ival} {V : ℝ → ℝ} {S : Set ℝ}
    {zInt tInt sgn : Int}
    (htv : tv.mem (bumpTV (toReal zInt) (toReal tInt)))
    (h : jetBumpSignedTV lawJ VJ tv zInt tInt sgn = some R)
    (hlaw : JetAtomsSound lawJ law S) (hV : SoundEx VJ V S) :
    let s : ℝ := if sgn < 0 then -1 else 1
    SoundEx R (fun x =>
      s * ((law.map fun g => g.1 x * gaussBump (toReal zInt) (toReal tInt) (g.2.1 x) (g.2.2 x)).sum -
           gaussBump (toReal zInt) (toReal tInt) (-V x / 2) (V x)) / bumpTV (toReal zInt) (toReal tInt)) S := by
  intro s
  simp only [jetBumpSignedTV, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨el, hel, eb, heb, h⟩
  have hzS : SoundEx (Jet2.const ⟨zInt, zInt⟩) (fun _ => toReal zInt) S := SoundEx.const (mem_pt zInt)
  have htS : SoundEx (Jet2.const ⟨tInt, tInt⟩) (fun _ => toReal tInt) S := SoundEx.const (mem_pt tInt)
  have ht2S : SoundEx (Jet2.const ⟨tInt, tInt⟩).sq (fun _ => (toReal tInt) ^ 2) S := htS.sq
  have helS := jetBumpExpect_sound hzS htS ht2S hel hlaw
  have hmV : SoundEx (jdivInt VJ 2).neg (fun x => -V x / 2) S := by
    simpa [neg_div] using (hV.divInt (d := 2) (by decide)).neg
  have hebS := jetGaussBump_sound heb hzS htS ht2S hmV hV
  have hdiffS := helS.sub hebS
  have hsdiffS : SoundEx (if fastBle sgn (-1) then (el.sub eb).neg else el.sub eb)
      (fun x => s * ((law.map fun g => g.1 x * gaussBump (toReal zInt) (toReal tInt) (g.2.1 x) (g.2.2 x)).sum -
        gaussBump (toReal zInt) (toReal tInt) (-V x / 2) (V x))) S := by
    dsimp [s]; rw [fastBle_eq]
    by_cases hneg : sgn < 0
    · have hle : sgn ≤ -1 := by omega
      simp only [decide_eq_true hle, ↓reduceIte, if_pos hneg]
      simpa using hdiffS.neg
    · have hge : ¬ (sgn ≤ -1) := by omega
      simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, if_neg hneg]
      simpa using hdiffS
  exact SoundEx.jdiv h hsdiffS (SoundEx.const htv)

/-- Exact variance-shift identity for `multiScaleDrift`: eliminates all `exp`/`log` at `v1`! -/
lemma multiScaleDrift_shift {v0 v1 u x : ℝ} (hv0 : 0 < v0) (hv1 : 0 < v1) :
    multiScaleDrift v1 (u / v1) (-x) = multiScaleDrift v0 (u / v0) (-x) - (v1 - v0) / 2 := by
  unfold multiScaleDrift
  have h1 : v1 * (1 + u / v1) = v1 + u := by field_simp [hv1.ne']
  have h2 : v1 * (1 - u / v1 / 2) = v1 - u / 2 := by field_simp [hv1.ne']
  have h3 : v0 * (1 + u / v0) = v0 + u := by field_simp [hv0.ne']
  have h4 : v0 * (1 - u / v0 / 2) = v0 - u / 2 := by field_simp [hv0.ne']
  rw [h1, h2, h3, h4]
  set S0 := (1 / 2 : ℝ) * Real.exp (v0 / 2) + (1 / 4 : ℝ) * Real.exp (-x + (v0 + u) / 2) +
      (1 / 4 : ℝ) * Real.exp (-(-x / 2) + (v0 - u / 2) / 2)
  have hS0 : 0 < S0 := by dsimp [S0]; positivity
  have hfac : (1 / 2 : ℝ) * Real.exp (v1 / 2) + (1 / 4 : ℝ) * Real.exp (-x + (v1 + u) / 2) +
      (1 / 4 : ℝ) * Real.exp (-(-x / 2) + (v1 - u / 2) / 2) =
      Real.exp ((v1 - v0) / 2) * S0 := by
    dsimp [S0]
    have e1 : Real.exp (v1 / 2) = Real.exp ((v1 - v0) / 2) * Real.exp (v0 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-x + (v1 + u) / 2) = Real.exp ((v1 - v0) / 2) * Real.exp (-x + (v0 + u) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(-x / 2) + (v1 - u / 2) / 2) = Real.exp ((v1 - v0) / 2) * Real.exp (-(-x / 2) + (v0 - u / 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, e3]; ring
  rw [hfac, Real.log_mul (Real.exp_pos _).ne' hS0.ne', Real.log_exp]; ring

/-- Single-pass `msLawIval` for both `v0` and `v1` (ZERO `exp`/`log` at `v1`!). -/
def msLawIvalPair (xI v0I v1I uI : Ival) :
    Option (List (Ival × Ival × Ival) × List (Ival × Ival × Ival)) := do
  let v2_0 := v0I.add uI
  let v3_0 := v0I.sub (uI.divInt 2)
  let e1 ← sexp (v0I.divInt 2)
  let e2 ← sexp (xI.neg.add (v2_0.divInt 2))
  let e3 ← sexp ((xI.divInt 2).add (v3_0.divInt 2))
  let S := ((e1.divInt 2).add (e2.divInt 4)).add (e3.divInt 4)
  let lS ← slog S
  let d0 := lS.neg
  let d1 := d0.sub ((v1I.sub v0I).divInt 2)
  let x2 := xI.divInt 2
  return (
    [(I_HALF, d0, v0I), (I_QUARTER, d0.sub xI, v2_0), (I_QUARTER, d0.add x2, v3_0)],
    [(I_HALF, d1, v1I), (I_QUARTER, d1.sub xI, v1I.add uI), (I_QUARTER, d1.add x2, v1I.sub (uI.divInt 2))]
  )

lemma msLawIvalPair_sound {xI v0I v1I uI : Ival}
    {law0 law1 : List (Ival × Ival × Ival)} {x v0 v1 u : ℝ}
    (hv0 : 0 < v0) (hv1 : 0 < v1)
    (h : msLawIvalPair xI v0I v1I uI = some (law0, law1))
    (hx : xI.mem x) (hv0I : v0I.mem v0) (hv1I : v1I.mem v1) (hu : uI.mem u) :
    AtomsMem law0
      [⟨1 / 2, multiScaleDrift v0 (u / v0) (-x), v0⟩,
       ⟨1 / 4, multiScaleDrift v0 (u / v0) (-x) + (-x), v0 + u⟩,
       ⟨1 / 4, multiScaleDrift v0 (u / v0) (-x) - (-x) / 2, v0 - u / 2⟩] ∧
    AtomsMem law1
      [⟨1 / 2, multiScaleDrift v1 (u / v1) (-x), v1⟩,
       ⟨1 / 4, multiScaleDrift v1 (u / v1) (-x) + (-x), v1 + u⟩,
       ⟨1 / 4, multiScaleDrift v1 (u / v1) (-x) - (-x) / 2, v1 - u / 2⟩] := by
  simp only [msLawIvalPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨e1, he1, e2, he2, e3, he3, lS, hlS, rfl, rfl⟩
  have hms0 : msLawIval xI v0I uI = some
      [(I_HALF, lS.neg, v0I), (I_QUARTER, lS.neg.sub xI, v0I.add uI),
       (I_QUARTER, lS.neg.add (xI.divInt 2), v0I.sub (uI.divInt 2))] := by
    simp [msLawIval, he1, he2, he3, hlS]
  have h0 := msLawIval_sound hv0 hms0 hx hv0I hu
  refine ⟨h0, ?_⟩
  have hd0 : lS.neg.mem (multiScaleDrift v0 (u / v0) (-x)) := h0.2.1
  have hd1 : (lS.neg.sub ((v1I.sub v0I).divInt 2)).mem (multiScaleDrift v1 (u / v1) (-x)) := by
    rw [multiScaleDrift_shift hv0 hv1]
    exact Ival.sub_mem hd0 (by simpa using Ival.divInt_mem (d := 2) (by decide) (Ival.sub_mem hv1I hv0I))
  refine ⟨I_HALF_mem, hd1, hv1I, I_QUARTER_mem, ?_, Ival.add_mem hv1I hu,
          I_QUARTER_mem, ?_, Ival.sub_mem hv1I (by simpa using Ival.divInt_mem (d := 2) (by decide) hu), trivial⟩
  · simpa [sub_eq_add_neg] using Ival.sub_mem hd1 hx
  · have := Ival.add_mem hd1 (by simpa using Ival.divInt_mem (d := 2) (by decide) hx)
    convert this using 1; ring

/-- Single-pass `msLawJet` computing BOTH `wfs0` (at `v0`) AND `atoms1` (at `v1`) with ONLY 3 `jexp` + 1 `jlog` + 1 `jinv`! -/
def msLawJetPair (xJ v0J v1J uJ : Jet2) :
    Option (List (Jet2 × Jet2 × Jet2) × List (Jet2 × Jet2 × Jet2)) := do
  let v2_0 := v0J.add uJ
  let v3_0 := v0J.sub (jdivInt uJ 2)
  let e1 ← jexp (jdivInt v0J 2)
  let e2 ← jexp (xJ.neg.add (jdivInt v2_0 2))
  let e3 ← jexp ((jdivInt xJ 2).add (jdivInt v3_0 2))
  let S := ((jdivInt e1 2).add (jdivInt e2 4)).add (jdivInt e3 4)
  let lS ← jlog S
  let d1 := lS.neg.sub (jdivInt (v1J.sub v0J) 2)
  let invS ← jinv S
  let F1 := e1.mul invS; let F2 := e2.mul invS; let F3 := e3.mul invS
  let s1 ← jsqrt v0J; let s2 ← jsqrt v2_0; let s3 ← jsqrt v3_0
  let x2 := jdivInt xJ 2
  return (
    [(Jet2.const I_HALF, F1, s1), (Jet2.const I_QUARTER, F2, s2), (Jet2.const I_QUARTER, F3, s3)],
    [(Jet2.const I_HALF, d1, v1J), (Jet2.const I_QUARTER, d1.sub xJ, v1J.add uJ),
     (Jet2.const I_QUARTER, d1.add x2, v1J.sub (jdivInt uJ 2))]
  )

lemma msLawJetPair_sound {xJ v0J v1J uJ : Jet2}
    {wfs0J law1J : List (Jet2 × Jet2 × Jet2)} {x v0 v1 u : ℝ → ℝ} {Dom : Set ℝ}
    (hv0_pos : ∀ z ∈ Dom, 0 < v0 z) (hv1_pos : ∀ z ∈ Dom, 0 < v1 z)
    (h : msLawJetPair xJ v0J v1J uJ = some (wfs0J, law1J))
    (hx : SoundEx xJ x Dom) (hv0 : SoundEx v0J v0 Dom) (hv1 : SoundEx v1J v1 Dom) (hu : SoundEx uJ u Dom) :
    let e1 := fun z => Real.exp (v0 z / 2)
    let e2 := fun z => Real.exp (-x z + (v0 z + u z) / 2)
    let e3 := fun z => Real.exp (x z / 2 + (v0 z - u z / 2) / 2)
    let S := fun z => (1 / 2 : ℝ) * e1 z + (1 / 4 : ℝ) * e2 z + (1 / 4 : ℝ) * e3 z
    List.Forall₂ (fun (a : Jet2 × Jet2 × Jet2) (b : ℝ × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) =>
        |b.1| ≤ 1 ∧ SoundEx a.1 b.2.1 Dom ∧ SoundEx a.2.1 b.2.2.1 Dom ∧ SoundEx a.2.2 b.2.2.2 Dom)
      wfs0J
      [(-1, fun _ => 1 / 2, fun z => e1 z / S z, fun z => Real.sqrt (v0 z)),
       (-1, fun _ => 1 / 4, fun z => e2 z / S z, fun z => Real.sqrt (v0 z + u z)),
       (-1, fun _ => 1 / 4, fun z => e3 z / S z, fun z => Real.sqrt (v0 z - u z / 2))] ∧
    JetAtomsSound law1J
      [(fun _ => 1 / 2, fun z => multiScaleDrift (v1 z) (u z / v1 z) (-x z), v1),
       (fun _ => 1 / 4, fun z => multiScaleDrift (v1 z) (u z / v1 z) (-x z) + (-x z), fun z => v1 z + u z),
       (fun _ => 1 / 4, fun z => multiScaleDrift (v1 z) (u z / v1 z) (-x z) - (-x z) / 2, fun z => v1 z - u z / 2)] Dom := by
  intro e1 e2 e3 S
  simp only [msLawJetPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨e1J, he1, e2J, he2, e3J, he3, lS, hlS, invS, hinvS,
    s1, hs1, s2, hs2, s3, hs3, rfl, rfl⟩
  have hF1 : jdiv e1J (((jdivInt e1J 2).add (jdivInt e2J 4)).add (jdivInt e3J 4)) = some (e1J.mul invS) := by
    simp [jdiv, hinvS]
  have hF2 : jdiv e2J (((jdivInt e1J 2).add (jdivInt e2J 4)).add (jdivInt e3J 4)) = some (e2J.mul invS) := by
    simp [jdiv, hinvS]
  have hF3 : jdiv e3J (((jdivInt e1J 2).add (jdivInt e2J 4)).add (jdivInt e3J 4)) = some (e3J.mul invS) := by
    simp [jdiv, hinvS]
  have hbase : msLawJet xJ v0J uJ = some
      ([(Jet2.const I_HALF, lS.neg, v0J), (Jet2.const I_QUARTER, lS.neg.sub xJ, v0J.add uJ),
        (Jet2.const I_QUARTER, lS.neg.add (jdivInt xJ 2), v0J.sub (jdivInt uJ 2))],
       [(Jet2.const I_HALF, e1J.mul invS, s1), (Jet2.const I_QUARTER, e2J.mul invS, s2),
        (Jet2.const I_QUARTER, e3J.mul invS, s3)]) := by
    simp [msLawJet, he1, he2, he3, hlS, hF1, hF2, hF3, hs1, hs2, hs3]
  obtain ⟨hat0, hwfs0⟩ := msLawJet_sound hv0_pos hbase hx hv0 hu
  refine ⟨hwfs0, ?_⟩
  have hd0S : SoundEx lS.neg (fun z => multiScaleDrift (v0 z) (u z / v0 z) (-x z)) Dom := hat0.2.1
  have hshiftS : SoundEx (lS.neg.sub (jdivInt (v1J.sub v0J) 2))
      (fun z => multiScaleDrift (v0 z) (u z / v0 z) (-x z) - (v1 z - v0 z) / 2) Dom := by
    simpa using hd0S.sub ((hv1.sub hv0).divInt (d := 2) (by decide))
  have hd1S : SoundEx (lS.neg.sub (jdivInt (v1J.sub v0J) 2))
      (fun z => multiScaleDrift (v1 z) (u z / v1 z) (-x z)) Dom := by
    obtain ⟨f', f'', hs⟩ := hshiftS
    refine ⟨f', f'', fun z hz => ?_⟩
    obtain ⟨m1, m2, m3, hd1, hd2⟩ := hs z hz
    have hveq : (fun y => multiScaleDrift (v1 y) (u y / v1 y) (-x y)) =ᶠ[nhds z]
        fun y => multiScaleDrift (v0 y) (u y / v0 y) (-x y) - (v1 y - v0 y) / 2 := by
      obtain ⟨_, _, hv0s⟩ := hv0
      obtain ⟨_, _, hv1s⟩ := hv1
      have hc0 : ContinuousAt v0 z := (hv0s z hz).2.2.2.1.continuousAt
      have hc1 : ContinuousAt v1 z := (hv1s z hz).2.2.2.1.continuousAt
      filter_upwards [hc0.eventually (lt_mem_nhds (hv0_pos z hz)),
                      hc1.eventually (lt_mem_nhds (hv1_pos z hz))] with y hy0 hy1
      exact multiScaleDrift_shift hy0 hy1
    have hzeq := hveq.self_of_nhds
    exact ⟨by dsimp only at hzeq m1 ⊢; rw [hzeq]; exact m1, m2, m3, hd1.congr_of_eventuallyEq hveq, hd2⟩
  refine ⟨SoundEx.const I_HALF_mem, hd1S, hv1,
          SoundEx.const I_QUARTER_mem, ?_, hv1.add hu,
          SoundEx.const I_QUARTER_mem, ?_, hv1.sub (hu.divInt (d := 2) (by decide)), trivial⟩
  · simpa [sub_eq_add_neg] using hd1S.sub hx
  · have := hd1S.add (by simpa using hx.divInt (d := 2) (by decide))
    convert this using 1; ext z; ring

end FourMomentOptionPricing.CertCore
