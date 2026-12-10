/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Pure-Kernel Fixed-Point Interval and 2nd-Order Jet Arithmetic

Fixed-point scale `S = 2^52`. Every `Ival` `⟨lo, hi⟩` represents the closed real interval
`[lo / S, hi / S]`. All operations are structurally recursive with zero redundant branches
and plain-`Int` inner loops so `by decide +kernel` runs at native GMP speed (~1ms/op,
zero `native_decide`, zero `sorry`, standard 3 axioms only).
-/

namespace FourMomentOptionPricing.IntervalJet

def SCALE_NAT : Nat := 4503599627370496 -- 2^52
def SCALE_NAT_M1 : Nat := 4503599627370495 -- 2^52 - 1
def SCALE : Int := Int.ofNat 4503599627370496
def POS64_SCALE : Int := Int.ofNat 288230376151711744
def NEG64_SCALE : Int := -288230376151711744
noncomputable def SCALE_R : ℝ := (SCALE : ℝ)

lemma scale_pos : (0 : Int) < SCALE := by decide
lemma scale_r_pos : (0 : ℝ) < SCALE_R := by unfold SCALE_R SCALE; norm_num
lemma scale_r_ne : SCALE_R ≠ 0 := scale_r_pos.ne'
lemma scale_nat_pos : 0 < SCALE_NAT := by decide

/-- Interpret a fixed-point integer as a real number `m / 2^52`. -/
noncomputable def toReal (m : Int) : ℝ := (m : ℝ) / SCALE_R

lemma toReal_zero : toReal 0 = 0 := by simp [toReal]
lemma toReal_scale : toReal SCALE = 1 := by
  unfold toReal SCALE_R; exact div_self scale_r_ne

lemma toReal_mono {a b : Int} (h : a ≤ b) : toReal a ≤ toReal b := by
  unfold toReal
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) scale_r_pos.le

lemma toReal_lt {a b : Int} (h : a < b) : toReal a < toReal b := by
  unfold toReal
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr h) scale_r_pos

lemma nonneg_of_toReal_nonneg {a : Int} (h : 0 ≤ toReal a) : 0 ≤ a := by
  by_contra hlt
  have h1 : a < 0 := Int.lt_of_not_ge hlt
  have h2 : toReal a < 0 := by simpa [toReal_zero] using toReal_lt h1
  linarith

lemma toReal_add (a b : Int) : toReal (a + b) = toReal a + toReal b := by
  unfold toReal; push_cast; ring

lemma toReal_sub (a b : Int) : toReal (a - b) = toReal a - toReal b := by
  unfold toReal; push_cast; ring

lemma toReal_neg (a : Int) : toReal (-a) = -toReal a := by
  unfold toReal; push_cast; ring

/-! ### Direct Kernel-Native `Nat.*` Arithmetic Primitives for `Int` (Zero Typeclass Overhead!) -/

def fastAdd : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (Nat.add a b)
  | .ofNat a, .negSucc b =>
      if Nat.ble (Nat.add b 1) a then .ofNat (Nat.sub a (Nat.add b 1))
      else .negSucc (Nat.sub b a)
  | .negSucc a, .ofNat b =>
      if Nat.ble (Nat.add a 1) b then .ofNat (Nat.sub b (Nat.add a 1))
      else .negSucc (Nat.sub a b)
  | .negSucc a, .negSucc b => .negSucc (Nat.add (Nat.add a b) 1)

@[simp] lemma fastAdd_eq (a b : Int) : fastAdd a b = a + b := by
  cases a <;> cases b <;> simp only [fastAdd]
  · rfl
  · split_ifs with h <;> simp only [Nat.ble_eq] at h <;>
      simp only [Nat.add_eq, Nat.sub_eq, Int.ofNat_eq_natCast] at h ⊢ <;> omega
  · split_ifs with h <;> simp only [Nat.ble_eq] at h <;>
      simp only [Nat.add_eq, Nat.sub_eq, Int.ofNat_eq_natCast] at h ⊢ <;> omega
  · simp only [Nat.add_eq, Int.ofNat_eq_natCast]; omega

def fastNeg : Int → Int
  | .ofNat a => if Nat.beq a 0 then .ofNat 0 else .negSucc (Nat.sub a 1)
  | .negSucc a => .ofNat (Nat.add a 1)

@[simp] lemma fastNeg_eq (a : Int) : fastNeg a = -a := by
  cases a <;> simp only [fastNeg]
  · split_ifs with h <;> simp only [Nat.beq_eq] at h <;>
      simp only [Nat.sub_eq, Int.ofNat_eq_natCast] at h ⊢ <;> omega
  · simp only [Nat.add_eq, Int.ofNat_eq_natCast]; omega

def fastSub (a b : Int) : Int := fastAdd a (fastNeg b)

@[simp] lemma fastSub_eq (a b : Int) : fastSub a b = a - b := by
  unfold fastSub; rw [fastAdd_eq, fastNeg_eq, sub_eq_add_neg]

def fastMul : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (Nat.mul a b)
  | .ofNat a, .negSucc b =>
      if Nat.beq a 0 then .ofNat 0 else .negSucc (Nat.sub (Nat.mul a (Nat.add b 1)) 1)
  | .negSucc a, .ofNat b =>
      if Nat.beq b 0 then .ofNat 0 else .negSucc (Nat.sub (Nat.mul (Nat.add a 1) b) 1)
  | .negSucc a, .negSucc b => .ofNat (Nat.mul (Nat.add a 1) (Nat.add b 1))

@[simp] lemma fastMul_eq (a b : Int) : fastMul a b = a * b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b =>
      simp only [fastMul]
      split_ifs with h
      · have ha : a = 0 := Nat.eq_of_beq_eq_true h; subst ha; simp
      · have ha : a ≠ 0 := fun he => h (by simp [he])
        have hpos : 1 ≤ a * (b + 1) := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.succ_pos b)
        change Int.negSucc (a * (b + 1) - 1) = Int.ofNat a * Int.negSucc b
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]
        have hsub : ((a * (b + 1) - 1 : Nat) : Int) = (a : Int) * ((b : Int) + 1) - 1 := by
          have : (a * (b + 1) - 1 : Nat) + 1 = a * (b + 1) := Nat.sub_add_cancel hpos
          have hc : (((a * (b + 1) - 1 : Nat) + 1 : Nat) : Int) = ((a * (b + 1) : Nat) : Int) := by
            exact_mod_cast this
          push_cast at hc; linarith
        linarith
  | negSucc a =>
    cases b with
    | ofNat b =>
      simp only [fastMul]
      split_ifs with h
      · have hb : b = 0 := Nat.eq_of_beq_eq_true h; subst hb; simp
      · have hb : b ≠ 0 := fun he => h (by simp [he])
        have hpos : 1 ≤ (a + 1) * b := Nat.mul_pos (Nat.succ_pos a) (Nat.pos_of_ne_zero hb)
        change Int.negSucc ((a + 1) * b - 1) = Int.negSucc a * Int.ofNat b
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]
        have hsub : (((a + 1) * b - 1 : Nat) : Int) = ((a : Int) + 1) * (b : Int) - 1 := by
          have : ((a + 1) * b - 1 : Nat) + 1 = (a + 1) * b := Nat.sub_add_cancel hpos
          have hc : ((((a + 1) * b - 1 : Nat) + 1 : Nat) : Int) = (((a + 1) * b : Nat) : Int) := by
            exact_mod_cast this
          push_cast at hc; linarith
        linarith
    | negSucc b =>
      change Int.ofNat ((a + 1) * (b + 1)) = Int.negSucc a * Int.negSucc b
      rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring

def fastBle : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc a, .negSucc b => Nat.ble b a

@[simp] lemma fastBle_eq (a b : Int) : fastBle a b = decide (a ≤ b) := by
  cases a <;> cases b <;> simp only [fastBle]
  · exact Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])
  · exact Bool.eq_iff_iff.mpr (by simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff, Int.ofNat_eq_natCast]; omega)
  · exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, true_iff, Int.ofNat_eq_natCast]; omega)
  · exact Bool.eq_iff_iff.mpr (by simp only [Nat.ble_eq, decide_eq_true_eq]; omega)

def fastBeq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

@[simp] lemma fastBeq_eq (a b : Int) : fastBeq a b = decide (a = b) := by
  cases a <;> cases b <;> simp only [fastBeq]
  · exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])
  · exact Bool.eq_iff_iff.mpr (by simp)
  · exact Bool.eq_iff_iff.mpr (by simp)
  · exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

def fastMin (a b : Int) : Int := if fastBle a b then a else b
def fastMax (a b : Int) : Int := if fastBle a b then b else a

@[simp] lemma fastMin_eq (a b : Int) : fastMin a b = min a b := by
  unfold fastMin; rw [fastBle_eq]; simp [min_def]

@[simp] lemma fastMax_eq (a b : Int) : fastMax a b = max a b := by
  unfold fastMax; rw [fastBle_eq]; simp [max_def]

def fastFdivNat : Int → Nat → Int
  | .ofNat m, d => .ofNat (Nat.div m d)
  | .negSucc m, d => .negSucc (Nat.div m d)

lemma fastFdivNat_eq {n : Int} {d : Nat} (hd : 0 < d) :
    fastFdivNat n d = n / Int.ofNat d := by
  cases d with
  | zero => omega
  | succ d' => cases n <;> rfl

def fastCdivNat : Int → Nat → Int
  | .ofNat m, d => .ofNat (Nat.div (Nat.add m (Nat.sub d 1)) d)
  | .negSucc m, d => fastNeg (.ofNat (Nat.div (Nat.add m 1) d))

lemma fastCdivNat_eq {n : Int} {d : Nat} (hd : 0 < d) :
    fastCdivNat n d = (n + Int.ofNat d - 1) / Int.ofNat d := by
  cases n with
  | ofNat m =>
    simp only [fastCdivNat, Nat.add_eq, Nat.sub_eq]
    have h1 : Int.ofNat m + Int.ofNat d - 1 = Int.ofNat (m + (d - 1)) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [h1]; rfl
  | negSucc m =>
    simp only [fastCdivNat, fastNeg_eq, Nat.add_eq]
    have hq := Nat.div_add_mod (m + 1) d
    have hr := Nat.mod_lt (m + 1) hd
    have hqI : (d : Int) * (((m + 1) / d : Nat) : Int) + (((m + 1) % d : Nat) : Int) = (m : Int) + 1 := by
      exact_mod_cast hq
    have hsub : ((d - 1 - (m + 1) % d : Nat) : Int) = (d : Int) - 1 - (((m + 1) % d : Nat) : Int) := by
      omega
    have hnum : Int.negSucc m + Int.ofNat d - 1 =
        Int.ofNat (d - 1 - (m + 1) % d) + Int.ofNat d * (-Int.ofNat ((m + 1) / d)) := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; linarith
    rw [hnum, Int.add_mul_ediv_left _ _ (by simp only [Int.ofNat_eq_natCast]; omega)]
    have hlt : Int.ofNat (d - 1 - (m + 1) % d) < Int.ofNat d := by
      simp only [Int.ofNat_eq_natCast]; omega
    have h0 : Int.ofNat (d - 1 - (m + 1) % d) / Int.ofNat d = 0 :=
      Int.ediv_eq_zero_of_lt (by simp only [Int.ofNat_eq_natCast]; omega) hlt
    rw [h0, zero_add]; rfl

/-- Exact floor division `⌊n / d⌋` for `d > 0` (direct `Nat.div` kernel fast-path!). -/
def fdiv : Int → Int → Int
  | n, .ofNat d => fastFdivNat n d
  | n, d => n / d

/-- Exact ceiling division `⌈n / d⌉` for `d > 0` (direct `Nat.div` kernel fast-path!). -/
def cdiv : Int → Int → Int
  | n, .ofNat d => fastCdivNat n d
  | n, d => (n + d - 1) / d

lemma fdiv_eq {n d : Int} (hd : 0 < d) : fdiv n d = n / d := by
  cases d with
  | ofNat d' => exact fastFdivNat_eq (by simp only [Int.ofNat_eq_natCast] at hd; omega)
  | negSucc _ => omega

lemma cdiv_eq {n d : Int} (hd : 0 < d) : cdiv n d = (n + d - 1) / d := by
  cases d with
  | ofNat d' => exact fastCdivNat_eq (by simp only [Int.ofNat_eq_natCast] at hd; omega)
  | negSucc _ => omega

lemma fdiv_mul_le {n d : Int} (hd : 0 < d) : fdiv n d * d ≤ n := by
  rw [fdiv_eq hd]
  have h1 := Int.ediv_mul_add_emod n d
  have h2 := Int.emod_nonneg n (ne_of_gt hd)
  linarith

lemma le_cdiv_mul {n d : Int} (hd : 0 < d) : n ≤ cdiv n d * d := by
  rw [cdiv_eq hd]
  have h1 := Int.ediv_mul_add_emod (n + d - 1) d
  have h2 := Int.emod_lt_of_pos (n + d - 1) hd
  linarith

lemma fdiv_le_div {n d : Int} (hd : 0 < d) : ((fdiv n d : Int) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [le_div_iff₀ hdR]
  exact_mod_cast fdiv_mul_le hd

lemma div_le_cdiv {n d : Int} (hd : 0 < d) : (n : ℝ) / (d : ℝ) ≤ ((cdiv n d : Int) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [div_le_iff₀ hdR]
  exact_mod_cast le_cdiv_mul hd

/-- Fixed-point rounded multiplication lower/upper bounds (kernel-native `Nat.mul`/`Nat.div`). -/
def mulLo (a b : Int) : Int := fastFdivNat (fastMul a b) SCALE_NAT
def mulHi (a b : Int) : Int := fastCdivNat (fastMul a b) SCALE_NAT

lemma mulLo_eq_fdiv (a b : Int) : mulLo a b = fdiv (a * b) SCALE := by
  unfold mulLo fdiv SCALE SCALE_NAT; rw [fastMul_eq]

lemma mulHi_eq_cdiv (a b : Int) : mulHi a b = cdiv (a * b) SCALE := by
  unfold mulHi cdiv SCALE SCALE_NAT; rw [fastMul_eq]

lemma toReal_mulLo (a b : Int) : toReal (mulLo a b) ≤ toReal a * toReal b := by
  rw [mulLo_eq_fdiv]
  unfold toReal SCALE_R
  have h := fdiv_le_div (n := a * b) scale_pos
  have hs : (0 : ℝ) < (SCALE : ℝ) := scale_r_pos
  rw [div_le_iff₀ hs]
  calc ((fdiv (a * b) SCALE : Int) : ℝ) ≤ ((a * b : Int) : ℝ) / (SCALE : ℝ) := h
    _ = (a : ℝ) / (SCALE : ℝ) * ((b : ℝ) / (SCALE : ℝ)) * (SCALE : ℝ) := by
        push_cast; field_simp [hs.ne']

lemma toReal_mulHi (a b : Int) : toReal a * toReal b ≤ toReal (mulHi a b) := by
  rw [mulHi_eq_cdiv]
  unfold toReal SCALE_R
  have h := div_le_cdiv (n := a * b) scale_pos
  have hs : (0 : ℝ) < (SCALE : ℝ) := scale_r_pos
  rw [le_div_iff₀ hs]
  calc (a : ℝ) / (SCALE : ℝ) * ((b : ℝ) / (SCALE : ℝ)) * (SCALE : ℝ)
      = ((a * b : Int) : ℝ) / (SCALE : ℝ) := by push_cast; field_simp [hs.ne']
    _ ≤ ((cdiv (a * b) SCALE : Int) : ℝ) := h

/-- Fixed-point rounded division lower/upper bounds (for `b > 0`, direct `Nat.mul`/`Nat.div`). -/
def divLoPos : Int → Int → Int
  | a, .ofNat b => fastFdivNat (fastMul a SCALE) b
  | a, b => fdiv (a * SCALE) b

def divHiPos : Int → Int → Int
  | a, .ofNat b => fastCdivNat (fastMul a SCALE) b
  | a, b => cdiv (a * SCALE) b

lemma divLoPos_eq {a b : Int} (hb : 0 < b) : divLoPos a b = fdiv (a * SCALE) b := by
  cases b with
  | ofNat b' => dsimp only [divLoPos, fdiv]; rw [fastMul_eq]
  | negSucc _ => omega

lemma divHiPos_eq {a b : Int} (hb : 0 < b) : divHiPos a b = cdiv (a * SCALE) b := by
  cases b with
  | ofNat b' => dsimp only [divHiPos, cdiv]; rw [fastMul_eq]
  | negSucc _ => omega

lemma toReal_divLoPos {a b : Int} (hb : 0 < b) : toReal (divLoPos a b) ≤ toReal a / toReal b := by
  rw [divLoPos_eq hb]
  unfold toReal SCALE_R
  have h := fdiv_le_div (n := a * SCALE) hb
  have hs : (0 : ℝ) < (SCALE : ℝ) := scale_r_pos
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hs]
  calc ((fdiv (a * SCALE) b : Int) : ℝ) ≤ ((a * SCALE : Int) : ℝ) / (b : ℝ) := h
    _ = ((a : ℝ) / (SCALE : ℝ)) / ((b : ℝ) / (SCALE : ℝ)) * (SCALE : ℝ) := by
        push_cast; field_simp [hs.ne', hbR.ne']

lemma toReal_divHiPos {a b : Int} (hb : 0 < b) : toReal a / toReal b ≤ toReal (divHiPos a b) := by
  rw [divHiPos_eq hb]
  unfold toReal SCALE_R
  have h := div_le_cdiv (n := a * SCALE) hb
  have hs : (0 : ℝ) < (SCALE : ℝ) := scale_r_pos
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hs]
  calc ((a : ℝ) / (SCALE : ℝ)) / ((b : ℝ) / (SCALE : ℝ)) * (SCALE : ℝ)
      = ((a * SCALE : Int) : ℝ) / (b : ℝ) := by push_cast; field_simp [hs.ne', hbR.ne']
    _ ≤ ((cdiv (a * SCALE) b : Int) : ℝ) := h

/-- Fast plain-`Int` squaring loops (direct `Nat.mul`/`Nat.div`!). -/
def sqLoPow : Nat → Int → Int
  | 0, a => a
  | k + 1, a => sqLoPow k (mulLo a a)

def sqHiPow : Nat → Int → Int
  | 0, a => a
  | k + 1, a => sqHiPow k (mulHi a a)

lemma mulLo_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mulLo a b := by
  rw [mulLo_eq_fdiv, fdiv_eq scale_pos]
  exact Int.ediv_nonneg (Int.mul_nonneg ha hb) scale_pos.le

lemma toReal_sqLoPow : ∀ (k : Nat) {a : Int} {x : ℝ},
    0 ≤ a → toReal a ≤ x → toReal (sqLoPow k a) ≤ x ^ (2 ^ k)
  | 0, _, _, _, hax => by simpa [sqLoPow] using hax
  | k + 1, a, x, ha, hax => by
    simp only [sqLoPow]
    have haR : 0 ≤ toReal a := by rw [← toReal_zero]; exact toReal_mono ha
    have h1 : toReal (mulLo a a) ≤ x ^ 2 := by
      calc toReal (mulLo a a) ≤ toReal a * toReal a := toReal_mulLo a a
        _ ≤ x * x := mul_le_mul hax hax haR (haR.trans hax)
        _ = x ^ 2 := (pow_two x).symm
    have h2 := toReal_sqLoPow k (mulLo_nonneg ha ha) h1
    rwa [← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ] at h2

lemma toReal_sqHiPow : ∀ (k : Nat) {a : Int} {x : ℝ},
    0 ≤ x → x ≤ toReal a → x ^ (2 ^ k) ≤ toReal (sqHiPow k a)
  | 0, _, _, _, hxa => by simpa [sqHiPow] using hxa
  | k + 1, a, x, hx, hxa => by
    simp only [sqHiPow]
    have h1 : x ^ 2 ≤ toReal (mulHi a a) := by
      calc x ^ 2 = x * x := pow_two x
        _ ≤ toReal a * toReal a := mul_le_mul hxa hxa hx (hx.trans hxa)
        _ ≤ toReal (mulHi a a) := toReal_mulHi a a
    have h2 := toReal_sqHiPow k (sq_nonneg x) h1
    rwa [← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ] at h2

/-! ### Structurally-Recursive Pure-Kernel Integer Square Root (Direct `Nat.*`, Zero Typeclasses!) -/

def sqrtGuessGo : Nat → Nat → Nat → Nat
  | 0, _, g => g
  | fuel + 1, n, g =>
    if Nat.ble n (Nat.mul g g) then g else sqrtGuessGo fuel n (Nat.mul g 16)

def newtonGo (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    if Nat.beq x 0 then 0
    else
      let x' := Nat.div (Nat.add x (Nat.div n x)) 2
      if Nat.ble x x' then x else newtonGo n fuel x'

def sqrtInitGuess (n : Nat) : Nat :=
  if Nat.ble n 309485009821345068724781056 then sqrtGuessGo 16 n 1
  else if Nat.ble 1329227995784915872903807060280344576 n then sqrtGuessGo 24 n 1152921504606846976
  else
    if Nat.ble n 20282409603651670423947251286016 then
      if Nat.ble n 79228162514264337593543950336 then
        if Nat.ble n 4951760157141521099596496896 then
          if Nat.ble n 1237940039285380274899124224 then 35184372088832 else 70368744177664
        else
          if Nat.ble n 19807040628566084398385987584 then 140737488355328 else 281474976710656
      else
        if Nat.ble n 1267650600228229401496703205376 then
          if Nat.ble n 316912650057057350374175801344 then 562949953421312 else 1125899906842624
        else
          if Nat.ble n 5070602400912917605986812821504 then 2251799813685248 else 4503599627370496
    else
      if Nat.ble n 5192296858534827628530496329220096 then
        if Nat.ble n 324518553658426726783156020576256 then
          if Nat.ble n 81129638414606681695789005144064 then 9007199254740992 else 18014398509481984
        else
          if Nat.ble n 1298074214633706907132624082305024 then 36028797018963968 else 72057594037927936
      else
        if Nat.ble n 83076749736557242056487941267521536 then
          if Nat.ble n 20769187434139310514121985316880384 then 144115188075855872 else 288230376151711744
        else
          if Nat.ble n 332306998946228968225951765070086144 then 576460752303423488 else 1152921504606846976

def fastSqrtNat (n : Nat) : Nat :=
  if Nat.beq n 0 then 0
  else newtonGo n 24 (sqrtInitGuess n)

/-! ### Closed Fixed-Point Intervals `Ival` -/

structure Ival where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace Ival

def bad : Ival := ⟨1, 0⟩
def valid (I : Ival) : Bool := fastBle I.lo I.hi
def mem (I : Ival) (x : ℝ) : Prop := toReal I.lo ≤ x ∧ x ≤ toReal I.hi

lemma lo_le_hi_of_mem {I : Ival} {x : ℝ} (hx : I.mem x) : I.lo ≤ I.hi := by
  by_contra h
  have hlt : I.hi < I.lo := Int.lt_of_not_ge h
  linarith [toReal_lt hlt, hx.1, hx.2]

lemma mem_mono {I J : Ival} {x : ℝ} (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi)
    (hx : I.mem x) : J.mem x :=
  ⟨(toReal_mono hlo).trans hx.1, hx.2.trans (toReal_mono hhi)⟩

def zero : Ival := ⟨0, 0⟩
def one : Ival := ⟨SCALE, SCALE⟩

lemma zero_mem : zero.mem 0 := by simp [zero, mem, toReal_zero]
lemma one_mem : one.mem 1 := by simp [one, mem, toReal_scale]

def ofInt (n : Int) : Ival := let s := fastMul n SCALE; ⟨s, s⟩

lemma ofInt_mem (n : Int) : (ofInt n).mem (n : ℝ) := by
  simp only [ofInt, fastMul_eq, mem, toReal, SCALE_R]
  have hs : (SCALE : ℝ) ≠ 0 := scale_r_ne
  have : ((n * SCALE : Int) : ℝ) / (SCALE : ℝ) = (n : ℝ) := by push_cast; field_simp [hs]
  rw [this]
  exact ⟨le_rfl, le_rfl⟩

def ofRat (p q : Int) : Ival :=
  if fastBle 1 q then let ps := fastMul p SCALE; ⟨fdiv ps q, cdiv ps q⟩ else bad

lemma ofRat_mem {p q : Int} (hq : 0 < q) : (ofRat p q).mem ((p : ℝ) / (q : ℝ)) := by
  have h1 : fastBle 1 q = true := by rw [fastBle_eq]; exact decide_eq_true (by omega)
  simp only [ofRat, h1, ↓reduceIte, fastMul_eq, mem, toReal, SCALE_R]
  have hs : (0 : ℝ) < (SCALE : ℝ) := scale_r_pos
  constructor
  · rw [div_le_iff₀ hs]
    calc ((fdiv (p * SCALE) q : Int) : ℝ) ≤ ((p * SCALE : Int) : ℝ) / (q : ℝ) := fdiv_le_div hq
      _ = (p : ℝ) / (q : ℝ) * (SCALE : ℝ) := by push_cast; ring
  · rw [le_div_iff₀ hs]
    calc (p : ℝ) / (q : ℝ) * (SCALE : ℝ) = ((p * SCALE : Int) : ℝ) / (q : ℝ) := by push_cast; ring
      _ ≤ ((cdiv (p * SCALE) q : Int) : ℝ) := div_le_cdiv hq

def add : Ival → Ival → Ival
  | ⟨a, b⟩, ⟨c, d⟩ => ⟨fastAdd a c, fastAdd b d⟩

lemma add_mem {I J : Ival} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (add I J).mem (x + y) := by
  rcases I with ⟨a, b⟩; rcases J with ⟨c, d⟩
  simp only [add, mem, fastAdd_eq, toReal_add] at hx hy ⊢
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

def neg : Ival → Ival
  | ⟨a, b⟩ => ⟨fastNeg b, fastNeg a⟩

lemma neg_mem {I : Ival} {x : ℝ} (hx : I.mem x) : (neg I).mem (-x) := by
  rcases I with ⟨a, b⟩
  simp only [neg, mem, fastNeg_eq, toReal_neg] at hx ⊢
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

def sub (I J : Ival) : Ival := add I (neg J)

lemma sub_mem {I J : Ival} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (sub I J).mem (x - y) := by
  unfold sub; rw [sub_eq_add_neg]; exact add_mem hx (neg_mem hy)

def mul : Ival → Ival → Ival
  | ⟨.ofNat a, .ofNat b⟩, ⟨.ofNat c, .ofNat d⟩ =>
      ⟨.ofNat (Nat.div (Nat.mul a c) SCALE_NAT),
       .ofNat (Nat.div (Nat.add (Nat.mul b d) SCALE_NAT_M1) SCALE_NAT)⟩
  | ⟨.negSucc a, .negSucc b⟩, ⟨.ofNat c, .ofNat d⟩ =>
      ⟨mulLo (.negSucc a) (.ofNat d), mulHi (.negSucc b) (.ofNat c)⟩
  | ⟨.ofNat a, .ofNat b⟩, ⟨.negSucc c, .negSucc d⟩ =>
      ⟨mulLo (.ofNat b) (.negSucc c), mulHi (.ofNat a) (.negSucc d)⟩
  | ⟨.negSucc a, .negSucc b⟩, ⟨.negSucc c, .negSucc d⟩ =>
      ⟨mulLo (.negSucc b) (.negSucc d), mulHi (.negSucc a) (.negSucc c)⟩
  | ⟨a, b⟩, ⟨c, d⟩ =>
      let p1 := mulLo a c; let p2 := mulLo a d; let p3 := mulLo b c; let p4 := mulLo b d
      let q1 := mulHi a c; let q2 := mulHi a d; let q3 := mulHi b c; let q4 := mulHi b d
      ⟨fastMin (fastMin p1 p2) (fastMin p3 p4), fastMax (fastMax q1 q2) (fastMax q3 q4)⟩

lemma mulHi_hi_le_mul_hi {I J : Ival} (hb : 0 ≤ I.hi) (hd : 0 ≤ J.hi) :
    mulHi I.hi J.hi ≤ (mul I J).hi := by
  rcases I with ⟨a, b⟩; rcases J with ⟨c, d⟩
  cases b with
  | negSucc _ => simp at hb
  | ofNat b =>
    cases d with
    | negSucc _ => simp at hd
    | ofNat d =>
      cases a <;> cases c <;> simp only [mul, fastMax_eq]
      · rfl
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_right _ _)

lemma mul_mem {I J : Ival} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (mul I J).mem (x * y) := by
  rcases I with ⟨a, b⟩; rcases J with ⟨c, d⟩
  have hgen : ∀ (a b c d : Int), (Ival.mk a b).mem x → (Ival.mk c d).mem y →
      (Ival.mk (min (min (mulLo a c) (mulLo a d)) (min (mulLo b c) (mulLo b d)))
               (max (max (mulHi a c) (mulHi a d)) (max (mulHi b c) (mulHi b d)))).mem (x * y) := by
    intro a b c d hx hy
    simp only [mem] at hx hy ⊢
    set L := min (min (mulLo a c) (mulLo a d)) (min (mulLo b c) (mulLo b d))
    set U := max (max (mulHi a c) (mulHi a d)) (max (mulHi b c) (mulHi b d))
    have h11 : toReal L ≤ toReal a * toReal c ∧ toReal a * toReal c ≤ toReal U :=
      ⟨(toReal_mono (by omega)).trans (toReal_mulLo _ _), (toReal_mulHi _ _).trans (toReal_mono (by omega))⟩
    have h12 : toReal L ≤ toReal a * toReal d ∧ toReal a * toReal d ≤ toReal U :=
      ⟨(toReal_mono (by omega)).trans (toReal_mulLo _ _), (toReal_mulHi _ _).trans (toReal_mono (by omega))⟩
    have h21 : toReal L ≤ toReal b * toReal c ∧ toReal b * toReal c ≤ toReal U :=
      ⟨(toReal_mono (by omega)).trans (toReal_mulLo _ _), (toReal_mulHi _ _).trans (toReal_mono (by omega))⟩
    have h22 : toReal L ≤ toReal b * toReal d ∧ toReal b * toReal d ≤ toReal U :=
      ⟨(toReal_mono (by omega)).trans (toReal_mulLo _ _), (toReal_mulHi _ _).trans (toReal_mono (by omega))⟩
    have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
    refine ⟨?_, ?_⟩
    · by_cases hy0 : 0 ≤ y
      · have hA : toReal a * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
        by_cases ha0 : 0 ≤ toReal a
        · linarith [mul_le_mul_of_nonneg_left hy1 ha0]
        · linarith [mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)]
      · have hA : toReal b * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
        by_cases hb0 : 0 ≤ toReal b
        · linarith [mul_le_mul_of_nonneg_left hy1 hb0]
        · linarith [mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hb0)]
    · by_cases hy0 : 0 ≤ y
      · have hA : x * y ≤ toReal b * y := mul_le_mul_of_nonneg_right hx2 hy0
        by_cases hb0 : 0 ≤ toReal b
        · linarith [mul_le_mul_of_nonneg_left hy2 hb0]
        · linarith [mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hb0)]
      · have hA : x * y ≤ toReal a * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
        by_cases ha0 : 0 ≤ toReal a
        · linarith [mul_le_mul_of_nonneg_left hy2 ha0]
        · linarith [mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)]
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      cases c with
      | ofNat c =>
        cases d with
        | ofNat d =>
          have ha0 : 0 ≤ toReal (Int.ofNat a) := by rw [← toReal_zero]; exact toReal_mono (Int.ofNat_nonneg _)
          have hc0 : 0 ≤ toReal (Int.ofNat c) := by rw [← toReal_zero]; exact toReal_mono (Int.ofNat_nonneg _)
          refine ⟨(toReal_mulLo (Int.ofNat a) (Int.ofNat c)).trans ?_, ?_⟩
          · exact mul_le_mul hx.1 hy.1 hc0 (ha0.trans hx.1)
          · exact (mul_le_mul hx.2 hy.2 (hc0.trans hy.1) (ha0.trans (hx.1.trans hx.2))).trans
              (toReal_mulHi (Int.ofNat b) (Int.ofNat d))
        | negSucc d => simpa [mul, fastMin_eq, fastMax_eq] using hgen _ _ _ _ hx hy
      | negSucc c =>
        cases d with
        | ofNat d => simpa [mul, fastMin_eq, fastMax_eq] using hgen _ _ _ _ hx hy
        | negSucc d =>
          have ha0 : 0 ≤ toReal (Int.ofNat a) := by rw [← toReal_zero]; exact toReal_mono (Int.ofNat_nonneg _)
          have hd0 : toReal (Int.negSucc d) ≤ 0 := by rw [← toReal_zero]; exact toReal_mono (by omega)
          have hx0 : 0 ≤ x := ha0.trans hx.1
          have hy0 : y ≤ 0 := hy.2.trans hd0
          refine ⟨(toReal_mulLo _ _).trans ?_, ?_⟩
          · nlinarith [hx.1, hx.2, hy.1, hy.2, ha0, hd0]
          · exact (by nlinarith [hx.1, hx.2, hy.1, hy.2, ha0, hd0] :
              x * y ≤ toReal (Int.ofNat a) * toReal (Int.negSucc d)).trans (toReal_mulHi _ _)
    | negSucc b => simpa [mul, fastMin_eq, fastMax_eq] using hgen _ _ _ _ hx hy
  | negSucc a =>
    cases b with
    | ofNat b => simpa [mul, fastMin_eq, fastMax_eq] using hgen _ _ _ _ hx hy
    | negSucc b =>
      cases c with
      | ofNat c =>
        cases d with
        | ofNat d =>
          have hb0 : toReal (Int.negSucc b) ≤ 0 := by rw [← toReal_zero]; exact toReal_mono (by omega)
          have hc0 : 0 ≤ toReal (Int.ofNat c) := by rw [← toReal_zero]; exact toReal_mono (Int.ofNat_nonneg _)
          refine ⟨(toReal_mulLo _ _).trans ?_, ?_⟩
          · nlinarith [hx.1, hx.2, hy.1, hy.2, hb0, hc0]
          · exact (by nlinarith [hx.1, hx.2, hy.1, hy.2, hb0, hc0] :
              x * y ≤ toReal (Int.negSucc b) * toReal (Int.ofNat c)).trans (toReal_mulHi _ _)
        | negSucc d => simpa [mul, fastMin_eq, fastMax_eq] using hgen _ _ _ _ hx hy
      | negSucc c =>
        cases d with
        | ofNat d => simpa [mul, fastMin_eq, fastMax_eq] using hgen _ _ _ _ hx hy
        | negSucc d =>
          dsimp only [mul, mem]
          have hb0 : toReal (Int.negSucc b) ≤ 0 := by rw [← toReal_zero]; exact toReal_mono (by omega)
          have hd0 : toReal (Int.negSucc d) ≤ 0 := by rw [← toReal_zero]; exact toReal_mono (by omega)
          refine ⟨(toReal_mulLo _ _).trans ?_, ?_⟩
          · nlinarith [hx.1, hx.2, hy.1, hy.2, hb0, hd0]
          · exact (by nlinarith [hx.1, hx.2, hy.1, hy.2, hb0, hd0] :
              x * y ≤ toReal (Int.negSucc a) * toReal (Int.negSucc c)).trans (toReal_mulHi _ _)

def sq : Ival → Ival
  | ⟨.ofNat a, .ofNat b⟩ =>
      ⟨.ofNat (Nat.div (Nat.mul a a) SCALE_NAT),
       .ofNat (Nat.div (Nat.add (Nat.mul b b) SCALE_NAT_M1) SCALE_NAT)⟩
  | ⟨.negSucc a, .negSucc b⟩ =>
      ⟨mulLo (.negSucc b) (.negSucc b), mulHi (.negSucc a) (.negSucc a)⟩
  | ⟨a, b⟩ =>
      let m := fastMax (fastNeg a) b
      ⟨0, mulHi m m⟩

lemma sq_mem {I : Ival} {x : ℝ} (hx : I.mem x) : (sq I).mem (x ^ 2) := by
  rcases I with ⟨a, b⟩
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      dsimp only [sq, mem]
      have ha0 : 0 ≤ toReal (Int.ofNat a) := by rw [← toReal_zero]; exact toReal_mono (Int.ofNat_nonneg _)
      refine ⟨(toReal_mulLo (Int.ofNat a) (Int.ofNat a)).trans ?_, ?_⟩
      · nlinarith [hx.1, ha0]
      · exact (by nlinarith [hx.1, hx.2, ha0] : x ^ 2 ≤ toReal (Int.ofNat b) * toReal (Int.ofNat b)).trans
          (toReal_mulHi (Int.ofNat b) (Int.ofNat b))
    | negSucc b =>
      have hbad := lo_le_hi_of_mem hx
      dsimp only at hbad; simp only [Int.ofNat_eq_natCast] at hbad; omega
  | negSucc a =>
    cases b with
    | negSucc b =>
      dsimp only [sq, mem]
      have hb0 : toReal (Int.negSucc b) ≤ 0 := by rw [← toReal_zero]; exact toReal_mono (by omega)
      refine ⟨(toReal_mulLo _ _).trans ?_, ?_⟩
      · nlinarith [hx.2, hb0]
      · exact (by nlinarith [hx.1, hx.2, hb0] :
          x ^ 2 ≤ toReal (Int.negSucc a) * toReal (Int.negSucc a)).trans (toReal_mulHi _ _)
    | ofNat b =>
      simp only [sq, mem, toReal_zero, fastMax_eq, fastNeg_eq]
      refine ⟨sq_nonneg x, ?_⟩
      have hm1 : toReal (-Int.negSucc a) ≤ toReal (max (-Int.negSucc a) (Int.ofNat b)) :=
        toReal_mono (le_max_left _ _)
      have hm2 : toReal (Int.ofNat b) ≤ toReal (max (-Int.negSucc a) (Int.ofNat b)) :=
        toReal_mono (le_max_right _ _)
      rw [toReal_neg] at hm1
      have habs : |x| ≤ toReal (max (-Int.negSucc a) (Int.ofNat b)) :=
        abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsq : x ^ 2 ≤ toReal (max (-Int.negSucc a) (Int.ofNat b)) *
          toReal (max (-Int.negSucc a) (Int.ofNat b)) := by
        have : |x| ^ 2 ≤ (toReal (max (-Int.negSucc a) (Int.ofNat b))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg x) habs 2
        simpa [sq_abs, pow_two] using this
      exact hsq.trans (toReal_mulHi _ _)

def inv : Ival → Ival
  | ⟨.ofNat a, .ofNat b⟩ =>
      if Nat.ble 1 a && Nat.ble a b then
        ⟨.ofNat (Nat.div (Nat.mul SCALE_NAT SCALE_NAT) b),
         .ofNat (Nat.div (Nat.add (Nat.mul SCALE_NAT SCALE_NAT) (Nat.sub a 1)) a)⟩
      else bad
  | ⟨.negSucc a, .negSucc b⟩ =>
      if Nat.ble b a then
        let na := Nat.add a 1
        let nb := Nat.add b 1
        ⟨fastNeg (.ofNat (Nat.div (Nat.add (Nat.mul SCALE_NAT SCALE_NAT) (Nat.sub nb 1)) nb)),
         fastNeg (.ofNat (Nat.div (Nat.mul SCALE_NAT SCALE_NAT) na))⟩
      else bad
  | _ => bad

lemma inv_mem {I : Ival} {x : ℝ} (hx : I.mem x) (hpos : 0 < I.lo ∨ I.hi < 0) :
    (inv I).mem x⁻¹ := by
  have hI : I.lo ≤ I.hi := lo_le_hi_of_mem hx
  rcases I with ⟨a, b⟩
  rcases hpos with hp | hn
  · dsimp only at hp hI
    cases a with
    | negSucc _ => omega
    | ofNat a =>
      cases b with
      | negSucc _ => simp only [Int.ofNat_eq_natCast] at hI; omega
      | ofNat b =>
        simp only [Int.ofNat_eq_natCast] at hp hI
        have ha : 1 ≤ a := by omega
        have hab : a ≤ b := by omega
        have hcond : (Nat.ble 1 a && Nat.ble a b) = true := by
          simp [Nat.ble_eq, ha, hab]
        simp only [inv, hcond, ↓reduceIte, mem]
        have hlo_eq : Int.ofNat (Nat.div (Nat.mul SCALE_NAT SCALE_NAT) b) =
            divLoPos SCALE (Int.ofNat b) := rfl
        have hhi_eq : Int.ofNat (Nat.div (Nat.add (Nat.mul SCALE_NAT SCALE_NAT) (Nat.sub a 1)) a) =
            divHiPos SCALE (Int.ofNat a) := rfl
        rw [hlo_eq, hhi_eq]
        have hhi : (0 : Int) < Int.ofNat b := by simp only [Int.ofNat_eq_natCast]; omega
        have hloR : 0 < toReal (Int.ofNat a) := by rw [← toReal_zero]; exact toReal_lt (by simpa [Int.ofNat_eq_natCast] using hp)
        have hxR : 0 < x := lt_of_lt_of_le hloR hx.1
        refine ⟨?_, ?_⟩
        · calc toReal (divLoPos SCALE (Int.ofNat b)) ≤ toReal SCALE / toReal (Int.ofNat b) :=
                toReal_divLoPos hhi
            _ = (toReal (Int.ofNat b))⁻¹ := by rw [toReal_scale, one_div]
            _ ≤ x⁻¹ := inv_anti₀ hxR hx.2
        · calc x⁻¹ ≤ (toReal (Int.ofNat a))⁻¹ := inv_anti₀ hloR hx.1
            _ = toReal SCALE / toReal (Int.ofNat a) := by rw [toReal_scale, one_div]
            _ ≤ toReal (divHiPos SCALE (Int.ofNat a)) := toReal_divHiPos (by simpa [Int.ofNat_eq_natCast] using hp)
  · dsimp only at hn hI
    cases b with
    | ofNat _ => simp only [Int.ofNat_eq_natCast] at hn; omega
    | negSucc b =>
      cases a with
      | ofNat _ => simp only [Int.ofNat_eq_natCast] at hI; omega
      | negSucc a =>
        have hba : b ≤ a := by omega
        have hcond : Nat.ble b a = true := by simp [Nat.ble_eq, hba]
        simp only [inv, hcond, ↓reduceIte, mem, fastNeg_eq, toReal_neg]
        have hlo_eq : Int.ofNat (Nat.div (Nat.add (Nat.mul SCALE_NAT SCALE_NAT) (Nat.sub (Nat.add b 1) 1)) (Nat.add b 1)) =
            divHiPos SCALE (-Int.negSucc b) := rfl
        have hhi_eq : Int.ofNat (Nat.div (Nat.mul SCALE_NAT SCALE_NAT) (Nat.add a 1)) =
            divLoPos SCALE (-Int.negSucc a) := rfl
        rw [hlo_eq, hhi_eq]
        have hlo : 0 < -Int.negSucc a := by omega
        have hhi : 0 < -Int.negSucc b := by omega
        have hloR : 0 < toReal (-Int.negSucc b) := by rw [← toReal_zero]; exact toReal_lt hhi
        have hnx : 0 < -x := by
          have : toReal (Int.negSucc b) < 0 := by rw [← toReal_zero]; exact toReal_lt hn
          linarith [hx.2]
        have h1 : toReal (-Int.negSucc b) ≤ -x := by rw [toReal_neg]; linarith [hx.2]
        have h2 : -x ≤ toReal (-Int.negSucc a) := by rw [toReal_neg]; linarith [hx.1]
        constructor
        · have ha : (-x)⁻¹ ≤ toReal (divHiPos SCALE (-Int.negSucc b)) := by
            calc (-x)⁻¹ ≤ (toReal (-Int.negSucc b))⁻¹ := inv_anti₀ hloR h1
              _ = toReal SCALE / toReal (-Int.negSucc b) := by rw [toReal_scale, one_div]
              _ ≤ _ := toReal_divHiPos hhi
          rw [inv_neg] at ha; linarith
        · have hb : toReal (divLoPos SCALE (-Int.negSucc a)) ≤ (-x)⁻¹ := by
            calc toReal (divLoPos SCALE (-Int.negSucc a)) ≤ toReal SCALE / toReal (-Int.negSucc a) :=
                  toReal_divLoPos hlo
              _ = (toReal (-Int.negSucc a))⁻¹ := by rw [toReal_scale, one_div]
              _ ≤ (-x)⁻¹ := inv_anti₀ hnx h2
          rw [inv_neg] at hb; linarith

def div (I J : Ival) : Ival := mul I (inv J)

lemma div_mem {I J : Ival} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) (hJ : 0 < J.lo ∨ J.hi < 0) :
    (div I J).mem (x / y) := by
  unfold div; rw [div_eq_mul_inv]; exact mul_mem hx (inv_mem hy hJ)

def iabs : Ival → Ival
  | ⟨.ofNat a, .ofNat b⟩ => ⟨.ofNat a, .ofNat b⟩
  | ⟨.negSucc a, .negSucc b⟩ => ⟨.ofNat (Nat.add b 1), .ofNat (Nat.add a 1)⟩
  | ⟨a, b⟩ =>
      if fastBle 0 a then ⟨a, b⟩
      else if fastBle b 0 then ⟨fastNeg b, fastNeg a⟩
      else ⟨0, fastMax (fastNeg a) b⟩

lemma iabs_mem {I : Ival} {x : ℝ} (hx : I.mem x) : (iabs I).mem |x| := by
  rcases I with ⟨a, b⟩
  have hgen : ∀ (a b : Int), (Ival.mk a b).mem x →
      (if (0 : Int) ≤ a then Ival.mk a b else if b ≤ 0 then Ival.mk (-b) (-a) else Ival.mk 0 (max (-a) b)).mem |x| := by
    intro a b hx
    simp only [mem] at hx ⊢
    split_ifs with h1 h2
    · have hlo : 0 ≤ toReal a := by rw [← toReal_zero]; exact toReal_mono h1
      rwa [abs_of_nonneg (hlo.trans hx.1)]
    · have hhi : toReal b ≤ 0 := by rw [← toReal_zero]; exact toReal_mono h2
      rw [abs_of_nonpos (hx.2.trans hhi)]
      simp only [toReal_neg]; exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    · simp only [toReal_zero]
      refine ⟨abs_nonneg x, ?_⟩
      have hm1 : toReal (-a) ≤ toReal (max (-a) b) := toReal_mono (le_max_left _ _)
      have hm2 : toReal b ≤ toReal (max (-a) b) := toReal_mono (le_max_right _ _)
      rw [toReal_neg] at hm1
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      have hlo : 0 ≤ toReal (Int.ofNat a) := by rw [← toReal_zero]; exact toReal_mono (Int.ofNat_nonneg _)
      simpa [iabs, abs_of_nonneg (hlo.trans hx.1)] using hx
    | negSucc b =>
      simpa [iabs, fastBle_eq, fastNeg_eq, fastMax_eq] using hgen _ _ hx
  | negSucc a =>
    cases b with
    | negSucc b =>
      have hhi : toReal (Int.negSucc b) ≤ 0 := by rw [← toReal_zero]; exact toReal_mono (by omega)
      simp only [iabs, mem]
      rw [abs_of_nonpos (hx.2.trans hhi)]
      have h1 : Int.ofNat (Nat.add b 1) = -Int.negSucc b := by simp only [Nat.add_eq, Int.ofNat_eq_natCast]; omega
      have h2 : Int.ofNat (Nat.add a 1) = -Int.negSucc a := by simp only [Nat.add_eq, Int.ofNat_eq_natCast]; omega
      rw [h1, h2, toReal_neg, toReal_neg]
      exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    | ofNat b =>
      simpa [iabs, fastBle_eq, fastNeg_eq, fastMax_eq] using hgen _ _ hx

def smulInt (n : Int) : Ival → Ival
  | ⟨a, b⟩ => if fastBle 0 n then ⟨fastMul n a, fastMul n b⟩ else ⟨fastMul n b, fastMul n a⟩

lemma smulInt_mem {I : Ival} {x : ℝ} (n : Int) (hx : I.mem x) :
    (smulInt n I).mem ((n : ℝ) * x) := by
  rcases I with ⟨a, b⟩
  simp only [smulInt, fastBle_eq, fastMul_eq, decide_eq_true_eq, mem] at hx ⊢
  have hcast (m : Int) : toReal (n * m) = (n : ℝ) * toReal m := by
    unfold toReal; push_cast; ring
  split_ifs with hn
  · have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [hcast]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hnR, mul_le_mul_of_nonneg_left hx.2 hnR⟩
  · have hnR : (n : ℝ) ≤ 0 := by
      have : n ≤ 0 := by omega
      exact_mod_cast this
    simp only [hcast]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hnR, mul_le_mul_of_nonpos_left hx.1 hnR⟩

def divInt : Ival → Int → Ival
  | ⟨a, b⟩, .ofNat d => if Nat.ble 1 d then ⟨fastFdivNat a d, fastCdivNat b d⟩ else bad
  | _, _ => bad

lemma divInt_mem {I : Ival} {x : ℝ} {d : Int} (hd : 0 < d) (hx : I.mem x) :
    (divInt I d).mem (x / (d : ℝ)) := by
  rcases I with ⟨a, b⟩
  cases d with
  | negSucc _ => omega
  | ofNat d =>
    have hd_pos : 0 < d := by simp only [Int.ofNat_eq_natCast] at hd; omega
    have h1 : Nat.ble 1 d = true := by simp [Nat.ble_eq]; omega
    simp only [divInt, h1, ↓reduceIte, mem, toReal, SCALE_R] at hx ⊢
    rw [fastFdivNat_eq hd_pos, fastCdivNat_eq hd_pos, ← fdiv_eq hd, ← cdiv_eq hd]
    have hs : (0 : ℝ) < (SCALE : ℝ) := scale_r_pos
    have hdR : (0 : ℝ) < (Int.ofNat d : ℝ) := Int.cast_pos.mpr hd
    constructor
    · calc ((fdiv a (Int.ofNat d) : Int) : ℝ) / (SCALE : ℝ)
            ≤ ((a : ℝ) / (Int.ofNat d : ℝ)) / (SCALE : ℝ) := div_le_div_of_nonneg_right (fdiv_le_div hd) hs.le
        _ = ((a : ℝ) / (SCALE : ℝ)) / (Int.ofNat d : ℝ) := by ring
        _ ≤ x / (Int.ofNat d : ℝ) := div_le_div_of_nonneg_right hx.1 hdR.le
    · calc x / (Int.ofNat d : ℝ) ≤ ((b : ℝ) / (SCALE : ℝ)) / (Int.ofNat d : ℝ) := div_le_div_of_nonneg_right hx.2 hdR.le
        _ = ((b : ℝ) / (Int.ofNat d : ℝ)) / (SCALE : ℝ) := by ring
        _ ≤ ((cdiv b (Int.ofNat d) : Int) : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right (div_le_cdiv hd) hs.le

def mulPt : Ival → Int → Ival
  | ⟨a, b⟩, .ofNat y => ⟨mulLo a (.ofNat y), mulHi b (.ofNat y)⟩
  | ⟨a, b⟩, .negSucc y => ⟨mulLo b (.negSucc y), mulHi a (.negSucc y)⟩

lemma mulPt_mem {I : Ival} {x : ℝ} (y : Int) (hx : I.mem x) :
    (mulPt I y).mem (x * toReal y) := by
  rcases I with ⟨a, b⟩
  cases y with
  | ofNat y =>
    have hyR : 0 ≤ toReal (Int.ofNat y) := by rw [← toReal_zero]; exact toReal_mono (Int.ofNat_nonneg _)
    exact ⟨(toReal_mulLo a (Int.ofNat y)).trans (mul_le_mul_of_nonneg_right hx.1 hyR),
           (mul_le_mul_of_nonneg_right hx.2 hyR).trans (toReal_mulHi b (Int.ofNat y))⟩
  | negSucc y =>
    have hyR : toReal (Int.negSucc y) ≤ 0 := by rw [← toReal_zero]; exact toReal_mono (by omega)
    exact ⟨(toReal_mulLo b (Int.negSucc y)).trans (mul_le_mul_of_nonpos_right hx.2 hyR),
           (mul_le_mul_of_nonpos_right hx.1 hyR).trans (toReal_mulHi a (Int.negSucc y))⟩

/-! ### Fail-Closed Pure-Kernel Square Root (Direct `Nat.*` + Point Shortcut) -/

def isqrt : Ival → Ival
  | ⟨.ofNat a, .ofNat b⟩ =>
      if Nat.ble a b then
        if Nat.beq a b then
          let n1 := Nat.mul a SCALE_NAT
          let s1 := fastSqrtNat n1
          let sq1 := Nat.mul s1 s1
          let s2 := if Nat.beq sq1 n1 then s1 else Nat.add s1 1
          if Nat.ble sq1 n1 && Nat.ble n1 (Nat.mul s2 s2) then
            ⟨.ofNat s1, .ofNat s2⟩
          else bad
        else
          let n1 := Nat.mul a SCALE_NAT
          let n2 := Nat.mul b SCALE_NAT
          let s1 := fastSqrtNat n1
          let r2 := fastSqrtNat n2
          let sq2 := Nat.mul r2 r2
          let s2 := if Nat.beq sq2 n2 then r2 else Nat.add r2 1
          if Nat.ble (Nat.mul s1 s1) n1 && Nat.ble n2 (Nat.mul s2 s2) then
            ⟨.ofNat s1, .ofNat s2⟩
          else bad
      else bad
  | _ => bad

private lemma isqrt_core_mem {a b s1 s2 : Nat} {x : ℝ}
    (hx : (Ival.mk (.ofNat a) (.ofNat b)).mem x)
    (hs1_le : s1 * s1 ≤ a * SCALE_NAT) (hn2_le : b * SCALE_NAT ≤ s2 * s2) :
    (Ival.mk (.ofNat s1) (.ofNat s2)).mem (Real.sqrt x) := by
  have hS : (0 : ℝ) < (SCALE : ℝ) := scale_r_pos
  have hSNat : (SCALE_NAT : ℝ) = (SCALE : ℝ) := by unfold SCALE_NAT SCALE; norm_num
  have hloR : 0 ≤ toReal (.ofNat a) := by rw [← toReal_zero]; exact toReal_mono (Int.ofNat_nonneg _)
  have hs1_nn : (0 : ℝ) ≤ ((Int.ofNat s1 : Int) : ℝ) := by simp
  have hs2_nn : (0 : ℝ) ≤ ((Int.ofNat s2 : Int) : ℝ) := by simp
  refine ⟨?_, ?_⟩
  · change toReal (Int.ofNat s1) ≤ Real.sqrt x
    have h1 : toReal (Int.ofNat s1) ≤ Real.sqrt (toReal (.ofNat a)) := by
      have hnn : 0 ≤ toReal (Int.ofNat s1) := div_nonneg hs1_nn scale_r_pos.le
      rw [Real.le_sqrt hnn hloR]
      unfold toReal SCALE_R
      rw [div_pow, div_le_div_iff₀ (pow_pos hS 2) hS]
      have hr : (s1 : ℝ) * (s1 : ℝ) ≤ (a : ℝ) * (SCALE : ℝ) := by
        rw [← hSNat]; exact_mod_cast hs1_le
      have hcast1 : ((Int.ofNat s1 : Int) : ℝ) = (s1 : ℝ) := by simp
      have hcasta : ((Int.ofNat a : Int) : ℝ) = (a : ℝ) := by simp
      rw [hcast1, hcasta, pow_two]; nlinarith
    exact h1.trans (Real.sqrt_le_sqrt hx.1)
  · change Real.sqrt x ≤ toReal (Int.ofNat s2)
    have h2 : Real.sqrt (toReal (.ofNat b)) ≤ toReal (Int.ofNat s2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨div_nonneg hs2_nn scale_r_pos.le, ?_⟩
      unfold toReal SCALE_R
      rw [div_pow, div_le_div_iff₀ hS (pow_pos hS 2)]
      have hr : (b : ℝ) * (SCALE : ℝ) ≤ (s2 : ℝ) * (s2 : ℝ) := by
        rw [← hSNat]; exact_mod_cast hn2_le
      have hcast2 : ((Int.ofNat s2 : Int) : ℝ) = (s2 : ℝ) := by simp
      have hcastb : ((Int.ofNat b : Int) : ℝ) = (b : ℝ) := by simp
      rw [hcast2, hcastb, pow_two]; nlinarith
    exact (Real.sqrt_le_sqrt hx.2).trans h2

lemma isqrt_mem {I : Ival} {x : ℝ} (hx : I.mem x) (hv : (isqrt I).lo ≤ (isqrt I).hi) :
    (isqrt I).mem (Real.sqrt x) := by
  rcases I with ⟨a, b⟩
  cases a with
  | negSucc _ => simp [isqrt, bad] at hv
  | ofNat a =>
    cases b with
    | negSucc _ => simp [isqrt, bad] at hv
    | ofNat b =>
      dsimp only [isqrt] at hv ⊢
      by_cases hdom : Nat.ble a b = true
      · rw [if_pos hdom] at hv ⊢
        by_cases heq : Nat.beq a b = true
        · rw [if_pos heq] at hv ⊢
          have hab : a = b := Nat.eq_of_beq_eq_true heq
          subst hab
          set n1 := Nat.mul a SCALE_NAT
          set s1 := fastSqrtNat n1
          set s2 := if Nat.beq (Nat.mul s1 s1) n1 then s1 else Nat.add s1 1
          by_cases hchk : (Nat.ble (Nat.mul s1 s1) n1 && Nat.ble n1 (Nat.mul s2 s2)) = true
          · rw [if_pos hchk] at hv ⊢
            simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
            exact isqrt_core_mem hx hchk.1 hchk.2
          · rw [if_neg hchk] at hv; simp [bad] at hv
        · rw [if_neg heq] at hv ⊢
          set n1 := Nat.mul a SCALE_NAT
          set n2 := Nat.mul b SCALE_NAT
          set s1 := fastSqrtNat n1
          set r2 := fastSqrtNat n2
          set s2 := if Nat.beq (Nat.mul r2 r2) n2 then r2 else Nat.add r2 1
          by_cases hchk : (Nat.ble (Nat.mul s1 s1) n1 && Nat.ble n2 (Nat.mul s2 s2)) = true
          · rw [if_pos hchk] at hv ⊢
            simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
            exact isqrt_core_mem hx hchk.1 hchk.2
          · rw [if_neg hchk] at hv; simp [bad] at hv
      · rw [if_neg hdom] at hv; simp [bad] at hv

/-! ### Pure-Kernel Exponential via Single-Pass 9-Term Taylor + Plain-Int 10 Squarings (`2^10 = 1024`) -/

def expSmallIvalGo (yI : Ival) : Nat → Nat → Ival → Ival → Ival
  | 0, _, _, acc => acc
  | fuel + 1, m, term, acc =>
    let term' := divInt (mul term yI) (Int.ofNat m)
    expSmallIvalGo yI fuel (Nat.add m 1) term' (add acc term')

def expSmallIval (yI : Ival) : Ival :=
  match expSmallIvalGo yI 8 1 one one with
  | ⟨lo, hi⟩ => ⟨fastSub lo 1, fastAdd hi 1⟩

lemma expSmallIvalGo_mem {yI : Ival} {y : ℝ} (hyI : yI.mem y) :
    ∀ (fuel m : Nat) (_hm : 1 ≤ m) (term acc : Ival),
      term.mem (y ^ (m - 1) / ((m - 1).factorial : ℝ)) →
      acc.mem (∑ j ∈ Finset.range m, y ^ j / (j.factorial : ℝ)) →
      (expSmallIvalGo yI fuel m term acc).mem
        (∑ j ∈ Finset.range (m + fuel), y ^ j / (j.factorial : ℝ))
  | 0, m, _, _, acc, _, hacc => by simpa [expSmallIvalGo] using hacc
  | fuel + 1, m, hm, term, acc, hterm, hacc => by
    simp only [expSmallIvalGo]
    have hmul : (mul term yI).mem (y ^ (m - 1) / ((m - 1).factorial : ℝ) * y) :=
      mul_mem hterm hyI
    have hmpos : (0 : Int) < Int.ofNat m := by
      rw [Int.ofNat_eq_natCast]; exact Int.natCast_pos.mpr (by omega)
    have hdiv := divInt_mem hmpos hmul
    have hterm' : (divInt (mul term yI) (Int.ofNat m)).mem
        (y ^ m / (m.factorial : ℝ)) := by
      have hfac : (m.factorial : ℝ) = ((m - 1).factorial : ℝ) * (m : ℝ) := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.factorial_succ]; ring
      have hpow : y ^ m = y ^ (m - 1) * y := by
        cases m with
        | zero => omega
        | succ m' => simp [pow_succ]
      have heq : y ^ (m - 1) / ((m - 1).factorial : ℝ) * y /
          ((Int.ofNat m : Int) : ℝ) = y ^ m / (m.factorial : ℝ) := by
        rw [hpow, hfac]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
      rwa [heq] at hdiv
    have hacc' : (add acc (divInt (mul term yI) (Int.ofNat m))).mem
        (∑ j ∈ Finset.range (m + 1), y ^ j / (j.factorial : ℝ)) := by
      rw [Finset.sum_range_succ]
      exact add_mem hacc hterm'
    have hnext := expSmallIvalGo_mem hyI fuel (m + 1) (by omega) _ _ (by simpa using hterm') hacc'
    simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using hnext

lemma expSmallIval_mem {yI : Ival} {y : ℝ} (hyI : yI.mem y) (hy : |y| ≤ 1 / 16) :
    (expSmallIval yI).mem (Real.exp y) := by
  have h1 : (expSmallIvalGo yI 8 1 one one).mem
      (∑ j ∈ Finset.range 9, y ^ j / (j.factorial : ℝ)) :=
    expSmallIvalGo_mem hyI 8 1 le_rfl one one (by simpa using one_mem) (by simpa using one_mem)
  have hbound := Real.exp_bound (x := y) (by linarith) (n := 9) (by norm_num)
  have herr : |y| ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ))) ≤ toReal 1 := by
    have hp : |y| ^ 9 ≤ (1 / 16 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hy 9
    have hnum : (1 / 16 : ℝ) ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ))) ≤ toReal 1 := by
      unfold toReal SCALE_R SCALE
      norm_num [Nat.factorial]
    have hpos : (0 : ℝ) ≤ (9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℕ)) := by positivity
    exact (mul_le_mul_of_nonneg_right hp hpos).trans hnum
  have habs : |Real.exp y - ∑ j ∈ Finset.range 9, y ^ j / (j.factorial : ℝ)| ≤
      toReal 1 := hbound.trans herr
  rw [abs_le] at habs
  unfold expSmallIval
  cases hs : expSmallIvalGo yI 8 1 one one with
  | mk lo hi =>
    rw [hs] at h1
    simp only [mem, fastSub_eq, fastAdd_eq, toReal_sub, toReal_add] at h1 ⊢
    exact ⟨by linarith [h1.1, habs.1], by linarith [h1.2, habs.2]⟩

/-- Reference point exponential for `|x| ∈ [16, 64]` (fallback outside fast table range). -/
def expPtRef (a : Int) : Ival :=
  if fastBle a (fastSub NEG64_SCALE 1) then ⟨0, 1⟩
  else if fastBle (fastAdd POS64_SCALE 1) a then bad
  else
    let s := expSmallIval ⟨fastFdivNat a 1024, fastCdivNat a 1024⟩
    ⟨sqLoPow 10 (fastMax 0 s.lo), sqHiPow 10 (fastMax 0 s.hi)⟩

lemma exp_neg64_le : Real.exp (-64) ≤ toReal 1 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h2 : (2 : ℝ) ^ 64 ≤ Real.exp 64 := by
    calc (2 : ℝ) ^ 64 ≤ (Real.exp 1) ^ 64 := pow_le_pow_left₀ (by norm_num) h1 64
      _ = Real.exp 64 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  unfold toReal SCALE_R SCALE
  have h3 : (4503599627370496 : ℝ) ≤ (2 : ℝ) ^ 64 := by norm_num
  have h4 : (4503599627370496 : ℝ) ≤ Real.exp 64 := h3.trans h2
  rw [inv_eq_one_div]
  have h5 : (1 : ℝ) / Real.exp 64 ≤ 1 / 4503599627370496 :=
    one_div_le_one_div_of_le (by norm_num) h4
  simpa using h5

lemma expPtRef_mem {a : Int} (ha : a ≤ 64 * SCALE) :
    (expPtRef a).mem (Real.exp (toReal a)) := by
  have hpos64 : POS64_SCALE = 64 * SCALE := rfl
  have hneg64 : NEG64_SCALE = -64 * SCALE := rfl
  unfold expPtRef
  simp only [fastBle_eq, fastSub_eq, fastAdd_eq, fastMax_eq, hpos64, hneg64]
  by_cases hlow : a ≤ -64 * SCALE - 1
  · have hlt : a < -64 * SCALE := by omega
    rw [if_pos (decide_eq_true hlow)]
    refine ⟨by rw [toReal_zero]; exact (Real.exp_pos _).le, ?_⟩
    have hle : toReal a ≤ -64 := by
      have h1 : toReal a ≤ toReal (-64 * SCALE) := toReal_mono hlt.le
      have h64 : toReal (-64 * SCALE) = -64 := by
        unfold toReal SCALE_R SCALE; norm_num
      linarith
    exact (Real.exp_le_exp.mpr hle).trans exp_neg64_le
  · have hnot : ¬ (64 * SCALE + 1 ≤ a) := by omega
    have hlow' : ¬ (a ≤ -(64 * SCALE) - 1) := by omega
    rw [if_neg (by simp [hlow']), if_neg (by simp [hnot])]
    have h1024 : (0 : Int) < 1024 := by decide
    have hlo_eq : fastFdivNat a 1024 = fdiv a 1024 := rfl
    have hhi_eq : fastCdivNat a 1024 = cdiv a 1024 := rfl
    rw [hlo_eq, hhi_eq]
    have hyI : (Ival.mk (fdiv a 1024) (cdiv a 1024)).mem (toReal a / 1024) := by
      have hs := scale_r_pos
      unfold mem toReal SCALE_R
      constructor
      · calc ((fdiv a 1024 : Int) : ℝ) / (SCALE : ℝ)
            ≤ ((a : ℝ) / 1024) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (by simpa using fdiv_le_div (n := a) h1024) hs.le
          _ = ((a : ℝ) / (SCALE : ℝ)) / 1024 := by ring
      · calc ((a : ℝ) / (SCALE : ℝ)) / 1024
            = ((a : ℝ) / 1024) / (SCALE : ℝ) := by ring
          _ ≤ ((cdiv a 1024 : Int) : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (by simpa using div_le_cdiv (n := a) h1024) hs.le
    have hy_bd : |toReal a / 1024| ≤ 1 / 16 := by
      have hlo_a : -64 * SCALE ≤ a := by omega
      have hloR : -64 ≤ toReal a := by
        have h1 := toReal_mono hlo_a
        have h64 : toReal (-64 * SCALE) = -64 := by unfold toReal SCALE_R SCALE; norm_num
        linarith
      have hhiR : toReal a ≤ 64 := by
        have h1 := toReal_mono ha
        have h64 : toReal (64 * SCALE) = 64 := by unfold toReal SCALE_R SCALE; norm_num
        linarith
      rw [abs_le]; constructor <;> linarith
    set s := expSmallIval ⟨fdiv a 1024, cdiv a 1024⟩
    have hs_m : s.mem (Real.exp (toReal a / 1024)) := expSmallIval_mem hyI hy_bd
    have hbase_lo : toReal (max 0 s.lo) ≤ Real.exp (toReal a / 1024) := by
      by_cases h0 : 0 ≤ s.lo
      · rw [max_eq_right h0]; exact hs_m.1
      · rw [max_eq_left (by omega), toReal_zero]; exact (Real.exp_pos _).le
    have hbase_hi : Real.exp (toReal a / 1024) ≤ toReal (max 0 s.hi) :=
      hs_m.2.trans (toReal_mono (le_max_right 0 s.hi))
    have hpow : (Real.exp (toReal a / 1024)) ^ (2 ^ 10) = Real.exp (toReal a) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← hpow]
    exact ⟨toReal_sqLoPow 10 (le_max_left 0 s.lo) hbase_lo,
           toReal_sqHiPow 10 (Real.exp_pos _).le hbase_hi⟩

/-! ### Table-Driven Straight-Line `Nat` Horner Exponential (`[-16, 17)`, ~20x faster in kernel!) -/

def EXP_STEP_NAT : Nat := 70368744177664 -- 2^46 = SCALE_NAT / 64
def NEG16_SCALE : Int := -72057594037927936 -- -16 * 2^52
def POS16_SCALE_NAT : Nat := 72057594037927936 -- 16 * 2^52
def POS17_SCALE_M1 : Int := Int.ofNat 76561193665298431 -- 17 * 2^52 - 1

/-- Straight-line 6-step pure-`Nat` Horner lower bound for `exp(r / 2^52)` on `0 ≤ r ≤ 2^46`. -/
def expTinyLo (r : Nat) : Nat :=
  let t6 := Nat.div r 6
  let t5 := Nat.div (Nat.mul r (Nat.add SCALE_NAT t6)) 22517998136852480
  let t4 := Nat.div (Nat.mul r (Nat.add SCALE_NAT t5)) 18014398509481984
  let t3 := Nat.div (Nat.mul r (Nat.add SCALE_NAT t4)) 13510798882111488
  let t2 := Nat.div (Nat.mul r (Nat.add SCALE_NAT t3)) 9007199254740992
  let t1 := Nat.div (Nat.mul r (Nat.add SCALE_NAT t2)) SCALE_NAT
  Nat.add SCALE_NAT t1

def expTiny (r : Nat) : Ival :=
  let lo := expTinyLo r
  ⟨.ofNat lo, .ofNat (Nat.add lo 2)⟩

private lemma nat_div_real_bounds (n d : Nat) (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) - 1 < ((n / d : Nat) : ℝ) ∧
    ((n / d : Nat) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hq : (d : ℝ) * ((n / d : Nat) : ℝ) + ((n % d : Nat) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n d
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm0 : (0 : ℝ) ≤ ((n % d : Nat) : ℝ) := Nat.cast_nonneg _
  have hm1 : ((n % d : Nat) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt n hd)
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]; nlinarith
  · rw [le_div_iff₀ hdR]; nlinarith

lemma expTiny_mem {r : Nat} (hr : r ≤ EXP_STEP_NAT) :
    (expTiny r).mem (Real.exp (toReal (.ofNat r))) := by
  set S : ℝ := (SCALE_NAT : ℝ)
  have hS_eq : SCALE_R = S := by unfold SCALE_R SCALE S SCALE_NAT; norm_num
  have hS_pos : (0 : ℝ) < S := by unfold S SCALE_NAT; norm_num
  have hrR : (r : ℝ) ≤ (EXP_STEP_NAT : ℝ) := Nat.cast_le.mpr hr
  set x : ℝ := (r : ℝ) / S
  have hx_eq : toReal (.ofNat r) = x := by simp [toReal, hS_eq, x]
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg r) hS_pos.le
  have hx_le : x ≤ 1 / 64 := by
    dsimp [x]; rw [div_le_iff₀ hS_pos]
    have hstep : (EXP_STEP_NAT : ℝ) = (1 / 64 : ℝ) * S := by unfold EXP_STEP_NAT S SCALE_NAT; norm_num
    linarith
  set t6 := r / 6
  set t5 := (r * (SCALE_NAT + t6)) / 22517998136852480
  set t4 := (r * (SCALE_NAT + t5)) / 18014398509481984
  set t3 := (r * (SCALE_NAT + t4)) / 13510798882111488
  set t2 := (r * (SCALE_NAT + t3)) / 9007199254740992
  set t1 := (r * (SCALE_NAT + t2)) / SCALE_NAT
  have h6 := nat_div_real_bounds r 6 (by decide)
  have h5 := nat_div_real_bounds (r * (SCALE_NAT + t6)) 22517998136852480 (by decide)
  have h4 := nat_div_real_bounds (r * (SCALE_NAT + t5)) 18014398509481984 (by decide)
  have h3 := nat_div_real_bounds (r * (SCALE_NAT + t4)) 13510798882111488 (by decide)
  have h2 := nat_div_real_bounds (r * (SCALE_NAT + t3)) 9007199254740992 (by decide)
  have h1 := nat_div_real_bounds (r * (SCALE_NAT + t2)) SCALE_NAT scale_nat_pos
  have c5 : (22517998136852480 : ℝ) = 5 * S := by unfold S SCALE_NAT; norm_num
  have c4 : (18014398509481984 : ℝ) = 4 * S := by unfold S SCALE_NAT; norm_num
  have c3 : (13510798882111488 : ℝ) = 3 * S := by unfold S SCALE_NAT; norm_num
  have c2 : (9007199254740992 : ℝ) = 2 * S := by unfold S SCALE_NAT; norm_num
  set invS : ℝ := 1 / S
  have hinvS : 0 < invS := by dsimp [invS]; positivity
  set u6 : ℝ := (t6 : ℝ) / S
  set u5 : ℝ := (t5 : ℝ) / S
  set u4 : ℝ := (t4 : ℝ) / S
  set u3 : ℝ := (t3 : ℝ) / S
  set u2 : ℝ := (t2 : ℝ) / S
  set u1 : ℝ := (t1 : ℝ) / S
  have hu6_hi : u6 ≤ x / 6 := by
    have h6' : (t6 : ℝ) ≤ (r : ℝ) / 6 := by simpa [t6] using h6.2
    dsimp [u6, x]; rw [div_div, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right h6' hS_pos.le
  have hu6_lo : x / 6 - invS < u6 := by
    have h6' : (r : ℝ) / 6 - 1 < (t6 : ℝ) := by simpa [t6] using h6.1
    dsimp [u6, x, invS]
    have hdiv := div_lt_div_of_pos_right h6' hS_pos
    rw [sub_div, div_div, mul_comm (6 : ℝ) S, ← div_div] at hdiv
    exact hdiv
  have step_hi (k : ℝ) (hk : 0 < k) (tk tprev : Nat) (uprev : ℝ) (hup : uprev = (tprev : ℝ) / S)
      (hd : (tk : ℝ) ≤ (r : ℝ) * (S + (tprev : ℝ)) / (k * S)) :
      (tk : ℝ) / S ≤ x * (1 + uprev) / k := by
    rw [hup]; dsimp [x]; field_simp [hS_pos.ne', hk.ne'] at hd ⊢; nlinarith only [hd]
  have step_lo (k : ℝ) (hk : 0 < k) (tk tprev : Nat) (uprev : ℝ) (hup : uprev = (tprev : ℝ) / S)
      (hd : (r : ℝ) * (S + (tprev : ℝ)) / (k * S) - 1 < (tk : ℝ)) :
      x * (1 + uprev) / k - invS < (tk : ℝ) / S := by
    rw [hup]; dsimp [x, invS]; field_simp [hS_pos.ne', hk.ne'] at hd ⊢; nlinarith only [hd]
  have hu5_hi := step_hi 5 (by norm_num) t5 t6 u6 rfl (by simpa [t5, S, c5] using h5.2)
  have hu4_hi := step_hi 4 (by norm_num) t4 t5 u5 rfl (by simpa [t4, S, c4] using h4.2)
  have hu3_hi := step_hi 3 (by norm_num) t3 t4 u4 rfl (by simpa [t3, S, c3] using h3.2)
  have hu2_hi := step_hi 2 (by norm_num) t2 t3 u3 rfl (by simpa [t2, S, c2] using h2.2)
  have hu1_hi := step_hi 1 (by norm_num) t1 t2 u2 rfl (by simpa [t1, S, one_mul] using h1.2)
  have hu5_lo := step_lo 5 (by norm_num) t5 t6 u6 rfl (by simpa [t5, S, c5] using h5.1)
  have hu4_lo := step_lo 4 (by norm_num) t4 t5 u5 rfl (by simpa [t4, S, c4] using h4.1)
  have hu3_lo := step_lo 3 (by norm_num) t3 t4 u4 rfl (by simpa [t3, S, c3] using h3.1)
  have hu2_lo := step_lo 2 (by norm_num) t2 t3 u3 rfl (by simpa [t2, S, c2] using h2.1)
  have hu1_lo := step_lo 1 (by norm_num) t1 t2 u2 rfl (by simpa [t1, S, one_mul] using h1.1)
  set P6 : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720
  have hP6_eq : P6 = ∑ j ∈ Finset.range 7, x ^ j / (j.factorial : ℝ) := by
    simp only [P6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  have hlo_le_P6 : 1 + u1 ≤ P6 := by
    have b5 : u5 ≤ x / 5 + x ^ 2 / 30 := by nlinarith only [hx0, hu5_hi, hu6_hi]
    have b4 : u4 ≤ x / 4 + x ^ 2 / 20 + x ^ 3 / 120 := by nlinarith only [hx0, hu4_hi, b5]
    have b3 : u3 ≤ x / 3 + x ^ 2 / 12 + x ^ 3 / 60 + x ^ 4 / 360 := by nlinarith only [hx0, hu3_hi, b4]
    have b2 : u2 ≤ x / 2 + x ^ 2 / 6 + x ^ 3 / 24 + x ^ 4 / 120 + x ^ 5 / 720 := by nlinarith only [hx0, hu2_hi, b3]
    dsimp [P6]; nlinarith only [hx0, hu1_hi, b2]
  have hP6_le_lo : P6 - 3 / 2 * invS ≤ 1 + u1 := by
    have b5 : x / 5 + x ^ 2 / 30 - 101 / 100 * invS ≤ u5 := by nlinarith only [hx0, hx_le, hinvS, hu5_lo, hu6_lo]
    have b4 : x / 4 + x ^ 2 / 20 + x ^ 3 / 120 - 102 / 100 * invS ≤ u4 := by nlinarith only [hx0, hx_le, hinvS, hu4_lo, b5]
    have b3 : x / 3 + x ^ 2 / 12 + x ^ 3 / 60 + x ^ 4 / 360 - 103 / 100 * invS ≤ u3 := by nlinarith only [hx0, hx_le, hinvS, hu3_lo, b4]
    have b2 : x / 2 + x ^ 2 / 6 + x ^ 3 / 24 + x ^ 4 / 120 + x ^ 5 / 720 - 105 / 100 * invS ≤ u2 := by nlinarith only [hx0, hx_le, hinvS, hu2_lo, b3]
    dsimp [P6]; nlinarith only [hx0, hx_le, hinvS, hu1_lo, b2]
  have hP6_le_exp : P6 ≤ Real.exp x := by
    rw [hP6_eq]; exact Real.sum_le_exp_of_nonneg hx0 7
  have hexp_rem : Real.exp x - P6 ≤ 1 / 2 * invS := by
    have hbd := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; linarith) (n := 7) (by norm_num)
    rw [← hP6_eq] at hbd
    have hsub : Real.exp x - P6 ≤ |Real.exp x - P6| := le_abs_self _
    have hp : |x| ^ 7 ≤ (1 / 64 : ℝ) ^ 7 := by
      rw [abs_of_nonneg hx0]; exact pow_le_pow_left₀ hx0 hx_le 7
    have hnum : (1 / 64 : ℝ) ^ 7 * ((7 : ℕ).succ / ((7 : ℕ).factorial * (7 : ℕ))) ≤ 1 / 2 * invS := by
      unfold invS S SCALE_NAT; norm_num [Nat.factorial]
    have hpos : (0 : ℝ) ≤ (7 : ℕ).succ / ((7 : ℕ).factorial * (7 : ℕ)) := by positivity
    exact hsub.trans (hbd.trans ((mul_le_mul_of_nonneg_right hp hpos).trans hnum))
  have hlo_real : toReal (.ofNat (expTinyLo r)) = 1 + u1 := by
    have heq : expTinyLo r = SCALE_NAT + t1 := rfl
    have hSN : (SCALE_NAT : ℝ) ≠ 0 := hS_pos.ne'
    rw [heq, toReal, hS_eq, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add]
    dsimp [u1, S]; field_simp [hSN]
  have hhi_real : toReal (.ofNat (Nat.add (expTinyLo r) 2)) = 1 + u1 + 2 * invS := by
    have heq : Nat.add (expTinyLo r) 2 = SCALE_NAT + t1 + 2 := rfl
    have hSN : (SCALE_NAT : ℝ) ≠ 0 := hS_pos.ne'
    rw [heq, toReal, hS_eq, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    dsimp [u1, S, invS]; field_simp [hSN]
  rw [hx_eq]
  unfold expTiny mem
  rw [hlo_real, hhi_real]
  exact ⟨hlo_le_P6.trans hP6_le_exp, by linarith only [hP6_le_lo, hexp_rem]⟩

def expFracTab (j : Nat) : Ival :=
  if Nat.ble j 31 then
    if Nat.ble j 15 then
      if Nat.ble j 7 then
        if Nat.ble j 3 then
          if Nat.ble j 1 then
            if Nat.ble j 0 then
              ⟨Int.ofNat 4503599627370496, Int.ofNat 4503599627370496⟩
            else
              ⟨Int.ofNat 4574521001893432, Int.ofNat 4574521001893434⟩
          else
            if Nat.ble j 2 then
              ⟨Int.ofNat 4646559225554922, Int.ofNat 4646559225554927⟩
            else
              ⟨Int.ofNat 4719731886169735, Int.ofNat 4719731886169744⟩
        else
          if Nat.ble j 5 then
            if Nat.ble j 4 then
              ⟨Int.ofNat 4794056848520424, Int.ofNat 4794056848520435⟩
            else
              ⟨Int.ofNat 4869552258718927, Int.ofNat 4869552258718941⟩
          else
            if Nat.ble j 6 then
              ⟨Int.ofNat 4946236548636867, Int.ofNat 4946236548636887⟩
            else
              ⟨Int.ofNat 5024128440405613, Int.ofNat 5024128440405636⟩
      else
        if Nat.ble j 11 then
          if Nat.ble j 9 then
            if Nat.ble j 8 then
              ⟨Int.ofNat 5103246950987201, Int.ofNat 5103246950987225⟩
            else
              ⟨Int.ofNat 5183611396817238, Int.ofNat 5183611396817266⟩
          else
            if Nat.ble j 10 then
              ⟨Int.ofNat 5265241398520937, Int.ofNat 5265241398520968⟩
            else
              ⟨Int.ofNat 5348156885703397, Int.ofNat 5348156885703431⟩
        else
          if Nat.ble j 13 then
            if Nat.ble j 12 then
              ⟨Int.ofNat 5432378101815326, Int.ofNat 5432378101815371⟩
            else
              ⟨Int.ofNat 5517925609095405, Int.ofNat 5517925609095454⟩
          else
            if Nat.ble j 14 then
              ⟨Int.ofNat 5604820293590448, Int.ofNat 5604820293590500⟩
            else
              ⟨Int.ofNat 5693083370254651, Int.ofNat 5693083370254707⟩
    else
      if Nat.ble j 23 then
        if Nat.ble j 19 then
          if Nat.ble j 17 then
            if Nat.ble j 16 then
              ⟨Int.ofNat 5782736388129131, Int.ofNat 5782736388129186⟩
            else
              ⟨Int.ofNat 5873801235603010, Int.ofNat 5873801235603070⟩
          else
            if Nat.ble j 18 then
              ⟨Int.ofNat 5966300145757398, Int.ofNat 5966300145757464⟩
            else
              ⟨Int.ofNat 6060255701793484, Int.ofNat 6060255701793555⟩
        else
          if Nat.ble j 21 then
            if Nat.ble j 20 then
              ⟨Int.ofNat 6155690842546127, Int.ofNat 6155690842546200⟩
            else
              ⟨Int.ofNat 6252628868084271, Int.ofNat 6252628868084349⟩
          else
            if Nat.ble j 22 then
              ⟨Int.ofNat 6351093445399560, Int.ofNat 6351093445399641⟩
            else
              ⟨Int.ofNat 6451108614184520, Int.ofNat 6451108614184606⟩
      else
        if Nat.ble j 27 then
          if Nat.ble j 25 then
            if Nat.ble j 24 then
              ⟨Int.ofNat 6552698792701746, Int.ofNat 6552698792701856⟩
            else
              ⟨Int.ofNat 6655888783745539, Int.ofNat 6655888783745654⟩
          else
            if Nat.ble j 26 then
              ⟨Int.ofNat 6760703780697351, Int.ofNat 6760703780697472⟩
            else
              ⟨Int.ofNat 6867169373676675, Int.ofNat 6867169373676802⟩
        else
          if Nat.ble j 29 then
            if Nat.ble j 28 then
              ⟨Int.ofNat 6975311555788747, Int.ofNat 6975311555788877⟩
            else
              ⟨Int.ofNat 7085156729470648, Int.ofNat 7085156729470784⟩
          else
            if Nat.ble j 30 then
              ⟨Int.ofNat 7196731712937344, Int.ofNat 7196731712937486⟩
            else
              ⟨Int.ofNat 7310063746729239, Int.ofNat 7310063746729387⟩
  else
    if Nat.ble j 47 then
      if Nat.ble j 39 then
        if Nat.ble j 35 then
          if Nat.ble j 33 then
            if Nat.ble j 32 then
              ⟨Int.ofNat 7425180500362837, Int.ofNat 7425180500362979⟩
            else
              ⟨Int.ofNat 7542110079086090, Int.ofNat 7542110079086239⟩
          else
            if Nat.ble j 34 then
              ⟨Int.ofNat 7660881030740240, Int.ofNat 7660881030740397⟩
            else
              ⟨Int.ofNat 7781522352729604, Int.ofNat 7781522352729768⟩
        else
          if Nat.ble j 37 then
            if Nat.ble j 36 then
              ⟨Int.ofNat 7904063499101165, Int.ofNat 7904063499101341⟩
            else
              ⟨Int.ofNat 8028534387735667, Int.ofNat 8028534387735851⟩
          else
            if Nat.ble j 38 then
              ⟨Int.ofNat 8154965407651911, Int.ofNat 8154965407652103⟩
            else
              ⟨Int.ofNat 8283387426426114, Int.ofNat 8283387426426313⟩
      else
        if Nat.ble j 43 then
          if Nat.ble j 41 then
            if Nat.ble j 40 then
              ⟨Int.ofNat 8413831797728087, Int.ofNat 8413831797728288⟩
            else
              ⟨Int.ofNat 8546330368976097, Int.ofNat 8546330368976306⟩
          else
            if Nat.ble j 42 then
              ⟨Int.ofNat 8680915489112271, Int.ofNat 8680915489112488⟩
            else
              ⟨Int.ofNat 8817620016500455, Int.ofNat 8817620016500680⟩
        else
          if Nat.ble j 45 then
            if Nat.ble j 44 then
              ⟨Int.ofNat 8956477326948431, Int.ofNat 8956477326948661⟩
            else
              ⟨Int.ofNat 9097521321856470, Int.ofNat 9097521321856709⟩
          else
            if Nat.ble j 46 then
              ⟨Int.ofNat 9240786436494223, Int.ofNat 9240786436494470⟩
            else
              ⟨Int.ofNat 9386307648407930, Int.ofNat 9386307648408186⟩
    else
      if Nat.ble j 55 then
        if Nat.ble j 51 then
          if Nat.ble j 49 then
            if Nat.ble j 48 then
              ⟨Int.ofNat 9534120485960011, Int.ofNat 9534120485960332⟩
            else
              ⟨Int.ofNat 9684261037003257, Int.ofNat 9684261037003588⟩
          else
            if Nat.ble j 50 then
              ⟨Int.ofNat 9836765957691378, Int.ofNat 9836765957691718⟩
            else
              ⟨Int.ofNat 9991672481428530, Int.ofNat 9991672481428880⟩
        else
          if Nat.ble j 53 then
            if Nat.ble j 52 then
              ⟨Int.ofNat 10149018427959667, Int.ofNat 10149018427960031⟩
            else
              ⟨Int.ofNat 10308842212604076, Int.ofNat 10308842212604452⟩
          else
            if Nat.ble j 54 then
              ⟨Int.ofNat 10471182855634286, Int.ofNat 10471182855634674⟩
            else
              ⟨Int.ofNat 10636079991802712, Int.ofNat 10636079991803111⟩
      else
        if Nat.ble j 59 then
          if Nat.ble j 57 then
            if Nat.ble j 56 then
              ⟨Int.ofNat 10803573880018297, Int.ofNat 10803573880018701⟩
            else
              ⟨Int.ofNat 10973705413175552, Int.ofNat 10973705413175968⟩
          else
            if Nat.ble j 58 then
              ⟨Int.ofNat 11146516128138374, Int.ofNat 11146516128138803⟩
            else
              ⟨Int.ofNat 11322048215881087, Int.ofNat 11322048215881528⟩
        else
          if Nat.ble j 61 then
            if Nat.ble j 60 then
              ⟨Int.ofNat 11500344531789181, Int.ofNat 11500344531789635⟩
            else
              ⟨Int.ofNat 11681448606122279, Int.ofNat 11681448606122746⟩
          else
            if Nat.ble j 62 then
              ⟨Int.ofNat 11865404654641835, Int.ofNat 11865404654642317⟩
            else
              ⟨Int.ofNat 12052257589406236, Int.ofNat 12052257589406732⟩

def expIntTab (k : Nat) : Ival :=
  if Nat.ble k 16 then
    if Nat.ble k 8 then
      if Nat.ble k 4 then
        if Nat.ble k 2 then
          if Nat.ble k 1 then
            if Nat.ble k 0 then
              ⟨Int.ofNat 506813370, Int.ofNat 506813371⟩
            else
              ⟨Int.ofNat 1377661576, Int.ofNat 1377661577⟩
          else
            ⟨Int.ofNat 3744872429, Int.ofNat 3744872430⟩
        else
          if Nat.ble k 3 then
            ⟨Int.ofNat 10179618674, Int.ofNat 10179618676⟩
          else
            ⟨Int.ofNat 27671072464, Int.ofNat 27671072465⟩
      else
        if Nat.ble k 6 then
          if Nat.ble k 5 then
            ⟨Int.ofNat 75217773455, Int.ofNat 75217773456⟩
          else
            ⟨Int.ofNat 204463106760, Int.ofNat 204463106762⟩
        else
          if Nat.ble k 7 then
            ⟨Int.ofNat 555788347698, Int.ofNat 555788347699⟩
          else
            ⟨Int.ofNat 1510789366018, Int.ofNat 1510789366019⟩
    else
      if Nat.ble k 12 then
        if Nat.ble k 10 then
          if Nat.ble k 9 then
            ⟨Int.ofNat 4106751280276, Int.ofNat 4106751280278⟩
          else
            ⟨Int.ofNat 11163307379177, Int.ofNat 11163307379180⟩
        else
          if Nat.ble k 11 then
            ⟨Int.ofNat 30345015594320, Int.ofNat 30345015594327⟩
          else
            ⟨Int.ofNat 82486304474349, Int.ofNat 82486304474363⟩
      else
        if Nat.ble k 14 then
          if Nat.ble k 13 then
            ⟨Int.ofNat 224221022549368, Int.ofNat 224221022549395⟩
          else
            ⟨Int.ofNat 609495931154465, Int.ofNat 609495931154514⟩
        else
          if Nat.ble k 15 then
            ⟨Int.ofNat 1656781714176942, Int.ofNat 1656781714177006⟩
          else
            ⟨Int.ofNat 4503599627370496, Int.ofNat 4503599627370496⟩
  else
    if Nat.ble k 24 then
      if Nat.ble k 20 then
        if Nat.ble k 18 then
          if Nat.ble k 17 then
            ⟨Int.ofNat 12242053029735913, Int.ofNat 12242053029736382⟩
          else
            ⟨Int.ofNat 33277350293762496, Int.ofNat 33277350293765047⟩
        else
          if Nat.ble k 19 then
            ⟨Int.ofNat 90457216602799137, Int.ofNat 90457216602809538⟩
          else
            ⟨Int.ofNat 245888208144368043, Int.ofNat 245888208144405743⟩
      else
        if Nat.ble k 22 then
          if Nat.ble k 21 then
            ⟨Int.ofNat 668393448031178305, Int.ofNat 668393448031306392⟩
          else
            ⟨Int.ofNat 1816881764044202506, Int.ofNat 1816881764044620326⟩
        else
          if Nat.ble k 23 then
            ⟨Int.ofNat 4938796683659876116, Int.ofNat 4938796683661201077⟩
          else
            ⟨Int.ofNat 13425041279646179946, Int.ofNat 13425041279650296647⟩
    else
      if Nat.ble k 28 then
        if Nat.ble k 26 then
          if Nat.ble k 25 then
            ⟨Int.ofNat 36493045756774081946, Int.ofNat 36493045756786670370⟩
          else
            ⟨Int.ofNat 99198383145761560256, Int.ofNat 99198383145799579850⟩
        else
          if Nat.ble k 27 then
            ⟨Int.ofNat 269649162317636523096, Int.ofNat 269649162317750201481⟩
          else
            ⟨Int.ofNat 732982417987220891164, Int.ofNat 732982417987558012402⟩
      else
        if Nat.ble k 30 then
          if Nat.ble k 29 then
            ⟨Int.ofNat 1992452787394596943423, Int.ofNat 1992452787395589665956⟩
          else
            ⟨Int.ofNat 5416048206037202924538, Int.ofNat 5416048206040108916871⟩
        else
          if Nat.ble k 31 then
            ⟨Int.ofNat 14722345420528858735415, Int.ofNat 14722345420537322062978⟩
          else
            ⟨Int.ofNat 40019484028920069449162, Int.ofNat 40019484028944612874616⟩

def checkExpFracStep (j : Nat) : Bool :=
  if Nat.beq j 0 then
    let e := expFracTab 0
    fastBle e.lo SCALE && fastBle SCALE e.hi
  else if Nat.beq j 1 then
    let r := expTiny EXP_STEP_NAT
    let e := expFracTab 1
    fastBle e.lo r.lo && fastBle r.hi e.hi
  else
    let r := if Nat.beq (Nat.mod j 2) 0 then (expFracTab (Nat.div j 2)).sq
             else (expFracTab (Nat.sub j 1)).mul (expFracTab 1)
    let e := expFracTab j
    fastBle e.lo r.lo && fastBle r.hi e.hi

def checkExpFracAll : Nat → Bool
  | 0 => true
  | n + 1 => checkExpFracStep n && checkExpFracAll n

theorem checkExpFracAll_ok : checkExpFracAll 64 = true := by decide +kernel

private lemma checkExpFracAll_get : ∀ {n j : Nat}, checkExpFracAll n = true → j < n →
    checkExpFracStep j = true
  | 0, _, _, hj => by omega
  | n + 1, j, h, hj => by
    simp only [checkExpFracAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · exact checkExpFracAll_get h.2 hlt
    · exact h.1

private lemma nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.beq_eq.mp hb) h

private lemma nat_mod_eq_mod (a b : Nat) : Nat.mod a b = a % b := rfl

lemma expFracTab_mem : ∀ (j : Nat), j < 64 → (expFracTab j).mem (Real.exp ((j : ℝ) / 64)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hstep := checkExpFracAll_get checkExpFracAll_ok hj
    unfold checkExpFracStep at hstep
    by_cases h0 : j = 0
    · subst h0
      simp only [Nat.beq_eq, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
      have h1 : (Ival.mk SCALE SCALE).mem (Real.exp ((0 : ℝ) / 64)) := by
        simpa [one] using one_mem
      exact mem_mono hstep.1 hstep.2 (by simpa using h1)
    · have h0b : Nat.beq j 0 = false := nat_beq_false h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases h1 : j = 1
      · subst h1
        simp only [Nat.beq_eq, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
        have ht := expTiny_mem (r := EXP_STEP_NAT) le_rfl
        have hr : toReal (.ofNat EXP_STEP_NAT) = (1 : ℝ) / 64 := by
          unfold toReal SCALE_R SCALE EXP_STEP_NAT; norm_num
        rw [hr] at ht
        exact mem_mono hstep.1 hstep.2 (by simpa using ht)
      · have h1b : Nat.beq j 1 = false := nat_beq_false h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hev : j % 2 = 0
        · have hevb : Nat.beq (Nat.mod j 2) 0 = true := Nat.beq_eq.mpr (by rw [nat_mod_eq_mod]; exact hev)
          simp only [hevb, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
          have hhalf := ih (j / 2) (by omega) (by omega)
          have hsq := sq_mem hhalf
          have hexp : (Real.exp (((j / 2 : Nat) : ℝ) / 64)) ^ 2 = Real.exp ((j : ℝ) / 64) := by
            rw [← Real.exp_nat_mul]
            congr 1
            have hd : 2 * (j / 2) = j := by omega
            have hdR : (2 : ℝ) * ((j / 2 : Nat) : ℝ) = (j : ℝ) := by exact_mod_cast hd
            linarith
          rw [hexp] at hsq
          exact mem_mono hstep.1 hstep.2 hsq
        · have hevb : Nat.beq (Nat.mod j 2) 0 = false := nat_beq_false (by rw [nat_mod_eq_mod]; exact hev)
          simp only [hevb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
          have hp := ih (j - 1) (by omega) (by omega)
          have h1m := ih 1 (by omega) (by omega)
          have hmul := mul_mem hp h1m
          simp only [Nat.cast_one] at hmul
          have hexp : Real.exp (((j - 1 : Nat) : ℝ) / 64) * Real.exp ((1 : ℝ) / 64) =
              Real.exp ((j : ℝ) / 64) := by
            rw [← Real.exp_add]; congr 1
            have hs : ((j - 1 : Nat) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 = j)
            linarith
          rw [hexp] at hmul
          exact mem_mono hstep.1 hstep.2 hmul

def checkExpIntPosStep (d : Nat) : Bool :=
  if Nat.beq d 0 then
    let e := expIntTab 16
    fastBle e.lo SCALE && fastBle SCALE e.hi
  else if Nat.beq d 1 then
    let r := (expFracTab 32).sq
    let e := expIntTab 17
    fastBle e.lo r.lo && fastBle r.hi e.hi
  else
    let r := if Nat.beq (Nat.mod d 2) 0 then (expIntTab (Nat.add 16 (Nat.div d 2))).sq
             else (expIntTab (Nat.add 16 (Nat.sub d 1))).mul (expIntTab 17)
    let e := expIntTab (Nat.add 16 d)
    fastBle e.lo r.lo && fastBle r.hi e.hi

def checkExpIntNegStep (d : Nat) : Bool :=
  if Nat.beq d 0 then true
  else if Nat.beq d 1 then
    let e1 := expIntTab 17
    fastBle 1 e1.lo &&
    let r := e1.inv
    let e := expIntTab 15
    fastBle e.lo r.lo && fastBle r.hi e.hi
  else
    let r := if Nat.beq (Nat.mod d 2) 0 then (expIntTab (Nat.sub 16 (Nat.div d 2))).sq
             else (expIntTab (Nat.sub 16 (Nat.sub d 1))).mul (expIntTab 15)
    let e := expIntTab (Nat.sub 16 d)
    fastBle e.lo r.lo && fastBle r.hi e.hi

def checkExpIntAll : Nat → Bool
  | 0 => true
  | n + 1 => checkExpIntPosStep n && checkExpIntNegStep n && checkExpIntAll n

theorem checkExpIntAll_ok : checkExpIntAll 17 = true := by decide +kernel

private lemma checkExpIntAll_get : ∀ {n d : Nat}, checkExpIntAll n = true → d < n →
    checkExpIntPosStep d = true ∧ checkExpIntNegStep d = true
  | 0, _, _, hd => by omega
  | n + 1, d, h, hd => by
    simp only [checkExpIntAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
    · exact checkExpIntAll_get h.2 hlt
    · exact h.1

private lemma expIntTab_pos_mem : ∀ (d : Nat), d ≤ 16 → (expIntTab (16 + d)).mem (Real.exp (d : ℝ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have hstep := (checkExpIntAll_get checkExpIntAll_ok (Nat.lt_succ_of_le hd)).1
    unfold checkExpIntPosStep at hstep
    by_cases h0 : d = 0
    · subst h0
      simp only [Nat.beq_eq, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
      exact mem_mono hstep.1 hstep.2 (by simpa [one] using one_mem)
    · have h0b : Nat.beq d 0 = false := nat_beq_false h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases h1 : d = 1
      · subst h1
        simp only [Nat.beq_eq, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
        have h32 := expFracTab_mem 32 (by omega)
        have hsq := sq_mem h32
        simp only [Nat.cast_ofNat] at hsq
        have hexp : (Real.exp ((32 : ℝ) / 64)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hexp] at hsq
        exact mem_mono hstep.1 hstep.2 (by simpa using hsq)
      · have h1b : Nat.beq d 1 = false := nat_beq_false h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hev : d % 2 = 0
        · have hevb : Nat.beq (Nat.mod d 2) 0 = true := Nat.beq_eq.mpr (by rw [nat_mod_eq_mod]; exact hev)
          simp only [hevb, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
          have hhalf := ih (d / 2) (by omega) (by omega)
          have hsq := sq_mem hhalf
          have hexp : (Real.exp ((d / 2 : Nat) : ℝ)) ^ 2 = Real.exp (d : ℝ) := by
            rw [← Real.exp_nat_mul]; congr 1
            have : (2 : ℝ) * ((d / 2 : Nat) : ℝ) = (d : ℝ) := by exact_mod_cast (by omega : 2 * (d / 2) = d)
            linarith
          rw [hexp] at hsq
          exact mem_mono hstep.1 hstep.2 hsq
        · have hevb : Nat.beq (Nat.mod d 2) 0 = false := nat_beq_false (by rw [nat_mod_eq_mod]; exact hev)
          simp only [hevb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
          have hp := ih (d - 1) (by omega) (by omega)
          have h1m := ih 1 (by omega) (by omega)
          have hmul := mul_mem hp h1m
          simp only [Nat.cast_one] at hmul
          have hexp : Real.exp ((d - 1 : Nat) : ℝ) * Real.exp (1 : ℝ) = Real.exp (d : ℝ) := by
            rw [← Real.exp_add]; congr 1
            exact_mod_cast (by omega : d - 1 + 1 = d)
          rw [hexp] at hmul
          exact mem_mono hstep.1 hstep.2 hmul

private lemma expIntTab_neg_mem : ∀ (d : Nat), d ≤ 16 → (expIntTab (16 - d)).mem (Real.exp (-(d : ℝ))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases h0 : d = 0
    · subst h0; simpa using expIntTab_pos_mem 0 (by omega)
    · have hstep := (checkExpIntAll_get checkExpIntAll_ok (Nat.lt_succ_of_le hd)).2
      unfold checkExpIntNegStep at hstep
      have h0b : Nat.beq d 0 = false := nat_beq_false h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases h1 : d = 1
      · subst h1
        simp only [Nat.beq_eq, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
        have he1 := expIntTab_pos_mem 1 (by omega)
        have hlo1 : (0 : Int) < (expIntTab 17).lo := by linarith only [hstep.1]
        have hinv := inv_mem he1 (Or.inl hlo1)
        rw [← Real.exp_neg] at hinv
        exact mem_mono hstep.2.1 hstep.2.2 hinv
      · have h1b : Nat.beq d 1 = false := nat_beq_false h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hev : d % 2 = 0
        · have hevb : Nat.beq (Nat.mod d 2) 0 = true := Nat.beq_eq.mpr (by rw [nat_mod_eq_mod]; exact hev)
          simp only [hevb, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
          have hhalf := ih (d / 2) (by omega) (by omega)
          have hsq := sq_mem hhalf
          have hexp : (Real.exp (-((d / 2 : Nat) : ℝ))) ^ 2 = Real.exp (-(d : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1
            have : (2 : ℝ) * ((d / 2 : Nat) : ℝ) = (d : ℝ) := by exact_mod_cast (by omega : 2 * (d / 2) = d)
            linarith
          rw [hexp] at hsq
          exact mem_mono hstep.1 hstep.2 hsq
        · have hevb : Nat.beq (Nat.mod d 2) 0 = false := nat_beq_false (by rw [nat_mod_eq_mod]; exact hev)
          simp only [hevb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, fastBle_eq, decide_eq_true_eq] at hstep
          have hp := ih (d - 1) (by omega) (by omega)
          have h1m := ih 1 (by omega) (by omega)
          have hmul := mul_mem hp h1m
          simp only [Nat.cast_one] at hmul
          have hexp : Real.exp (-((d - 1 : Nat) : ℝ)) * Real.exp (-(1 : ℝ)) = Real.exp (-(d : ℝ)) := by
            rw [← Real.exp_add]; congr 1
            have : ((d - 1 : Nat) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
            linarith
          rw [hexp] at hmul
          exact mem_mono hstep.1 hstep.2 hmul

lemma expIntTab_mem {k : Nat} (hk : k < 33) : (expIntTab k).mem (Real.exp ((k : ℝ) - 16)) := by
  by_cases h16 : 16 ≤ k
  · have h := expIntTab_pos_mem (k - 16) (by omega)
    have hk1 : 16 + (k - 16) = k := by omega
    have hkR : ((k - 16 : Nat) : ℝ) = (k : ℝ) - 16 := by
      have : ((k - 16 : Nat) : ℝ) + 16 = (k : ℝ) := by exact_mod_cast (by omega : k - 16 + 16 = k)
      linarith
    rwa [hk1, hkR] at h
  · have h := expIntTab_neg_mem (16 - k) (by omega)
    have hk1 : 16 - (16 - k) = k := by omega
    have hkR : -((16 - k : Nat) : ℝ) = (k : ℝ) - 16 := by
      have : ((16 - k : Nat) : ℝ) + (k : ℝ) = 16 := by exact_mod_cast (by omega : 16 - k + k = 16)
      linarith
    rwa [hk1, hkR] at h

/-- Fast table-driven point exponential: straight-line 6-step `Nat` Horner + pre-verified `expFracTab`/`expIntTab`. -/
def expPt (a : Int) : Ival :=
  if fastBle NEG16_SCALE a && fastBle a POS17_SCALE_M1 then
    match fastAdd a (Int.ofNat POS16_SCALE_NAT) with
    | .ofNat u =>
      let q := Nat.div u EXP_STEP_NAT
      let r := Nat.mod u EXP_STEP_NAT
      let k := Nat.div q 64
      let j := Nat.mod q 64
      let er := expTiny r
      let ej := if Nat.beq j 0 then er else (expFracTab j).mul er
      if Nat.beq k 16 then ej else (expIntTab k).mul ej
    | _ => bad
  else expPtRef a

lemma expPt_mem {a : Int} (ha : a ≤ 64 * SCALE) :
    (expPt a).mem (Real.exp (toReal a)) := by
  unfold expPt
  by_cases hdom : (fastBle NEG16_SCALE a && fastBle a POS17_SCALE_M1) = true
  · rw [if_pos hdom]
    have hdom' : -16 * SCALE ≤ a ∧ a ≤ 17 * SCALE - 1 := by
      have h1 : NEG16_SCALE = -16 * SCALE := rfl
      have h2 : POS17_SCALE_M1 = 17 * SCALE - 1 := rfl
      simpa [Bool.and_eq_true, fastBle_eq, h1, h2] using hdom
    have hadd : fastAdd a (Int.ofNat POS16_SCALE_NAT) = a + 16 * SCALE := by
      rw [fastAdd_eq]; rfl
    have hnn : 0 ≤ a + 16 * SCALE := by omega
    cases hu : fastAdd a (Int.ofNat POS16_SCALE_NAT) with
    | negSucc m =>
      rw [hadd] at hu; omega
    | ofNat u =>
      dsimp only
      have hu_eq : (u : Int) = a + 16 * SCALE := by
        rw [hadd] at hu; exact (Int.ofNat_eq_natCast u).symm.trans hu.symm
      have hu_lt : u < 33 * SCALE_NAT := by
        have hSN : (SCALE_NAT : Int) = SCALE := rfl
        omega
      set q := Nat.div u EXP_STEP_NAT
      set r := Nat.mod u EXP_STEP_NAT
      set k := Nat.div q 64
      set j := Nat.mod q 64
      have hr_lt : r < EXP_STEP_NAT := Nat.mod_lt u (by decide)
      have hj_lt : j < 64 := Nat.mod_lt q (by decide)
      have hq_lt : q < 33 * 64 := by
        have hstep : SCALE_NAT = 64 * EXP_STEP_NAT := rfl
        have hpos : 0 < EXP_STEP_NAT := by decide
        have h1 : EXP_STEP_NAT * q + r = u := Nat.div_add_mod u EXP_STEP_NAT
        nlinarith only [hu_lt, hstep, hpos, h1]
      have hk_lt : k < 33 := by
        have h2 : 64 * k + j = q := Nat.div_add_mod q 64
        omega
      have hdecomp : u = (64 * k + j) * EXP_STEP_NAT + r := by
        have h1 : EXP_STEP_NAT * q + r = u := Nat.div_add_mod u EXP_STEP_NAT
        have h2 : 64 * k + j = q := Nat.div_add_mod q 64
        nlinarith only [h1, h2]
      have hreal_eq : toReal a = ((k : ℝ) - 16) + ((j : ℝ) / 64 + toReal (.ofNat r)) := by
        have hS_pos : (0 : ℝ) < SCALE_R := scale_r_pos
        have hstepR : (EXP_STEP_NAT : ℝ) = SCALE_R / 64 := by unfold EXP_STEP_NAT SCALE_R SCALE; norm_num
        have huR : (u : ℝ) = (a : ℝ) + 16 * SCALE_R := by
          have : ((u : Int) : ℝ) = ((a + 16 * SCALE : Int) : ℝ) := by exact_mod_cast hu_eq
          simpa [SCALE_R] using this
        have hdecR : (u : ℝ) = (64 * (k : ℝ) + (j : ℝ)) * (EXP_STEP_NAT : ℝ) + (r : ℝ) := by
          exact_mod_cast hdecomp
        unfold toReal
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [hstepR] at hdecR
        have : (a : ℝ) = ((k : ℝ) - 16) * SCALE_R + (j : ℝ) * (SCALE_R / 64) + (r : ℝ) := by linarith only [huR, hdecR]
        rw [this]; field_simp [hS_pos.ne']; ring
      have her := expTiny_mem hr_lt.le
      have hej : (if Nat.beq j 0 then expTiny r else (expFracTab j).mul (expTiny r)).mem
          (Real.exp ((j : ℝ) / 64 + toReal (.ofNat r))) := by
        by_cases hj0 : j = 0
        · simp only [hj0, Nat.cast_zero, zero_div, zero_add]
          exact her
        · have hjb : Nat.beq j 0 = false := nat_beq_false hj0
          simp only [hjb, Bool.false_eq_true, ↓reduceIte]
          rw [Real.exp_add]
          exact mul_mem (expFracTab_mem j hj_lt) her
      rw [hreal_eq]
      by_cases hk16 : k = 16
      · simp only [hk16, Nat.cast_ofNat, sub_self, zero_add]
        exact hej
      · have hkb : Nat.beq k 16 = false := nat_beq_false hk16
        simp only [hkb, Bool.false_eq_true, ↓reduceIte]
        rw [Real.exp_add]
        exact mul_mem (expIntTab_mem hk_lt) hej
  · simp only [hdom, Bool.false_eq_true, ↓reduceIte]; exact expPtRef_mem ha

def iexp : Ival → Ival
  | ⟨a, b⟩ =>
    if fastBle a b && fastBle b POS64_SCALE then
      if fastBeq a b then expPt a
      else ⟨(expPt a).lo, (expPt b).hi⟩
    else bad

lemma iexp_mem {I : Ival} {x : ℝ} (hx : I.mem x) (hhi : I.hi ≤ 64 * SCALE) :
    (iexp I).mem (Real.exp x) := by
  have hI : I.lo ≤ I.hi := lo_le_hi_of_mem hx
  rcases I with ⟨a, b⟩
  simp only [mem] at hx hI hhi
  have hcond : (fastBle a b && fastBle b POS64_SCALE) = true := by
    have hp : POS64_SCALE = 64 * SCALE := rfl
    simp [fastBle_eq, hp, hI, hhi]
  rw [iexp, if_pos hcond]
  by_cases hab : fastBeq a b = true
  · rw [if_pos hab]
    have heq : a = b := of_decide_eq_true (by simpa [fastBeq_eq] using hab)
    subst heq
    have hxa : x = toReal a := le_antisymm hx.2 hx.1
    rw [hxa]
    exact expPt_mem hhi
  · rw [if_neg hab]
    have ha := expPt_mem (a := a) (hI.trans hhi)
    have hb := expPt_mem (a := b) hhi
    exact ⟨ha.1.trans (Real.exp_le_exp.mpr hx.1),
           (Real.exp_le_exp.mpr hx.2).trans hb.2⟩

/-! ### Logarithm via Structural Witness + Verified `expPt` Check (Direct `Nat.*` + Point Shortcut) -/

def LN2_SCALE : Int := Int.ofNat 3121657384082680

def logShiftCoarse : Nat → Int → Nat → Int × Nat
  | 0, k, m => (k, m)
  | fuel + 1, k, m =>
    if Nat.ble 1152921504606846976 m then logShiftCoarse fuel (fastAdd k 8) (Nat.div m 256)
    else if Nat.ble m 35184372088831 then logShiftCoarse fuel (fastSub k 8) (Nat.mul m 256)
    else (k, m)

def logShiftFine : Nat → Int → Nat → Int × Nat
  | 0, k, m => (k, m)
  | fuel + 1, k, m =>
    if Nat.ble 9007199254740992 m then logShiftFine fuel (fastAdd k 1) (Nat.div m 2)
    else if Nat.ble m 4503599627370495 then logShiftFine fuel (fastSub k 1) (Nat.mul m 2)
    else (k, m)

def logBinTable (j : Nat) : Nat × Int :=
  if Nat.ble j 7 then
    if Nat.ble j 3 then
      if Nat.ble j 1 then
        if Nat.ble j 0 then (33, Int.ofNat 138583230505164) else (35, Int.ofNat 403577284482741)
      else
        if Nat.ble j 2 then (37, Int.ofNat 653841645436580) else (39, Int.ofNat 890927943944918)
    else
      if Nat.ble j 5 then
        if Nat.ble j 4 then (41, Int.ofNat 1116154855409605) else (43, Int.ofNat 1330652519089996)
      else
        if Nat.ble j 6 then (45, Int.ofNat 1535396850041458) else (47, Int.ofNat 1731236383969431)
  else
    if Nat.ble j 11 then
      if Nat.ble j 9 then
        if Nat.ble j 8 then (49, Int.ofNat 1918913523950553) else (51, Int.ofNat 2099081534009640)
      else
        if Nat.ble j 10 then (53, Int.ofNat 2272318262012032) else (55, Int.ofNat 2439137319348981)
    else
      if Nat.ble j 13 then
        if Nat.ble j 12 then (57, Int.ofNat 2599997262846094) else (59, Int.ofNat 2755309192549645)
      else
        if Nat.ble j 14 then (61, Int.ofNat 2905443082444638) else (63, Int.ofNat 3050733089509270)

def approxLogPt : Int → Int
  | .ofNat n =>
    match logShiftCoarse 16 0 n with
    | (k0, m0) =>
      match logShiftFine 8 k0 m0 with
      | (k, m) =>
        let j := Nat.div (Nat.sub m SCALE_NAT) 281474976710656
        match logBinTable j with
        | (num, lnc) =>
          let a := Nat.mul 32 m
          let b := Nat.mul num SCALE_NAT
          let den := Nat.add a b
          let diff := fastSub (.ofNat a) (.ofNat b)
          let t := fastFdivNat (fastMul diff SCALE) den
          let t2 := mulLo t t
          let t3 := mulLo t t2
          let t5 := mulLo t3 t2
          let s := fastMul 2 (fastAdd (fastAdd t (fastFdivNat t3 3)) (fastFdivNat t5 5))
          fastAdd (fastAdd (fastMul k LN2_SCALE) lnc) s
  | _ => 0

def ilog : Ival → Ival
  | ⟨lo, hi⟩ =>
    if fastBle 1 lo && fastBle lo hi then
      let lp := approxLogPt lo
      let hp := if fastBeq lo hi then lp else approxLogPt hi
      let a0 := fastSub lp 8192
      let b0 := fastAdd hp 8192
      let ea0 := expPt a0
      let eb0 := expPt b0
      if fastBle a0 POS64_SCALE && fastBle b0 POS64_SCALE && fastBle ea0.hi lo && fastBle hi eb0.lo then
        ⟨a0, b0⟩
      else
        let a1 := fastSub lp 65536
        let b1 := fastAdd hp 65536
        let ea1 := expPt a1
        let eb1 := expPt b1
        if fastBle a1 POS64_SCALE && fastBle b1 POS64_SCALE && fastBle ea1.hi lo && fastBle hi eb1.lo then
          ⟨a1, b1⟩
        else bad
    else bad

lemma ilog_mem {I : Ival} {x : ℝ} (hx : I.mem x) (hv : (ilog I).lo ≤ (ilog I).hi) :
    (ilog I).mem (Real.log x) := by
  have hp64 : POS64_SCALE = 64 * SCALE := rfl
  rcases I with ⟨lo, hi⟩
  dsimp only [ilog] at hv ⊢
  by_cases hdom : (fastBle 1 lo && fastBle lo hi) = true
  · rw [if_pos hdom] at hv ⊢
    have hdom' : 1 ≤ lo ∧ lo ≤ hi := by
      simpa [Bool.and_eq_true, fastBle_eq] using hdom
    have hlo_pos : 0 < lo := by omega
    have hx_pos : 0 < x := lt_of_lt_of_le (by rw [← toReal_zero]; exact toReal_lt hlo_pos) hx.1
    set lp := approxLogPt lo
    set hp := if fastBeq lo hi then lp else approxLogPt hi
    set a0 := fastSub lp 8192
    set b0 := fastAdd hp 8192
    set ea0 := expPt a0
    set eb0 := expPt b0
    by_cases h0 : (fastBle a0 POS64_SCALE && fastBle b0 POS64_SCALE && fastBle ea0.hi lo && fastBle hi eb0.lo) = true
    · rw [if_pos h0] at hv ⊢
      have h0' : ((a0 ≤ 64 * SCALE ∧ b0 ≤ 64 * SCALE) ∧ ea0.hi ≤ lo) ∧ hi ≤ eb0.lo := by
        simpa [Bool.and_eq_true, fastBle_eq, hp64] using h0
      have hEA := expPt_mem h0'.1.1.1
      have hEB := expPt_mem h0'.1.1.2
      refine ⟨(Real.le_log_iff_exp_le hx_pos).mpr ?_, (Real.log_le_iff_le_exp hx_pos).mpr ?_⟩
      · exact hEA.2.trans ((toReal_mono h0'.1.2).trans hx.1)
      · exact hx.2.trans ((toReal_mono h0'.2).trans hEB.1)
    · rw [if_neg h0] at hv ⊢
      set a1 := fastSub lp 65536
      set b1 := fastAdd hp 65536
      set ea1 := expPt a1
      set eb1 := expPt b1
      by_cases h1 : (fastBle a1 POS64_SCALE && fastBle b1 POS64_SCALE && fastBle ea1.hi lo && fastBle hi eb1.lo) = true
      · rw [if_pos h1] at hv ⊢
        have h1' : ((a1 ≤ 64 * SCALE ∧ b1 ≤ 64 * SCALE) ∧ ea1.hi ≤ lo) ∧ hi ≤ eb1.lo := by
          simpa [Bool.and_eq_true, fastBle_eq, hp64] using h1
        have hEA := expPt_mem h1'.1.1.1
        have hEB := expPt_mem h1'.1.1.2
        refine ⟨(Real.le_log_iff_exp_le hx_pos).mpr ?_, (Real.log_le_iff_le_exp hx_pos).mpr ?_⟩
        · exact hEA.2.trans ((toReal_mono h1'.1.2).trans hx.1)
        · exact hx.2.trans ((toReal_mono h1'.2).trans hEB.1)
      · rw [if_neg h1] at hv; simp [bad] at hv
  · rw [if_neg hdom] at hv; simp [bad] at hv

def ipi : Ival := ⟨14148475504056880, 14148475504056881⟩

lemma ipi_mem : ipi.mem Real.pi := by
  unfold ipi mem toReal SCALE_R SCALE
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor <;> linarith

def isqrt2pi : Ival := ⟨Int.ofNat 11288850163584522, Int.ofNat 11288850163584524⟩

lemma isqrt2pi_mem : isqrt2pi.mem (Real.sqrt (2 * Real.pi)) := by
  have h2pi : (Ival.mk (.ofNat 28296951008113760) (.ofNat 28296951008113762)).mem (2 * Real.pi) := by
    simpa [smulInt, ipi, fastBle, fastMul] using smulInt_mem 2 ipi_mem
  exact isqrt_core_mem h2pi (by decide) (by decide)

end Ival

/-! ### 1D Second-Order Jet Arithmetic (`Jet2`) -/

structure Jet2 where
  v  : Ival
  d1 : Ival
  d2 : Ival
  deriving DecidableEq, Repr

namespace Jet2

def Sound (J : Jet2) (f f' f'' : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S,
    J.v.mem (f x) ∧ J.d1.mem (f' x) ∧ J.d2.mem (f'' x) ∧
    HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x

def const (I : Ival) : Jet2 := ⟨I, Ival.zero, Ival.zero⟩

lemma const_sound {I : Ival} {c : ℝ} {S : Set ℝ} (hc : I.mem c) :
    (const I).Sound (fun _ => c) (fun _ => 0) (fun _ => 0) S := fun x _ =>
  ⟨hc, Ival.zero_mem, Ival.zero_mem, hasDerivAt_const x c, hasDerivAt_const x 0⟩

def var (X : Ival) : Jet2 := ⟨X, Ival.one, Ival.zero⟩

lemma var_sound {X : Ival} :
    (var X).Sound id (fun _ => 1) (fun _ => 0) {x | X.mem x} := fun x hx =>
  ⟨hx, Ival.one_mem, Ival.zero_mem, hasDerivAt_id x, hasDerivAt_const x 1⟩

def add (A B : Jet2) : Jet2 := ⟨A.v.add B.v, A.d1.add B.d1, A.d2.add B.d2⟩

lemma add_sound {A B : Jet2} {f f' f'' g g' g'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) (hB : B.Sound g g' g'' S) :
    (add A B).Sound (fun x => f x + g x) (fun x => f' x + g' x) (fun x => f'' x + g'' x) S := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA x hx
  obtain ⟨g1, g2, g3, g4, g5⟩ := hB x hx
  exact ⟨Ival.add_mem h1 g1, Ival.add_mem h2 g2, Ival.add_mem h3 g3, h4.add g4, h5.add g5⟩

def neg (A : Jet2) : Jet2 := ⟨A.v.neg, A.d1.neg, A.d2.neg⟩

lemma neg_sound {A : Jet2} {f f' f'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) :
    (neg A).Sound (fun x => -f x) (fun x => -f' x) (fun x => -f'' x) S := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA x hx
  exact ⟨Ival.neg_mem h1, Ival.neg_mem h2, Ival.neg_mem h3, h4.neg, h5.neg⟩

def sub (A B : Jet2) : Jet2 := add A (neg B)

lemma sub_sound {A B : Jet2} {f f' f'' g g' g'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) (hB : B.Sound g g' g'' S) :
    (sub A B).Sound (fun x => f x - g x) (fun x => f' x - g' x) (fun x => f'' x - g'' x) S := by
  unfold sub; have h := add_sound hA (neg_sound hB); simpa [sub_eq_add_neg] using h

def mul (A B : Jet2) : Jet2 :=
  ⟨A.v.mul B.v,
   (A.d1.mul B.v).add (A.v.mul B.d1),
   ((A.d2.mul B.v).add (Ival.smulInt 2 (A.d1.mul B.d1))).add (A.v.mul B.d2)⟩

lemma mul_sound {A B : Jet2} {f f' f'' g g' g'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) (hB : B.Sound g g' g'' S) :
    (mul A B).Sound
      (fun x => f x * g x)
      (fun x => f' x * g x + f x * g' x)
      (fun x => (f'' x * g x + 2 * (f' x * g' x)) + f x * g'' x) S := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA x hx
  obtain ⟨g1, g2, g3, g4, g5⟩ := hB x hx
  refine ⟨Ival.mul_mem h1 g1,
          Ival.add_mem (Ival.mul_mem h2 g1) (Ival.mul_mem h1 g2),
          Ival.add_mem (Ival.add_mem (Ival.mul_mem h3 g1)
            (by simpa using Ival.smulInt_mem 2 (Ival.mul_mem h2 g2)))
            (Ival.mul_mem h1 g3),
          h4.mul g4, ((h5.mul g4).add (h4.mul g5)).congr_deriv (by ring)⟩

def sq (A : Jet2) : Jet2 :=
  ⟨A.v.sq,
   Ival.smulInt 2 (A.v.mul A.d1),
   Ival.smulInt 2 (A.d1.sq.add (A.v.mul A.d2))⟩

lemma sq_sound {A : Jet2} {f f' f'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) :
    (sq A).Sound
      (fun x => (f x) ^ 2)
      (fun x => 2 * (f x * f' x))
      (fun x => 2 * ((f' x) ^ 2 + f x * f'' x)) S := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA x hx
  refine ⟨Ival.sq_mem h1, ?_, ?_,
          (h4.pow 2).congr_deriv (by ring),
          ((h4.mul h5).const_mul 2).congr_deriv (by ring)⟩
  · change (Ival.smulInt 2 (A.v.mul A.d1)).mem (2 * (f x * f' x))
    simpa using Ival.smulInt_mem 2 (Ival.mul_mem h1 h2)
  · change (Ival.smulInt 2 (A.d1.sq.add (A.v.mul A.d2))).mem (2 * (f' x ^ 2 + f x * f'' x))
    simpa using Ival.smulInt_mem 2 (Ival.add_mem (Ival.sq_mem h2) (Ival.mul_mem h1 h3))

def inv (A : Jet2) : Jet2 :=
  let iv := A.v.inv
  let iv2 := iv.sq
  let iv3 := iv2.mul iv
  ⟨iv,
   (A.d1.mul iv2).neg,
   (Ival.smulInt 2 (A.d1.sq.mul iv3)).sub (A.d2.mul iv2)⟩

lemma inv_sound {A : Jet2} {f f' f'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) (hpos : 0 < A.v.lo ∨ A.v.hi < 0) :
    (inv A).Sound
      (fun x => (f x)⁻¹)
      (fun x => -(f' x * (f x)⁻¹ ^ 2))
      (fun x => 2 * ((f' x) ^ 2 * ((f x)⁻¹ ^ 2 * (f x)⁻¹)) - f'' x * (f x)⁻¹ ^ 2) S := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA x hx
  have hne : f x ≠ 0 := by
    rcases hpos with hp | hn
    · exact (lt_of_lt_of_le (by rw [← toReal_zero]; exact toReal_lt hp) h1.1).ne'
    · exact (lt_of_le_of_lt h1.2 (by rw [← toReal_zero]; exact toReal_lt hn)).ne
  have hiv := Ival.inv_mem h1 hpos
  have hiv2 := Ival.sq_mem hiv
  have hiv3 := Ival.mul_mem hiv2 hiv
  have h2m : (Ival.smulInt 2 (A.d1.sq.mul (A.v.inv.sq.mul A.v.inv))).mem
      (2 * ((f' x) ^ 2 * ((f x)⁻¹ ^ 2 * (f x)⁻¹))) := by
    have hsm := Ival.smulInt_mem 2 (Ival.mul_mem (Ival.sq_mem h2) hiv3)
    rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at hsm
    exact hsm
  refine ⟨hiv,
          Ival.neg_mem (Ival.mul_mem h2 hiv2),
          Ival.sub_mem h2m (Ival.mul_mem h3 hiv2),
          (h4.inv hne).congr_deriv (by field_simp [hne]), ?_⟩
  have hinv : HasDerivAt (fun y => (f y)⁻¹) (-f' x / (f x) ^ 2) x := h4.inv hne
  have hinv2 : HasDerivAt (fun y => (f y)⁻¹ ^ 2) (2 * (f x)⁻¹ ^ (2 - 1) * (-f' x / (f x) ^ 2)) x :=
    hinv.pow 2
  refine (h5.mul hinv2).neg.congr_deriv ?_
  simp only [Nat.reduceSub, pow_one]
  field_simp [hne]; ring

def div (A B : Jet2) : Jet2 := mul A (inv B)

lemma div_sound {A B : Jet2} {f f' f'' g g' g'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) (hB : B.Sound g g' g'' S) (hpos : 0 < B.v.lo ∨ B.v.hi < 0) :
    ∃ d1 d2 : ℝ → ℝ, (div A B).Sound (fun x => f x / g x) d1 d2 S := by
  unfold div; have h := mul_sound hA (inv_sound hB hpos)
  exact ⟨_, _, by simpa [div_eq_mul_inv] using h⟩

def sqrtWith (A : Jet2) (s : Ival) : Jet2 :=
  let is := s.inv
  let iv := A.v.inv
  let d1 := (A.d1.mul is).divInt 2
  let d2 := ((A.d2.mul is).divInt 2).sub ((A.d1.sq.mul (iv.mul is)).divInt 4)
  ⟨s, d1, d2⟩

def sqrt (A : Jet2) : Jet2 := sqrtWith A A.v.isqrt

lemma sqrt_sound {A : Jet2} {f f' f'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) (hpos : 0 < A.v.lo)
    (hsv : A.v.isqrt.lo ≤ A.v.isqrt.hi) (hs_pos : 0 < A.v.isqrt.lo) :
    ∃ d1 d2 : ℝ → ℝ, (sqrt A).Sound (fun x => Real.sqrt (f x)) d1 d2 S := by
  refine ⟨fun x => f' x * (Real.sqrt (f x))⁻¹ / 2,
          fun x => f'' x * (Real.sqrt (f x))⁻¹ / 2 - (f' x) ^ 2 * ((f x)⁻¹ * (Real.sqrt (f x))⁻¹) / 4, ?_⟩
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA x hx
  have hfx_pos : 0 < f x := lt_of_lt_of_le (by rw [← toReal_zero]; exact toReal_lt hpos) h1.1
  have hfx_ne : f x ≠ 0 := hfx_pos.ne'
  have hsx_pos : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hfx_pos
  have hsx_ne : Real.sqrt (f x) ≠ 0 := hsx_pos.ne'
  have hs := Ival.isqrt_mem h1 hsv
  have his := Ival.inv_mem hs (Or.inl hs_pos)
  have hiv := Ival.inv_mem h1 (Or.inl hpos)
  have hd1m : ((A.d1.mul A.v.isqrt.inv).divInt 2).mem (f' x * (Real.sqrt (f x))⁻¹ / 2) := by
    simpa using Ival.divInt_mem (d := 2) (by norm_num) (Ival.mul_mem h2 his)
  have hd2a : ((A.d2.mul A.v.isqrt.inv).divInt 2).mem (f'' x * (Real.sqrt (f x))⁻¹ / 2) := by
    simpa using Ival.divInt_mem (d := 2) (by norm_num) (Ival.mul_mem h3 his)
  have hd2b : ((A.d1.sq.mul (A.v.inv.mul A.v.isqrt.inv)).divInt 4).mem
      ((f' x) ^ 2 * ((f x)⁻¹ * (Real.sqrt (f x))⁻¹) / 4) := by
    simpa using Ival.divInt_mem (d := 4) (by norm_num)
      (Ival.mul_mem (Ival.sq_mem h2) (Ival.mul_mem hiv his))
  have hsqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (f x))) (f x) := by
    have h1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hfx_ne)
    have hfun : Real.sqrt = fun y : ℝ => y ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
    have hderiv : (1 : ℝ) / (2 * Real.sqrt (f x)) = (1 / 2 : ℝ) * (f x) ^ ((1 / 2 : ℝ) - 1) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hfx_pos.le,
          ← Real.sqrt_eq_rpow]; ring
    rw [hderiv, hfun]; exact h1
  have hsr : HasDerivAt (fun y => Real.sqrt (f y)) (f' x / (2 * Real.sqrt (f x))) x :=
    (hsqrt_deriv.comp x h4).congr_deriv (by ring)
  refine ⟨hs, hd1m, Ival.sub_mem hd2a hd2b,
          hsr.congr_deriv (by field_simp [hsx_ne]), ?_⟩
  have hisr : HasDerivAt (fun y => (Real.sqrt (f y))⁻¹)
      (-(f' x / (2 * Real.sqrt (f x))) / (Real.sqrt (f x)) ^ 2) x := hsr.inv hsx_ne
  refine ((h5.mul hisr).div_const 2).congr_deriv ?_
  rw [Real.sq_sqrt hfx_pos.le]; field_simp [hfx_ne, hsx_ne]; ring

def exp (A : Jet2) : Jet2 :=
  let e := A.v.iexp
  ⟨e, e.mul A.d1, e.mul (A.d2.add A.d1.sq)⟩

lemma exp_sound {A : Jet2} {f f' f'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) (hhi : A.v.hi ≤ 64 * SCALE) :
    ∃ d1 d2 : ℝ → ℝ, (exp A).Sound (fun x => Real.exp (f x)) d1 d2 S := by
  refine ⟨fun x => Real.exp (f x) * f' x,
          fun x => Real.exp (f x) * (f'' x + (f' x) ^ 2), ?_⟩
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA x hx
  have he := Ival.iexp_mem h1 hhi
  refine ⟨he, Ival.mul_mem he h2, Ival.mul_mem he (Ival.add_mem h3 (Ival.sq_mem h2)),
          h4.exp, (h4.exp.mul h5).congr_deriv (by ring)⟩

def logWith (A : Jet2) (l : Ival) : Jet2 :=
  let iv := A.v.inv
  let d1 := A.d1.mul iv
  ⟨l, d1, (A.d2.mul iv).sub d1.sq⟩

def log (A : Jet2) : Jet2 := logWith A A.v.ilog

lemma log_sound {A : Jet2} {f f' f'' : ℝ → ℝ} {S : Set ℝ}
    (hA : A.Sound f f' f'' S) (hpos : 0 < A.v.lo) (hlv : A.v.ilog.lo ≤ A.v.ilog.hi) :
    ∃ d1 d2 : ℝ → ℝ, (log A).Sound (fun x => Real.log (f x)) d1 d2 S := by
  refine ⟨fun x => f' x * (f x)⁻¹,
          fun x => f'' x * (f x)⁻¹ - (f' x * (f x)⁻¹) ^ 2, ?_⟩
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA x hx
  have hfx_pos : 0 < f x := lt_of_lt_of_le (by rw [← toReal_zero]; exact toReal_lt hpos) h1.1
  have hfx_ne : f x ≠ 0 := hfx_pos.ne'
  have hl := Ival.ilog_mem h1 hlv
  have hiv := Ival.inv_mem h1 (Or.inl hpos)
  refine ⟨hl, Ival.mul_mem h2 hiv,
          Ival.sub_mem (Ival.mul_mem h3 hiv) (Ival.sq_mem (Ival.mul_mem h2 hiv)),
          (h4.log hfx_ne).congr_deriv (by field_simp [hfx_ne]), ?_⟩
  have hinv : HasDerivAt (fun y => (f y)⁻¹) (-f' x / (f x) ^ 2) x := h4.inv hfx_ne
  exact (h5.mul hinv).congr_deriv (by field_simp [hfx_ne]; ring)

end Jet2

/-! ### Pure-Kernel Speed Test (`by decide +kernel`, ZERO `native_decide`!) -/

def kernelSmokeLoop : Nat → Ival → Bool
  | 0, acc => decide (acc.lo ≤ acc.hi ∧ acc.lo > 0)
  | k + 1, x =>
    let e := x.iexp
    let s := e.isqrt
    let l := s.ilog
    if l.lo ≤ l.hi then kernelSmokeLoop k (Ival.ofRat (Int.ofNat k + 1) 100) else false

theorem kernel_smoke_ok : kernelSmokeLoop 50 (Ival.ofRat 3 10) = true := by decide +kernel

end FourMomentOptionPricing.IntervalJet
