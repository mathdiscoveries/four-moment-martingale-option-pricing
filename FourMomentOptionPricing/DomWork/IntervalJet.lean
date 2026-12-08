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

def fastSqrtNat (n : Nat) : Nat :=
  if Nat.beq n 0 then 0
  else
    let g := sqrtGuessGo 24 n 1
    newtonGo n 24 g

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
          let s2 := if Nat.beq (Nat.mul s1 s1) n1 then s1 else Nat.add s1 1
          if Nat.ble (Nat.mul s1 s1) n1 && Nat.ble n1 (Nat.mul s2 s2) then
            ⟨.ofNat s1, .ofNat s2⟩
          else bad
        else
          let n1 := Nat.mul a SCALE_NAT
          let n2 := Nat.mul b SCALE_NAT
          let s1 := fastSqrtNat n1
          let r2 := fastSqrtNat n2
          let s2 := if Nat.beq (Nat.mul r2 r2) n2 then r2 else Nat.add r2 1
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

/-- Fast single-pass point exponential: 9-term Taylor on `[⌊a/1024⌋, ⌈a/1024⌉]` + 10 plain-`Int` squarings. -/
def expPt (a : Int) : Ival :=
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

lemma expPt_mem {a : Int} (ha : a ≤ 64 * SCALE) :
    (expPt a).mem (Real.exp (toReal a)) := by
  have hpos64 : POS64_SCALE = 64 * SCALE := rfl
  have hneg64 : NEG64_SCALE = -64 * SCALE := rfl
  unfold expPt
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

def logShiftGo : Nat → Int → Int → Int × Int
  | 0, k, m => (k, m)
  | fuel + 1, k, m =>
    if fastBle (Int.ofNat 6755399441055745) m then logShiftGo fuel (fastAdd k 1) (fastFdivNat m 2)
    else if fastBle m (Int.ofNat 3377699720527871) then logShiftGo fuel (fastSub k 1) (fastMul m 2)
    else (k, m)

def approxLogPt (n : Int) : Int :=
  match logShiftGo 64 0 n with
  | (k, m) =>
    let den := fastAdd m SCALE
    let t := match den with
      | .ofNat d => fastFdivNat (fastMul (fastSub m SCALE) SCALE) d
      | _ => fdiv (fastMul (fastSub m SCALE) SCALE) den
    let t2 := mulLo t t
    let t3 := mulLo t t2
    let t5 := mulLo t3 t2
    let t7 := mulLo t5 t2
    let t9 := mulLo t7 t2
    let t11 := mulLo t9 t2
    let t13 := mulLo t11 t2
    let s := fastMul 2 (fastAdd (fastAdd (fastAdd (fastAdd (fastAdd (fastAdd t
      (fastFdivNat t3 3)) (fastFdivNat t5 5)) (fastFdivNat t7 7))
      (fastFdivNat t9 9)) (fastFdivNat t11 11)) (fastFdivNat t13 13))
    fastAdd (fastMul k LN2_SCALE) s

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

def isqrt2pi : Ival := isqrt (smulInt 2 ipi)

lemma isqrt2pi_mem : isqrt2pi.mem (Real.sqrt (2 * Real.pi)) := by
  unfold isqrt2pi
  have h2pi : (smulInt 2 ipi).mem (2 * Real.pi) := by simpa using smulInt_mem 2 ipi_mem
  have hv : (isqrt (smulInt 2 ipi)).lo ≤ (isqrt (smulInt 2 ipi)).hi := by decide +kernel
  exact isqrt_mem h2pi hv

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

def sqrt (A : Jet2) : Jet2 :=
  let s := A.v.isqrt
  let is := s.inv
  let iv := A.v.inv
  let d1 := (A.d1.mul is).divInt 2
  let d2 := ((A.d2.mul is).divInt 2).sub ((A.d1.sq.mul (iv.mul is)).divInt 4)
  ⟨s, d1, d2⟩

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

def log (A : Jet2) : Jet2 :=
  let l := A.v.ilog
  let iv := A.v.inv
  let d1 := A.d1.mul iv
  ⟨l, d1, (A.d2.mul iv).sub d1.sq⟩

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
