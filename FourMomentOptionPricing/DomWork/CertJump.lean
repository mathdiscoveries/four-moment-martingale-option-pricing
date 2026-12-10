/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpCore
public import FourMomentOptionPricing.DomWork.JumpShard_00
public import FourMomentOptionPricing.DomWork.JumpShard_01
public import FourMomentOptionPricing.DomWork.JumpShard_02
public import FourMomentOptionPricing.DomWork.JumpShard_03
public import FourMomentOptionPricing.DomWork.JumpShard_04
public import FourMomentOptionPricing.DomWork.JumpShard_05
public import FourMomentOptionPricing.DomWork.JumpShard_06
public import FourMomentOptionPricing.DomWork.JumpShard_07
public import FourMomentOptionPricing.DomWork.JumpShard_08
public import FourMomentOptionPricing.DomWork.JumpShard_09
public import FourMomentOptionPricing.DomWork.JumpShard_10
public import FourMomentOptionPricing.DomWork.JumpShard_11
public import FourMomentOptionPricing.DomWork.JumpShard_12
public import FourMomentOptionPricing.DomWork.JumpShard_13
public import FourMomentOptionPricing.DomWork.JumpShard_14
public import FourMomentOptionPricing.DomWork.JumpShard_15

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Certificate (`CertJump`)

Combines `16` separately kernel-checked shards (`1,112` Accept leaves, `862` Exclude leaves),
verified directly in the Lean 4 kernel via `by decide +kernel` to certify the `≤ 3/4`
compatibility bound (`jump_ms_compatible`); offline generator diagnostics (not separately
certified in Lean) observed a max corner ratio near `0.725559` and min net margin near `6.869e-08`.
-/

namespace FourMomentOptionPricing.CertJump

open FourMomentOptionPricing.IntervalJet
open FourMomentOptionPricing.JumpCore

def jumpShards : List (Int × Int × JumpTree) :=
  [
    (JumpShard_00.tLo, JumpShard_00.tHi, JumpShard_00.tree),
    (JumpShard_01.tLo, JumpShard_01.tHi, JumpShard_01.tree),
    (JumpShard_02.tLo, JumpShard_02.tHi, JumpShard_02.tree),
    (JumpShard_03.tLo, JumpShard_03.tHi, JumpShard_03.tree),
    (JumpShard_04.tLo, JumpShard_04.tHi, JumpShard_04.tree),
    (JumpShard_05.tLo, JumpShard_05.tHi, JumpShard_05.tree),
    (JumpShard_06.tLo, JumpShard_06.tHi, JumpShard_06.tree),
    (JumpShard_07.tLo, JumpShard_07.tHi, JumpShard_07.tree),
    (JumpShard_08.tLo, JumpShard_08.tHi, JumpShard_08.tree),
    (JumpShard_09.tLo, JumpShard_09.tHi, JumpShard_09.tree),
    (JumpShard_10.tLo, JumpShard_10.tHi, JumpShard_10.tree),
    (JumpShard_11.tLo, JumpShard_11.tHi, JumpShard_11.tree),
    (JumpShard_12.tLo, JumpShard_12.tHi, JumpShard_12.tree),
    (JumpShard_13.tLo, JumpShard_13.tHi, JumpShard_13.tree),
    (JumpShard_14.tLo, JumpShard_14.tHi, JumpShard_14.tree),
    (JumpShard_15.tLo, JumpShard_15.tHi, JumpShard_15.tree)
  ]

theorem jump_ms_compatible :
    ∀ (a : JumpParams) (b : MultiParams),
      signature a.law = signature b.law → compatible a.law b.law := by
  refine jump_ms_compatible_of_shards jumpShards ?_ ?_
  · intro a b _ t ht
    have ht0 : toReal JumpShard_00.tLo ≤ t := by rw [show JumpShard_00.tLo = T0_J by decide]; exact ht.1
    have ht1 : t ≤ toReal JumpShard_15.tHi := by rw [show JumpShard_15.tHi = T1_J by decide]; exact ht.2
    rcases le_total t (toReal JumpShard_00.tHi) with h0 | h0
    · exact ⟨(JumpShard_00.tLo, JumpShard_00.tHi, JumpShard_00.tree), List.mem_cons_self, ⟨ht0, h0⟩⟩
    rcases le_total t (toReal JumpShard_01.tHi) with h1 | h1
    · exact ⟨(JumpShard_01.tLo, JumpShard_01.tHi, JumpShard_01.tree), List.mem_cons_of_mem _ (List.mem_cons_self), ⟨h0, h1⟩⟩
    rcases le_total t (toReal JumpShard_02.tHi) with h2 | h2
    · exact ⟨(JumpShard_02.tLo, JumpShard_02.tHi, JumpShard_02.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)), ⟨h1, h2⟩⟩
    rcases le_total t (toReal JumpShard_03.tHi) with h3 | h3
    · exact ⟨(JumpShard_03.tLo, JumpShard_03.tHi, JumpShard_03.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), ⟨h2, h3⟩⟩
    rcases le_total t (toReal JumpShard_04.tHi) with h4 | h4
    · exact ⟨(JumpShard_04.tLo, JumpShard_04.tHi, JumpShard_04.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), ⟨h3, h4⟩⟩
    rcases le_total t (toReal JumpShard_05.tHi) with h5 | h5
    · exact ⟨(JumpShard_05.tLo, JumpShard_05.tHi, JumpShard_05.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), ⟨h4, h5⟩⟩
    rcases le_total t (toReal JumpShard_06.tHi) with h6 | h6
    · exact ⟨(JumpShard_06.tLo, JumpShard_06.tHi, JumpShard_06.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), ⟨h5, h6⟩⟩
    rcases le_total t (toReal JumpShard_07.tHi) with h7 | h7
    · exact ⟨(JumpShard_07.tLo, JumpShard_07.tHi, JumpShard_07.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), ⟨h6, h7⟩⟩
    rcases le_total t (toReal JumpShard_08.tHi) with h8 | h8
    · exact ⟨(JumpShard_08.tLo, JumpShard_08.tHi, JumpShard_08.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), ⟨h7, h8⟩⟩
    rcases le_total t (toReal JumpShard_09.tHi) with h9 | h9
    · exact ⟨(JumpShard_09.tLo, JumpShard_09.tHi, JumpShard_09.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), ⟨h8, h9⟩⟩
    rcases le_total t (toReal JumpShard_10.tHi) with h10 | h10
    · exact ⟨(JumpShard_10.tLo, JumpShard_10.tHi, JumpShard_10.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), ⟨h9, h10⟩⟩
    rcases le_total t (toReal JumpShard_11.tHi) with h11 | h11
    · exact ⟨(JumpShard_11.tLo, JumpShard_11.tHi, JumpShard_11.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), ⟨h10, h11⟩⟩
    rcases le_total t (toReal JumpShard_12.tHi) with h12 | h12
    · exact ⟨(JumpShard_12.tLo, JumpShard_12.tHi, JumpShard_12.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))), ⟨h11, h12⟩⟩
    rcases le_total t (toReal JumpShard_13.tHi) with h13 | h13
    · exact ⟨(JumpShard_13.tLo, JumpShard_13.tHi, JumpShard_13.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))), ⟨h12, h13⟩⟩
    rcases le_total t (toReal JumpShard_14.tHi) with h14 | h14
    · exact ⟨(JumpShard_14.tLo, JumpShard_14.tHi, JumpShard_14.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))), ⟨h13, h14⟩⟩
    exact ⟨(JumpShard_15.tLo, JumpShard_15.tHi, JumpShard_15.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))), ⟨h14, ht1⟩⟩
  · intro s hs
    unfold jumpShards at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_00.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_01.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_02.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_03.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_04.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_05.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_06.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_07.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_08.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_09.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_10.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_11.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_12.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_13.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_14.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_15.ok
    · cases hs

end FourMomentOptionPricing.CertJump
