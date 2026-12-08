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
public import FourMomentOptionPricing.DomWork.JumpShard_16
public import FourMomentOptionPricing.DomWork.JumpShard_17
public import FourMomentOptionPricing.DomWork.JumpShard_18
public import FourMomentOptionPricing.DomWork.JumpShard_19
public import FourMomentOptionPricing.DomWork.JumpShard_20
public import FourMomentOptionPricing.DomWork.JumpShard_21
public import FourMomentOptionPricing.DomWork.JumpShard_22
public import FourMomentOptionPricing.DomWork.JumpShard_23
public import FourMomentOptionPricing.DomWork.JumpShard_24
public import FourMomentOptionPricing.DomWork.JumpShard_25
public import FourMomentOptionPricing.DomWork.JumpShard_26
public import FourMomentOptionPricing.DomWork.JumpShard_27
public import FourMomentOptionPricing.DomWork.JumpShard_28
public import FourMomentOptionPricing.DomWork.JumpShard_29
public import FourMomentOptionPricing.DomWork.JumpShard_30
public import FourMomentOptionPricing.DomWork.JumpShard_31

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Certificate (`CertJump`)

Combines `32` independently kernel-verified shards (`8189` Accept leaves, `4444` Exclude leaves;
worst-case certified corner ratio `0.736065 < 0.75`, min net margin `7.561e-07`).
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
    (JumpShard_15.tLo, JumpShard_15.tHi, JumpShard_15.tree),
    (JumpShard_16.tLo, JumpShard_16.tHi, JumpShard_16.tree),
    (JumpShard_17.tLo, JumpShard_17.tHi, JumpShard_17.tree),
    (JumpShard_18.tLo, JumpShard_18.tHi, JumpShard_18.tree),
    (JumpShard_19.tLo, JumpShard_19.tHi, JumpShard_19.tree),
    (JumpShard_20.tLo, JumpShard_20.tHi, JumpShard_20.tree),
    (JumpShard_21.tLo, JumpShard_21.tHi, JumpShard_21.tree),
    (JumpShard_22.tLo, JumpShard_22.tHi, JumpShard_22.tree),
    (JumpShard_23.tLo, JumpShard_23.tHi, JumpShard_23.tree),
    (JumpShard_24.tLo, JumpShard_24.tHi, JumpShard_24.tree),
    (JumpShard_25.tLo, JumpShard_25.tHi, JumpShard_25.tree),
    (JumpShard_26.tLo, JumpShard_26.tHi, JumpShard_26.tree),
    (JumpShard_27.tLo, JumpShard_27.tHi, JumpShard_27.tree),
    (JumpShard_28.tLo, JumpShard_28.tHi, JumpShard_28.tree),
    (JumpShard_29.tLo, JumpShard_29.tHi, JumpShard_29.tree),
    (JumpShard_30.tLo, JumpShard_30.tHi, JumpShard_30.tree),
    (JumpShard_31.tLo, JumpShard_31.tHi, JumpShard_31.tree)
  ]

theorem jump_ms_compatible :
    ∀ (a : JumpParams) (b : MultiParams),
      signature a.law = signature b.law → compatible a.law b.law := by
  refine jump_ms_compatible_of_shards jumpShards ?_ ?_
  · intro a b _ t ht
    have ht0 : toReal JumpShard_00.tLo ≤ t := by rw [show JumpShard_00.tLo = T0_J by decide]; exact ht.1
    have ht1 : t ≤ toReal JumpShard_31.tHi := by rw [show JumpShard_31.tHi = T1_J by decide]; exact ht.2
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
    rcases le_total t (toReal JumpShard_15.tHi) with h15 | h15
    · exact ⟨(JumpShard_15.tLo, JumpShard_15.tHi, JumpShard_15.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))), ⟨h14, h15⟩⟩
    rcases le_total t (toReal JumpShard_16.tHi) with h16 | h16
    · exact ⟨(JumpShard_16.tLo, JumpShard_16.tHi, JumpShard_16.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))), ⟨h15, h16⟩⟩
    rcases le_total t (toReal JumpShard_17.tHi) with h17 | h17
    · exact ⟨(JumpShard_17.tLo, JumpShard_17.tHi, JumpShard_17.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))), ⟨h16, h17⟩⟩
    rcases le_total t (toReal JumpShard_18.tHi) with h18 | h18
    · exact ⟨(JumpShard_18.tLo, JumpShard_18.tHi, JumpShard_18.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))), ⟨h17, h18⟩⟩
    rcases le_total t (toReal JumpShard_19.tHi) with h19 | h19
    · exact ⟨(JumpShard_19.tLo, JumpShard_19.tHi, JumpShard_19.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))), ⟨h18, h19⟩⟩
    rcases le_total t (toReal JumpShard_20.tHi) with h20 | h20
    · exact ⟨(JumpShard_20.tLo, JumpShard_20.tHi, JumpShard_20.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))), ⟨h19, h20⟩⟩
    rcases le_total t (toReal JumpShard_21.tHi) with h21 | h21
    · exact ⟨(JumpShard_21.tLo, JumpShard_21.tHi, JumpShard_21.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))), ⟨h20, h21⟩⟩
    rcases le_total t (toReal JumpShard_22.tHi) with h22 | h22
    · exact ⟨(JumpShard_22.tLo, JumpShard_22.tHi, JumpShard_22.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))), ⟨h21, h22⟩⟩
    rcases le_total t (toReal JumpShard_23.tHi) with h23 | h23
    · exact ⟨(JumpShard_23.tLo, JumpShard_23.tHi, JumpShard_23.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))), ⟨h22, h23⟩⟩
    rcases le_total t (toReal JumpShard_24.tHi) with h24 | h24
    · exact ⟨(JumpShard_24.tLo, JumpShard_24.tHi, JumpShard_24.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))), ⟨h23, h24⟩⟩
    rcases le_total t (toReal JumpShard_25.tHi) with h25 | h25
    · exact ⟨(JumpShard_25.tLo, JumpShard_25.tHi, JumpShard_25.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))))), ⟨h24, h25⟩⟩
    rcases le_total t (toReal JumpShard_26.tHi) with h26 | h26
    · exact ⟨(JumpShard_26.tLo, JumpShard_26.tHi, JumpShard_26.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))))), ⟨h25, h26⟩⟩
    rcases le_total t (toReal JumpShard_27.tHi) with h27 | h27
    · exact ⟨(JumpShard_27.tLo, JumpShard_27.tHi, JumpShard_27.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))))))), ⟨h26, h27⟩⟩
    rcases le_total t (toReal JumpShard_28.tHi) with h28 | h28
    · exact ⟨(JumpShard_28.tLo, JumpShard_28.tHi, JumpShard_28.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))))))), ⟨h27, h28⟩⟩
    rcases le_total t (toReal JumpShard_29.tHi) with h29 | h29
    · exact ⟨(JumpShard_29.tLo, JumpShard_29.tHi, JumpShard_29.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))))))))), ⟨h28, h29⟩⟩
    rcases le_total t (toReal JumpShard_30.tHi) with h30 | h30
    · exact ⟨(JumpShard_30.tLo, JumpShard_30.tHi, JumpShard_30.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))))))))), ⟨h29, h30⟩⟩
    exact ⟨(JumpShard_31.tLo, JumpShard_31.tHi, JumpShard_31.tree), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))))))))))), ⟨h30, ht1⟩⟩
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
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_16.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_17.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_18.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_19.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_20.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_21.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_22.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_23.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_24.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_25.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_26.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_27.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_28.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_29.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_30.ok
    rcases List.mem_cons.mp hs with rfl | hs
    · exact JumpShard_31.ok
    · cases hs

end FourMomentOptionPricing.CertJump
