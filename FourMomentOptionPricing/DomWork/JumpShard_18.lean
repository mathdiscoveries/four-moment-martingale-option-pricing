/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_18_00
public import FourMomentOptionPricing.DomWork.JumpSub_18_01
public import FourMomentOptionPricing.DomWork.JumpSub_18_02
public import FourMomentOptionPricing.DomWork.JumpSub_18_03
public import FourMomentOptionPricing.DomWork.JumpSub_18_04
public import FourMomentOptionPricing.DomWork.JumpSub_18_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_18`)

Covers `t ∈ [0.608125, 0.614688]` (`202` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_18

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2738751523394683
def tHi : Int := 2768306395949302

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3589218269921280
      (.splitX 900719925474098
        (.splitV 1595253932949504
          (.splitV 536074062718675
            (.splitV 310757973291293
              (.splitV 236603422859186
                (.splitV 206452618004539
                  FourMomentOptionPricing.JumpSub_18_00.subTree
                  (.splitV 221528020431862
                    FourMomentOptionPricing.JumpSub_18_01.subTree
                    FourMomentOptionPricing.JumpSub_18_02.subTree))
                FourMomentOptionPricing.JumpSub_18_03.subTree)
              FourMomentOptionPricing.JumpSub_18_04.subTree)
            FourMomentOptionPricing.JumpSub_18_05.subTree)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitV (by decide)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_18_00.subOk
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_18_01.subOk
                    FourMomentOptionPricing.JumpSub_18_02.subOk))
                FourMomentOptionPricing.JumpSub_18_03.subOk)
              FourMomentOptionPricing.JumpSub_18_04.subOk)
            FourMomentOptionPricing.JumpSub_18_05.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_18
