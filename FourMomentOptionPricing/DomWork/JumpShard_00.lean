/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_00_00
public import FourMomentOptionPricing.DomWork.JumpSub_00_01
public import FourMomentOptionPricing.DomWork.JumpSub_00_02
public import FourMomentOptionPricing.DomWork.JumpSub_00_03
public import FourMomentOptionPricing.DomWork.JumpSub_00_04
public import FourMomentOptionPricing.DomWork.JumpSub_00_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_00`)

Covers `t ∈ [0.280000, 0.358750]` (`292` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_00

open FourMomentOptionPricing.JumpCore

def tLo : Int := 1261007895663738
def tHi : Int := 1615666366319164

def tree : JumpTree :=
  (.splitT 1438337130991451
    (.splitT 1349672513327594
      FourMomentOptionPricing.JumpSub_00_00.subTree
      FourMomentOptionPricing.JumpSub_00_01.subTree)
    (.splitT 1527001748655308
      FourMomentOptionPricing.JumpSub_00_02.subTree
      (.splitT 1556556621209927
        FourMomentOptionPricing.JumpSub_00_03.subTree
        (.splitT 1586111493764545
          FourMomentOptionPricing.JumpSub_00_04.subTree
          FourMomentOptionPricing.JumpSub_00_05.subTree))))

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitT (by decide)
    (chk_splitT (by decide)
      FourMomentOptionPricing.JumpSub_00_00.subOk
      FourMomentOptionPricing.JumpSub_00_01.subOk)
    (chk_splitT (by decide)
      FourMomentOptionPricing.JumpSub_00_02.subOk
      (chk_splitT (by decide)
        FourMomentOptionPricing.JumpSub_00_03.subOk
        (chk_splitT (by decide)
          FourMomentOptionPricing.JumpSub_00_04.subOk
          FourMomentOptionPricing.JumpSub_00_05.subOk))))

end FourMomentOptionPricing.JumpShard_00
