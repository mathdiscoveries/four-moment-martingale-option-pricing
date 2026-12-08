/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_01_00
public import FourMomentOptionPricing.DomWork.JumpSub_01_01
public import FourMomentOptionPricing.DomWork.JumpSub_01_02
public import FourMomentOptionPricing.DomWork.JumpSub_01_03
public import FourMomentOptionPricing.DomWork.JumpSub_01_04
public import FourMomentOptionPricing.DomWork.JumpSub_01_05
public import FourMomentOptionPricing.DomWork.JumpSub_01_06

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_01`)

Covers `t ∈ [0.358750, 0.417812]` (`257` Accept leaves across `7` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_01

open FourMomentOptionPricing.JumpCore

def tLo : Int := 1615666366319164
def tHi : Int := 1881660219310735

def tree : JumpTree :=
  (.splitT 1733885856537640
    (.splitT 1674776111428402
      FourMomentOptionPricing.JumpSub_01_00.subTree
      FourMomentOptionPricing.JumpSub_01_01.subTree)
    (.splitT 1792995601646878
      FourMomentOptionPricing.JumpSub_01_02.subTree
      (.splitT 1822550474201497
        FourMomentOptionPricing.JumpSub_01_03.subTree
        (.splitT 1852105346756116
          FourMomentOptionPricing.JumpSub_01_04.subTree
          (.splitV 3348219065008128
            (.splitX 1351079888211148
              (.splitV 1205408341426176
                (.splitV 465990410084850
                  FourMomentOptionPricing.JumpSub_01_05.subTree
                  FourMomentOptionPricing.JumpSub_01_06.subTree)
                .exclude)
              .exclude)
            .exclude)))))

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitT (by decide)
    (chk_splitT (by decide)
      FourMomentOptionPricing.JumpSub_01_00.subOk
      FourMomentOptionPricing.JumpSub_01_01.subOk)
    (chk_splitT (by decide)
      FourMomentOptionPricing.JumpSub_01_02.subOk
      (chk_splitT (by decide)
        FourMomentOptionPricing.JumpSub_01_03.subOk
        (chk_splitT (by decide)
          FourMomentOptionPricing.JumpSub_01_04.subOk
          (chk_splitV (by decide)
            (chk_splitX (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_01_05.subOk
                  FourMomentOptionPricing.JumpSub_01_06.subOk)
                (by decide +kernel))
              (by decide +kernel))
            (by decide +kernel))))))

end FourMomentOptionPricing.JumpShard_01
