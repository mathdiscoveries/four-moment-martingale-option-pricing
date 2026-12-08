/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_23_00
public import FourMomentOptionPricing.DomWork.JumpSub_23_01
public import FourMomentOptionPricing.DomWork.JumpSub_23_02
public import FourMomentOptionPricing.DomWork.JumpSub_23_03
public import FourMomentOptionPricing.DomWork.JumpSub_23_04
public import FourMomentOptionPricing.DomWork.JumpSub_23_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_23`)

Covers `t ∈ [0.640937, 0.647500]` (`139` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_23

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2886525886167777
def tHi : Int := 2916080758722396

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 4270159564898304
      (.splitX 900719925474098
        (.splitV 1897894508494848
          (.splitX 675539944105573
            FourMomentOptionPricing.JumpSub_23_00.subTree
            (.splitV 252818954911744
              .exclude
              (.splitV 692693082230799
                (.splitV 418480514629039
                  (.splitV 325268821683607
                    (.splitV 289043888297675
                      FourMomentOptionPricing.JumpSub_23_01.subTree
                      FourMomentOptionPricing.JumpSub_23_02.subTree)
                    FourMomentOptionPricing.JumpSub_23_03.subTree)
                  FourMomentOptionPricing.JumpSub_23_04.subTree)
                FourMomentOptionPricing.JumpSub_23_05.subTree)))
          .exclude)
        .exclude)
      .exclude)
    .exclude)

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitX (by decide)
            FourMomentOptionPricing.JumpSub_23_00.subOk
            (chk_splitV (by decide)
              (by decide +kernel)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_23_01.subOk
                      FourMomentOptionPricing.JumpSub_23_02.subOk)
                    FourMomentOptionPricing.JumpSub_23_03.subOk)
                  FourMomentOptionPricing.JumpSub_23_04.subOk)
                FourMomentOptionPricing.JumpSub_23_05.subOk)))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_23
