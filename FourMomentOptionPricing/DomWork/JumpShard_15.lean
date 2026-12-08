/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_15_00
public import FourMomentOptionPricing.DomWork.JumpSub_15_01
public import FourMomentOptionPricing.DomWork.JumpSub_15_02
public import FourMomentOptionPricing.DomWork.JumpSub_15_03
public import FourMomentOptionPricing.DomWork.JumpSub_15_04
public import FourMomentOptionPricing.DomWork.JumpSub_15_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_15`)

Covers `t ∈ [0.588437, 0.595000]` (`156` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_15

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2650086905730826
def tHi : Int := 2679641778285445

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3240260767055872
      (.splitX 900719925474098
        (.splitV 1440154073956352
          (.splitV 509347714270944
            (.splitV 302912408210203
              (.splitV 233597620599300
                (.splitV 206870802847059
                  (.splitV 193507393970939
                    FourMomentOptionPricing.JumpSub_15_00.subTree
                    FourMomentOptionPricing.JumpSub_15_01.subTree)
                  FourMomentOptionPricing.JumpSub_15_02.subTree)
                FourMomentOptionPricing.JumpSub_15_03.subTree)
              FourMomentOptionPricing.JumpSub_15_04.subTree)
            FourMomentOptionPricing.JumpSub_15_05.subTree)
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
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_15_00.subOk
                    FourMomentOptionPricing.JumpSub_15_01.subOk)
                  FourMomentOptionPricing.JumpSub_15_02.subOk)
                FourMomentOptionPricing.JumpSub_15_03.subOk)
              FourMomentOptionPricing.JumpSub_15_04.subOk)
            FourMomentOptionPricing.JumpSub_15_05.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_15
