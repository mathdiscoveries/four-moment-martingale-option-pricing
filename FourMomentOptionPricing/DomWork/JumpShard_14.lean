/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_14_00
public import FourMomentOptionPricing.DomWork.JumpSub_14_01
public import FourMomentOptionPricing.DomWork.JumpSub_14_02
public import FourMomentOptionPricing.DomWork.JumpSub_14_03
public import FourMomentOptionPricing.DomWork.JumpSub_14_04
public import FourMomentOptionPricing.DomWork.JumpSub_14_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_14`)

Covers `t ∈ [0.581875, 0.588437]` (`140` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_14

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2620532033176207
def tHi : Int := 2650086905730826

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3132165030150144
      (.splitX 900719925474098
        (.splitV 1392119159717888
          (.splitV 500781282755686
            (.splitV 300354350620237
              (.splitV 232609177938653
                (.splitV 206376581516736
                  (.splitV 193260283305777
                    FourMomentOptionPricing.JumpSub_14_00.subTree
                    FourMomentOptionPricing.JumpSub_14_01.subTree)
                  FourMomentOptionPricing.JumpSub_14_02.subTree)
                FourMomentOptionPricing.JumpSub_14_03.subTree)
              FourMomentOptionPricing.JumpSub_14_04.subTree)
            FourMomentOptionPricing.JumpSub_14_05.subTree)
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
                    FourMomentOptionPricing.JumpSub_14_00.subOk
                    FourMomentOptionPricing.JumpSub_14_01.subOk)
                  FourMomentOptionPricing.JumpSub_14_02.subOk)
                FourMomentOptionPricing.JumpSub_14_03.subOk)
              FourMomentOptionPricing.JumpSub_14_04.subOk)
            FourMomentOptionPricing.JumpSub_14_05.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_14
