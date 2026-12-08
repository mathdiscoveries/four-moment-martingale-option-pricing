/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_13_00
public import FourMomentOptionPricing.DomWork.JumpSub_13_01
public import FourMomentOptionPricing.DomWork.JumpSub_13_02
public import FourMomentOptionPricing.DomWork.JumpSub_13_03
public import FourMomentOptionPricing.DomWork.JumpSub_13_04
public import FourMomentOptionPricing.DomWork.JumpSub_13_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_13`)

Covers `t ∈ [0.575312, 0.581875]` (`121` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_13

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2590977160621588
def tHi : Int := 2620532033176207

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3027711425511424
      (.splitX 900719925474098
        (.splitV 1345733512921088
          (.splitV 492367543501046
            (.splitV 297820502010229
              (.splitV 231625931352821
                (.splitV 205884958223820
                  (.splitV 193014471659319
                    FourMomentOptionPricing.JumpSub_13_00.subTree
                    FourMomentOptionPricing.JumpSub_13_01.subTree)
                  FourMomentOptionPricing.JumpSub_13_02.subTree)
                FourMomentOptionPricing.JumpSub_13_03.subTree)
              FourMomentOptionPricing.JumpSub_13_04.subTree)
            FourMomentOptionPricing.JumpSub_13_05.subTree)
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
                    FourMomentOptionPricing.JumpSub_13_00.subOk
                    FourMomentOptionPricing.JumpSub_13_01.subOk)
                  FourMomentOptionPricing.JumpSub_13_02.subOk)
                FourMomentOptionPricing.JumpSub_13_03.subOk)
              FourMomentOptionPricing.JumpSub_13_04.subOk)
            FourMomentOptionPricing.JumpSub_13_05.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_13
