/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_28_00
public import FourMomentOptionPricing.DomWork.JumpSub_28_01
public import FourMomentOptionPricing.DomWork.JumpSub_28_02
public import FourMomentOptionPricing.DomWork.JumpSub_28_03
public import FourMomentOptionPricing.DomWork.JumpSub_28_04
public import FourMomentOptionPricing.DomWork.JumpSub_28_05
public import FourMomentOptionPricing.DomWork.JumpSub_28_06

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_28`)

Covers `t ∈ [0.673750, 0.680313]` (`246` Accept leaves across `7` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_28

open FourMomentOptionPricing.JumpCore

def tLo : Int := 3034300248940872
def tHi : Int := 3063855121495491

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitX 900719925474098
      (.splitV 2275782911066112
        (.splitX 675539944105573
          (.splitV 1280175132114944
            (.splitV 480224791028610
              (.splitV 294125156348824
                (.splitV 230184442961104
                  (.splitV 205164214027961
                    (.splitV 192654099561390
                      FourMomentOptionPricing.JumpSub_28_00.subTree
                      FourMomentOptionPricing.JumpSub_28_01.subTree)
                    (.splitV 217674328494532
                      FourMomentOptionPricing.JumpSub_28_02.subTree
                      FourMomentOptionPricing.JumpSub_28_03.subTree))
                  FourMomentOptionPricing.JumpSub_28_04.subTree)
                FourMomentOptionPricing.JumpSub_28_05.subTree)
              FourMomentOptionPricing.JumpSub_28_06.subTree)
            .exclude)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitX (by decide)
    (chk_splitX (by decide)
      (chk_splitV (by decide)
        (chk_splitX (by decide)
          (chk_splitV (by decide)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_28_00.subOk
                      FourMomentOptionPricing.JumpSub_28_01.subOk)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_28_02.subOk
                      FourMomentOptionPricing.JumpSub_28_03.subOk))
                  FourMomentOptionPricing.JumpSub_28_04.subOk)
                FourMomentOptionPricing.JumpSub_28_05.subOk)
              FourMomentOptionPricing.JumpSub_28_06.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_28
