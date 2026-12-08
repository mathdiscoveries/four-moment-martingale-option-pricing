/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_20_00
public import FourMomentOptionPricing.DomWork.JumpSub_20_01
public import FourMomentOptionPricing.DomWork.JumpSub_20_02
public import FourMomentOptionPricing.DomWork.JumpSub_20_03
public import FourMomentOptionPricing.DomWork.JumpSub_20_04
public import FourMomentOptionPricing.DomWork.JumpSub_20_05
public import FourMomentOptionPricing.DomWork.JumpSub_20_06
public import FourMomentOptionPricing.DomWork.JumpSub_20_07
public import FourMomentOptionPricing.DomWork.JumpSub_20_08

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_20`)

Covers `t ∈ [0.621250, 0.627813]` (`315` Accept leaves across `9` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_20

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2797861268503921
def tHi : Int := 2827416141058540

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3844992162332672
      (.splitX 900719925474098
        (.splitV 1708915947470848
          (.splitV 554843157089899
            (.splitV 316151320447606
              (.splitV 238647771325065
                (.splitV 207342616363578
                  FourMomentOptionPricing.JumpSub_20_00.subTree
                  (.splitV 222995193844321
                    FourMomentOptionPricing.JumpSub_20_01.subTree
                    FourMomentOptionPricing.JumpSub_20_02.subTree))
                (.splitV 274679464151031
                  (.splitV 256663617738048
                    (.splitV 247655694531556
                      FourMomentOptionPricing.JumpSub_20_03.subTree
                      FourMomentOptionPricing.JumpSub_20_04.subTree)
                    FourMomentOptionPricing.JumpSub_20_05.subTree)
                  FourMomentOptionPricing.JumpSub_20_06.subTree))
              FourMomentOptionPricing.JumpSub_20_07.subTree)
            FourMomentOptionPricing.JumpSub_20_08.subTree)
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
                  FourMomentOptionPricing.JumpSub_20_00.subOk
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_20_01.subOk
                    FourMomentOptionPricing.JumpSub_20_02.subOk))
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_20_03.subOk
                      FourMomentOptionPricing.JumpSub_20_04.subOk)
                    FourMomentOptionPricing.JumpSub_20_05.subOk)
                  FourMomentOptionPricing.JumpSub_20_06.subOk))
              FourMomentOptionPricing.JumpSub_20_07.subOk)
            FourMomentOptionPricing.JumpSub_20_08.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_20
