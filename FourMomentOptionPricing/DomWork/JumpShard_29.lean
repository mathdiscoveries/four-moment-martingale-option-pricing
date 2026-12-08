/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_29_00
public import FourMomentOptionPricing.DomWork.JumpSub_29_01
public import FourMomentOptionPricing.DomWork.JumpSub_29_02
public import FourMomentOptionPricing.DomWork.JumpSub_29_03
public import FourMomentOptionPricing.DomWork.JumpSub_29_04
public import FourMomentOptionPricing.DomWork.JumpSub_29_05
public import FourMomentOptionPricing.DomWork.JumpSub_29_06
public import FourMomentOptionPricing.DomWork.JumpSub_29_07
public import FourMomentOptionPricing.DomWork.JumpSub_29_08

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_29`)

Covers `t ∈ [0.680313, 0.686875]` (`297` Accept leaves across `9` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_29

open FourMomentOptionPricing.JumpCore

def tLo : Int := 3063855121495491
def tHi : Int := 3093409994050110

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitX 900719925474098
      (.splitV 2363331524427776
        (.splitX 675539944105573
          (.splitV 1329378277457920
            (.splitV 489366427740763
              (.splitV 296911465701203
                (.splitV 231272165752297
                  (.splitV 205708075423558
                    (.splitV 192926030259188
                      FourMomentOptionPricing.JumpSub_29_00.subTree
                      FourMomentOptionPricing.JumpSub_29_01.subTree)
                    (.splitV 218490120587927
                      FourMomentOptionPricing.JumpSub_29_02.subTree
                      FourMomentOptionPricing.JumpSub_29_03.subTree))
                  (.splitV 264091815726750
                    (.splitV 247681990739523
                      FourMomentOptionPricing.JumpSub_29_04.subTree
                      FourMomentOptionPricing.JumpSub_29_05.subTree)
                    FourMomentOptionPricing.JumpSub_29_06.subTree))
                FourMomentOptionPricing.JumpSub_29_07.subTree)
              FourMomentOptionPricing.JumpSub_29_08.subTree)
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
                      FourMomentOptionPricing.JumpSub_29_00.subOk
                      FourMomentOptionPricing.JumpSub_29_01.subOk)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_29_02.subOk
                      FourMomentOptionPricing.JumpSub_29_03.subOk))
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_29_04.subOk
                      FourMomentOptionPricing.JumpSub_29_05.subOk)
                    FourMomentOptionPricing.JumpSub_29_06.subOk))
                FourMomentOptionPricing.JumpSub_29_07.subOk)
              FourMomentOptionPricing.JumpSub_29_08.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_29
