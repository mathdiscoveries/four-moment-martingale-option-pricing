/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_08_00
public import FourMomentOptionPricing.DomWork.JumpSub_08_01
public import FourMomentOptionPricing.DomWork.JumpSub_08_02
public import FourMomentOptionPricing.DomWork.JumpSub_08_03
public import FourMomentOptionPricing.DomWork.JumpSub_08_04
public import FourMomentOptionPricing.DomWork.JumpSub_08_05
public import FourMomentOptionPricing.DomWork.JumpSub_08_06
public import FourMomentOptionPricing.DomWork.JumpSub_08_07
public import FourMomentOptionPricing.DomWork.JumpSub_08_08
public import FourMomentOptionPricing.DomWork.JumpSub_08_09
public import FourMomentOptionPricing.DomWork.JumpSub_08_10
public import FourMomentOptionPricing.DomWork.JumpSub_08_11
public import FourMomentOptionPricing.DomWork.JumpSub_08_12
public import FourMomentOptionPricing.DomWork.JumpSub_08_13
public import FourMomentOptionPricing.DomWork.JumpSub_08_14

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_08`)

Covers `t ∈ [0.476875, 0.483437]` (`422` Accept leaves across `15` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_08

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2147654072302305
def tHi : Int := 2177208944856924

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 1794402976530432
      (.splitV 568551583462922
        (.splitV 320033042008134
          (.splitV 240108366262741
            (.splitV 207976147558263
              (.splitV 194060066326541
                (.splitV 187102025710680
                  FourMomentOptionPricing.JumpSub_08_00.subTree
                  FourMomentOptionPricing.JumpSub_08_01.subTree)
                (.splitV 201018106942402
                  FourMomentOptionPricing.JumpSub_08_02.subTree
                  FourMomentOptionPricing.JumpSub_08_03.subTree))
              (.splitV 224042256910502
                (.splitV 216009202234382
                  FourMomentOptionPricing.JumpSub_08_04.subTree
                  FourMomentOptionPricing.JumpSub_08_05.subTree)
                (.splitV 232075311586621
                  FourMomentOptionPricing.JumpSub_08_06.subTree
                  FourMomentOptionPricing.JumpSub_08_07.subTree)))
            (.splitV 277204997910694
              (.splitV 258656682086717
                (.splitV 249382524174729
                  (.splitV 244745445218735
                    FourMomentOptionPricing.JumpSub_08_08.subTree
                    FourMomentOptionPricing.JumpSub_08_09.subTree)
                  FourMomentOptionPricing.JumpSub_08_10.subTree)
                FourMomentOptionPricing.JumpSub_08_11.subTree)
              FourMomentOptionPricing.JumpSub_08_12.subTree))
          FourMomentOptionPricing.JumpSub_08_13.subTree)
        FourMomentOptionPricing.JumpSub_08_14.subTree)
      .exclude)
    .exclude)

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitV (by decide)
        (chk_splitV (by decide)
          (chk_splitV (by decide)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_08_00.subOk
                  FourMomentOptionPricing.JumpSub_08_01.subOk)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_08_02.subOk
                  FourMomentOptionPricing.JumpSub_08_03.subOk))
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_08_04.subOk
                  FourMomentOptionPricing.JumpSub_08_05.subOk)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_08_06.subOk
                  FourMomentOptionPricing.JumpSub_08_07.subOk)))
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_08_08.subOk
                    FourMomentOptionPricing.JumpSub_08_09.subOk)
                  FourMomentOptionPricing.JumpSub_08_10.subOk)
                FourMomentOptionPricing.JumpSub_08_11.subOk)
              FourMomentOptionPricing.JumpSub_08_12.subOk))
          FourMomentOptionPricing.JumpSub_08_13.subOk)
        FourMomentOptionPricing.JumpSub_08_14.subOk)
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_08
