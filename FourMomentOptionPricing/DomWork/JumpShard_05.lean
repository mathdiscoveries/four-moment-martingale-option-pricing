/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_05_00
public import FourMomentOptionPricing.DomWork.JumpSub_05_01
public import FourMomentOptionPricing.DomWork.JumpSub_05_02
public import FourMomentOptionPricing.DomWork.JumpSub_05_03
public import FourMomentOptionPricing.DomWork.JumpSub_05_04
public import FourMomentOptionPricing.DomWork.JumpSub_05_05
public import FourMomentOptionPricing.DomWork.JumpSub_05_06
public import FourMomentOptionPricing.DomWork.JumpSub_05_07
public import FourMomentOptionPricing.DomWork.JumpSub_05_08
public import FourMomentOptionPricing.DomWork.JumpSub_05_09

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_05`)

Covers `t ∈ [0.457187, 0.463750]` (`314` Accept leaves across `10` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_05

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2058989454638448
def tHi : Int := 2088544327193067

def tree : JumpTree :=
  (.splitV 4452472336678912
    (.splitX 1351079888211148
      (.splitV 1602950514343936
        (.splitV 537365698164393
          (.splitV 311132123575489
            (.splitV 236745814391516
              (.splitV 206514731820773
                (.splitV 193329358457796
                  (.splitV 186736671776307
                    FourMomentOptionPricing.JumpSub_05_00.subTree
                    FourMomentOptionPricing.JumpSub_05_01.subTree)
                  (.splitV 199922045139284
                    FourMomentOptionPricing.JumpSub_05_02.subTree
                    FourMomentOptionPricing.JumpSub_05_03.subTree))
                (.splitV 221630273106144
                  (.splitV 214072502463458
                    FourMomentOptionPricing.JumpSub_05_04.subTree
                    FourMomentOptionPricing.JumpSub_05_05.subTree)
                  FourMomentOptionPricing.JumpSub_05_06.subTree))
              FourMomentOptionPricing.JumpSub_05_07.subTree)
            FourMomentOptionPricing.JumpSub_05_08.subTree)
          FourMomentOptionPricing.JumpSub_05_09.subTree)
        .exclude)
      .exclude)
    .exclude)

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitV (by decide)
    (chk_splitX (by decide)
      (chk_splitV (by decide)
        (chk_splitV (by decide)
          (chk_splitV (by decide)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_05_00.subOk
                    FourMomentOptionPricing.JumpSub_05_01.subOk)
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_05_02.subOk
                    FourMomentOptionPricing.JumpSub_05_03.subOk))
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_05_04.subOk
                    FourMomentOptionPricing.JumpSub_05_05.subOk)
                  FourMomentOptionPricing.JumpSub_05_06.subOk))
              FourMomentOptionPricing.JumpSub_05_07.subOk)
            FourMomentOptionPricing.JumpSub_05_08.subOk)
          FourMomentOptionPricing.JumpSub_05_09.subOk)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_05
