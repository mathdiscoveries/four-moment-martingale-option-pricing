/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_04_00
public import FourMomentOptionPricing.DomWork.JumpSub_04_01
public import FourMomentOptionPricing.DomWork.JumpSub_04_02
public import FourMomentOptionPricing.DomWork.JumpSub_04_03
public import FourMomentOptionPricing.DomWork.JumpSub_04_04
public import FourMomentOptionPricing.DomWork.JumpSub_04_05
public import FourMomentOptionPricing.DomWork.JumpSub_04_06
public import FourMomentOptionPricing.DomWork.JumpSub_04_07
public import FourMomentOptionPricing.DomWork.JumpSub_04_08
public import FourMomentOptionPricing.DomWork.JumpSub_04_09

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_04`)

Covers `t ∈ [0.450625, 0.457187]` (`282` Accept leaves across `10` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_04

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2029434582083829
def tHi : Int := 2058989454638448

def tree : JumpTree :=
  (.splitV 4283697301815296
    (.splitX 1351079888211148
      (.splitV 1542202496909312
        (.splitV 527084911201623
          (.splitV 308141487611144
            (.splitV 235605253658141
              (.splitV 206016672391467
                (.splitV 193080328743143
                  (.splitV 186612156918981
                    FourMomentOptionPricing.JumpSub_04_00.subTree
                    FourMomentOptionPricing.JumpSub_04_01.subTree)
                  (.splitV 199548500567305
                    FourMomentOptionPricing.JumpSub_04_02.subTree
                    FourMomentOptionPricing.JumpSub_04_03.subTree))
                (.splitV 220810963024804
                  (.splitV 213413817708135
                    FourMomentOptionPricing.JumpSub_04_04.subTree
                    FourMomentOptionPricing.JumpSub_04_05.subTree)
                  FourMomentOptionPricing.JumpSub_04_06.subTree))
              FourMomentOptionPricing.JumpSub_04_07.subTree)
            FourMomentOptionPricing.JumpSub_04_08.subTree)
          FourMomentOptionPricing.JumpSub_04_09.subTree)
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
                    FourMomentOptionPricing.JumpSub_04_00.subOk
                    FourMomentOptionPricing.JumpSub_04_01.subOk)
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_04_02.subOk
                    FourMomentOptionPricing.JumpSub_04_03.subOk))
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_04_04.subOk
                    FourMomentOptionPricing.JumpSub_04_05.subOk)
                  FourMomentOptionPricing.JumpSub_04_06.subOk))
              FourMomentOptionPricing.JumpSub_04_07.subOk)
            FourMomentOptionPricing.JumpSub_04_08.subOk)
          FourMomentOptionPricing.JumpSub_04_09.subOk)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_04
