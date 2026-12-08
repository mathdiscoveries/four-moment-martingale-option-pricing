/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_06_00
public import FourMomentOptionPricing.DomWork.JumpSub_06_01
public import FourMomentOptionPricing.DomWork.JumpSub_06_02
public import FourMomentOptionPricing.DomWork.JumpSub_06_03
public import FourMomentOptionPricing.DomWork.JumpSub_06_04
public import FourMomentOptionPricing.DomWork.JumpSub_06_05
public import FourMomentOptionPricing.DomWork.JumpSub_06_06
public import FourMomentOptionPricing.DomWork.JumpSub_06_07
public import FourMomentOptionPricing.DomWork.JumpSub_06_08
public import FourMomentOptionPricing.DomWork.JumpSub_06_09
public import FourMomentOptionPricing.DomWork.JumpSub_06_10

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_06`)

Covers `t ∈ [0.463750, 0.470312]` (`344` Accept leaves across `11` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_06

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2088544327193067
def tHi : Int := 2118099199747686

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 1665210360266752
      (.splitV 547702136493579
        (.splitV 314110244202413
          (.splitV 237876167679171
            (.splitV 207007151578898
              (.splitV 193575568336858
                (.splitV 186859776715838
                  FourMomentOptionPricing.JumpSub_06_00.subTree
                  FourMomentOptionPricing.JumpSub_06_01.subTree)
                (.splitV 200291359957878
                  FourMomentOptionPricing.JumpSub_06_02.subTree
                  FourMomentOptionPricing.JumpSub_06_03.subTree))
              (.splitV 222441659629034
                (.splitV 214724405603966
                  FourMomentOptionPricing.JumpSub_06_04.subTree
                  FourMomentOptionPricing.JumpSub_06_05.subTree)
                (.splitV 230158913654102
                  FourMomentOptionPricing.JumpSub_06_06.subTree
                  FourMomentOptionPricing.JumpSub_06_07.subTree)))
            FourMomentOptionPricing.JumpSub_06_08.subTree)
          FourMomentOptionPricing.JumpSub_06_09.subTree)
        FourMomentOptionPricing.JumpSub_06_10.subTree)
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
                  FourMomentOptionPricing.JumpSub_06_00.subOk
                  FourMomentOptionPricing.JumpSub_06_01.subOk)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_06_02.subOk
                  FourMomentOptionPricing.JumpSub_06_03.subOk))
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_06_04.subOk
                  FourMomentOptionPricing.JumpSub_06_05.subOk)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_06_06.subOk
                  FourMomentOptionPricing.JumpSub_06_07.subOk)))
            FourMomentOptionPricing.JumpSub_06_08.subOk)
          FourMomentOptionPricing.JumpSub_06_09.subOk)
        FourMomentOptionPricing.JumpSub_06_10.subOk)
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_06
