/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_07_00
public import FourMomentOptionPricing.DomWork.JumpSub_07_01
public import FourMomentOptionPricing.DomWork.JumpSub_07_02
public import FourMomentOptionPricing.DomWork.JumpSub_07_03
public import FourMomentOptionPricing.DomWork.JumpSub_07_04
public import FourMomentOptionPricing.DomWork.JumpSub_07_05
public import FourMomentOptionPricing.DomWork.JumpSub_07_06
public import FourMomentOptionPricing.DomWork.JumpSub_07_07
public import FourMomentOptionPricing.DomWork.JumpSub_07_08
public import FourMomentOptionPricing.DomWork.JumpSub_07_09
public import FourMomentOptionPricing.DomWork.JumpSub_07_10

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_07`)

Covers `t ∈ [0.470312, 0.476875]` (`382` Accept leaves across `11` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_07

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2118099199747686
def tHi : Int := 2147654072302305

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 1728982034677760
      (.splitV 558091134031172
        (.splitV 317075323748887
          (.splitV 238996260212067
            (.splitV 207493948676485
              (.splitV 193818966885652
                (.splitV 186981475990235
                  FourMomentOptionPricing.JumpSub_07_00.subTree
                  FourMomentOptionPricing.JumpSub_07_01.subTree)
                (.splitV 200656457781068
                  FourMomentOptionPricing.JumpSub_07_02.subTree
                  FourMomentOptionPricing.JumpSub_07_03.subTree))
              (.splitV 223245104444276
                (.splitV 215369526560380
                  FourMomentOptionPricing.JumpSub_07_04.subTree
                  FourMomentOptionPricing.JumpSub_07_05.subTree)
                (.splitV 231120682328171
                  FourMomentOptionPricing.JumpSub_07_06.subTree
                  FourMomentOptionPricing.JumpSub_07_07.subTree)))
            FourMomentOptionPricing.JumpSub_07_08.subTree)
          FourMomentOptionPricing.JumpSub_07_09.subTree)
        FourMomentOptionPricing.JumpSub_07_10.subTree)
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
                  FourMomentOptionPricing.JumpSub_07_00.subOk
                  FourMomentOptionPricing.JumpSub_07_01.subOk)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_07_02.subOk
                  FourMomentOptionPricing.JumpSub_07_03.subOk))
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_07_04.subOk
                  FourMomentOptionPricing.JumpSub_07_05.subOk)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_07_06.subOk
                  FourMomentOptionPricing.JumpSub_07_07.subOk)))
            FourMomentOptionPricing.JumpSub_07_08.subOk)
          FourMomentOptionPricing.JumpSub_07_09.subOk)
        FourMomentOptionPricing.JumpSub_07_10.subOk)
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_07
