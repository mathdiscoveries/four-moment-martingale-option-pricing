/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_30_00
public import FourMomentOptionPricing.DomWork.JumpSub_30_01
public import FourMomentOptionPricing.DomWork.JumpSub_30_02
public import FourMomentOptionPricing.DomWork.JumpSub_30_03
public import FourMomentOptionPricing.DomWork.JumpSub_30_04
public import FourMomentOptionPricing.DomWork.JumpSub_30_05
public import FourMomentOptionPricing.DomWork.JumpSub_30_06
public import FourMomentOptionPricing.DomWork.JumpSub_30_07
public import FourMomentOptionPricing.DomWork.JumpSub_30_08

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_30`)

Covers `t ∈ [0.686875, 0.693438]` (`348` Accept leaves across `9` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_30

open FourMomentOptionPricing.JumpCore

def tLo : Int := 3093409994050110
def tHi : Int := 3122964866604729

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitX 900719925474098
      (.splitV 2455621781684224
        (.splitX 675539944105573
          (.splitV 1381330201870336
            (.splitV 498836974668832
              (.splitV 299770713261797
                (.splitV 232383069309483
                  (.splitV 206263527202151
                    (.splitV 193203756148485
                      FourMomentOptionPricing.JumpSub_30_00.subTree
                      FourMomentOptionPricing.JumpSub_30_01.subTree)
                    (.splitV 219323298255817
                      FourMomentOptionPricing.JumpSub_30_02.subTree
                      FourMomentOptionPricing.JumpSub_30_03.subTree))
                  (.splitV 266076891285640
                    (.splitV 249229980297561
                      FourMomentOptionPricing.JumpSub_30_04.subTree
                      FourMomentOptionPricing.JumpSub_30_05.subTree)
                    FourMomentOptionPricing.JumpSub_30_06.subTree))
                FourMomentOptionPricing.JumpSub_30_07.subTree)
              FourMomentOptionPricing.JumpSub_30_08.subTree)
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
                      FourMomentOptionPricing.JumpSub_30_00.subOk
                      FourMomentOptionPricing.JumpSub_30_01.subOk)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_30_02.subOk
                      FourMomentOptionPricing.JumpSub_30_03.subOk))
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_30_04.subOk
                      FourMomentOptionPricing.JumpSub_30_05.subOk)
                    FourMomentOptionPricing.JumpSub_30_06.subOk))
                FourMomentOptionPricing.JumpSub_30_07.subOk)
              FourMomentOptionPricing.JumpSub_30_08.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_30
