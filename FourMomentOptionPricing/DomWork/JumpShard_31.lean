/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_31_00
public import FourMomentOptionPricing.DomWork.JumpSub_31_01
public import FourMomentOptionPricing.DomWork.JumpSub_31_02
public import FourMomentOptionPricing.DomWork.JumpSub_31_03
public import FourMomentOptionPricing.DomWork.JumpSub_31_04
public import FourMomentOptionPricing.DomWork.JumpSub_31_05
public import FourMomentOptionPricing.DomWork.JumpSub_31_06
public import FourMomentOptionPricing.DomWork.JumpSub_31_07
public import FourMomentOptionPricing.DomWork.JumpSub_31_08
public import FourMomentOptionPricing.DomWork.JumpSub_31_09

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_31`)

Covers `t ∈ [0.693438, 0.700000]` (`406` Accept leaves across `10` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_31

open FourMomentOptionPricing.JumpCore

def tLo : Int := 3122964866604729
def tHi : Int := 3152519739159348

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitX 900719925474098
      (.splitV 2553272158126080
        (.splitX 675539944105573
          (.splitV 1436237063782400
            (.splitV 508654566686118
              (.splitV 302706228346090
                (.splitV 233518106979495
                  (.splitV 206831046037157
                    (.splitV 193487515565988
                      FourMomentOptionPricing.JumpSub_31_00.subTree
                      FourMomentOptionPricing.JumpSub_31_01.subTree)
                    (.splitV 220174576508326
                      FourMomentOptionPricing.JumpSub_31_02.subTree
                      FourMomentOptionPricing.JumpSub_31_03.subTree))
                  (.splitV 268112167662792
                    (.splitV 250815137321143
                      (.splitV 242166622150319
                        FourMomentOptionPricing.JumpSub_31_04.subTree
                        FourMomentOptionPricing.JumpSub_31_05.subTree)
                      FourMomentOptionPricing.JumpSub_31_06.subTree)
                    FourMomentOptionPricing.JumpSub_31_07.subTree))
                FourMomentOptionPricing.JumpSub_31_08.subTree)
              FourMomentOptionPricing.JumpSub_31_09.subTree)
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
                      FourMomentOptionPricing.JumpSub_31_00.subOk
                      FourMomentOptionPricing.JumpSub_31_01.subOk)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_31_02.subOk
                      FourMomentOptionPricing.JumpSub_31_03.subOk))
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      (chk_splitV (by decide)
                        FourMomentOptionPricing.JumpSub_31_04.subOk
                        FourMomentOptionPricing.JumpSub_31_05.subOk)
                      FourMomentOptionPricing.JumpSub_31_06.subOk)
                    FourMomentOptionPricing.JumpSub_31_07.subOk))
                FourMomentOptionPricing.JumpSub_31_08.subOk)
              FourMomentOptionPricing.JumpSub_31_09.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_31
