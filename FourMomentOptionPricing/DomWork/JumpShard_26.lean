/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_26_00
public import FourMomentOptionPricing.DomWork.JumpSub_26_01
public import FourMomentOptionPricing.DomWork.JumpSub_26_02
public import FourMomentOptionPricing.DomWork.JumpSub_26_03
public import FourMomentOptionPricing.DomWork.JumpSub_26_04
public import FourMomentOptionPricing.DomWork.JumpSub_26_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_26`)

Covers `t ∈ [0.660625, 0.667188]` (`154` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_26

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2975190503831634
def tHi : Int := 3004745376386253

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitX 900719925474098
      (.splitV 2113673665445888
        (.splitX 675539944105573
          (.splitV 1188984386486272
            (.splitV 462804910947534
              (.splitV 288741269962472
                (.splitV 228067978972013
                  (.splitV 204105982033416
                    (.splitV 192124983564117
                      FourMomentOptionPricing.JumpSub_26_00.subTree
                      FourMomentOptionPricing.JumpSub_26_01.subTree)
                    FourMomentOptionPricing.JumpSub_26_02.subTree)
                  FourMomentOptionPricing.JumpSub_26_03.subTree)
                FourMomentOptionPricing.JumpSub_26_04.subTree)
              FourMomentOptionPricing.JumpSub_26_05.subTree)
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
                      FourMomentOptionPricing.JumpSub_26_00.subOk
                      FourMomentOptionPricing.JumpSub_26_01.subOk)
                    FourMomentOptionPricing.JumpSub_26_02.subOk)
                  FourMomentOptionPricing.JumpSub_26_03.subOk)
                FourMomentOptionPricing.JumpSub_26_04.subOk)
              FourMomentOptionPricing.JumpSub_26_05.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_26
