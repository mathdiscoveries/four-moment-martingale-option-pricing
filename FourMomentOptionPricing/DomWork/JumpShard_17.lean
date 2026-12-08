/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_17_00
public import FourMomentOptionPricing.DomWork.JumpSub_17_01
public import FourMomentOptionPricing.DomWork.JumpSub_17_02
public import FourMomentOptionPricing.DomWork.JumpSub_17_03
public import FourMomentOptionPricing.DomWork.JumpSub_17_04
public import FourMomentOptionPricing.DomWork.JumpSub_17_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_17`)

Covers `t ∈ [0.601562, 0.608125]` (`189` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_17

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2709196650840064
def tHi : Int := 2738751523394683

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3468546868772864
      (.splitX 900719925474098
        (.splitV 1541652741095424
          (.splitV 526990956671251
            (.splitV 308114022796253
              (.splitV 235594753613302
                (.splitV 206012081644092
                  FourMomentOptionPricing.JumpSub_17_00.subTree
                  (.splitV 220803417628697
                    FourMomentOptionPricing.JumpSub_17_01.subTree
                    FourMomentOptionPricing.JumpSub_17_02.subTree))
                FourMomentOptionPricing.JumpSub_17_03.subTree)
              FourMomentOptionPricing.JumpSub_17_04.subTree)
            FourMomentOptionPricing.JumpSub_17_05.subTree)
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
                  FourMomentOptionPricing.JumpSub_17_00.subOk
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_17_01.subOk
                    FourMomentOptionPricing.JumpSub_17_02.subOk))
                FourMomentOptionPricing.JumpSub_17_03.subOk)
              FourMomentOptionPricing.JumpSub_17_04.subOk)
            FourMomentOptionPricing.JumpSub_17_05.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_17
