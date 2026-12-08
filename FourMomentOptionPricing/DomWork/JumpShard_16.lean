/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_16_00
public import FourMomentOptionPricing.DomWork.JumpSub_16_01
public import FourMomentOptionPricing.DomWork.JumpSub_16_02
public import FourMomentOptionPricing.DomWork.JumpSub_16_03
public import FourMomentOptionPricing.DomWork.JumpSub_16_04
public import FourMomentOptionPricing.DomWork.JumpSub_16_05
public import FourMomentOptionPricing.DomWork.JumpSub_16_06

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_16`)

Covers `t ∈ [0.595000, 0.601562]` (`173` Accept leaves across `7` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_16

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2679641778285445
def tHi : Int := 2709196650840064

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3352342233612288
      (.splitX 900719925474098
        (.splitV 1489975694589952
          (.splitV 518083158689659
            (.splitV 305498878585284
              (.splitV 234592807712323
                (.splitV 205573547072283
                  (.splitV 192858766083551
                    FourMomentOptionPricing.JumpSub_16_00.subTree
                    FourMomentOptionPricing.JumpSub_16_01.subTree)
                  (.splitV 220083177392303
                    FourMomentOptionPricing.JumpSub_16_02.subTree
                    FourMomentOptionPricing.JumpSub_16_03.subTree))
                FourMomentOptionPricing.JumpSub_16_04.subTree)
              FourMomentOptionPricing.JumpSub_16_05.subTree)
            FourMomentOptionPricing.JumpSub_16_06.subTree)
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
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_16_00.subOk
                    FourMomentOptionPricing.JumpSub_16_01.subOk)
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_16_02.subOk
                    FourMomentOptionPricing.JumpSub_16_03.subOk))
                FourMomentOptionPricing.JumpSub_16_04.subOk)
              FourMomentOptionPricing.JumpSub_16_05.subOk)
            FourMomentOptionPricing.JumpSub_16_06.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_16
