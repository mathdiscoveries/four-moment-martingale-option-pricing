/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_25_00
public import FourMomentOptionPricing.DomWork.JumpSub_25_01
public import FourMomentOptionPricing.DomWork.JumpSub_25_02
public import FourMomentOptionPricing.DomWork.JumpSub_25_03
public import FourMomentOptionPricing.DomWork.JumpSub_25_04
public import FourMomentOptionPricing.DomWork.JumpSub_25_05

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_25`)

Covers `t ∈ [0.654062, 0.660625]` (`106` Accept leaves across `6` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_25

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2945635631277015
def tHi : Int := 2975190503831634

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitX 900719925474098
      (.splitV 2038357118943232
        (.splitX 675539944105573
          (.splitV 1146653188816896
            (.splitV 454491666540936
              (.splitV 286136226303258
                (.splitV 227036825396810
                  (.splitV 203590405245814
                    (.splitV 191867195170316
                      FourMomentOptionPricing.JumpSub_25_00.subTree
                      FourMomentOptionPricing.JumpSub_25_01.subTree)
                    FourMomentOptionPricing.JumpSub_25_02.subTree)
                  FourMomentOptionPricing.JumpSub_25_03.subTree)
                FourMomentOptionPricing.JumpSub_25_04.subTree)
              FourMomentOptionPricing.JumpSub_25_05.subTree)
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
                      FourMomentOptionPricing.JumpSub_25_00.subOk
                      FourMomentOptionPricing.JumpSub_25_01.subOk)
                    FourMomentOptionPricing.JumpSub_25_02.subOk)
                  FourMomentOptionPricing.JumpSub_25_03.subOk)
                FourMomentOptionPricing.JumpSub_25_04.subOk)
              FourMomentOptionPricing.JumpSub_25_05.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_25
