/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_27_00
public import FourMomentOptionPricing.DomWork.JumpSub_27_01
public import FourMomentOptionPricing.DomWork.JumpSub_27_02
public import FourMomentOptionPricing.DomWork.JumpSub_27_03
public import FourMomentOptionPricing.DomWork.JumpSub_27_04
public import FourMomentOptionPricing.DomWork.JumpSub_27_05
public import FourMomentOptionPricing.DomWork.JumpSub_27_06

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_27`)

Covers `t ∈ [0.667188, 0.673750]` (`201` Accept leaves across `7` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_27

open FourMomentOptionPricing.JumpCore

def tLo : Int := 3004745376386253
def tHi : Int := 3034300248940872

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitX 900719925474098
      (.splitV 2192701063692288
        (.splitX 675539944105573
          (.splitV 1233445887934464
            (.splitV 471378677552699
              (.splitV 291403557739209
                (.splitV 229116996667530
                  (.splitV 204630490881174
                    (.splitV 192387237987996
                      FourMomentOptionPricing.JumpSub_27_00.subTree
                      FourMomentOptionPricing.JumpSub_27_01.subTree)
                    (.splitV 216873743774352
                      FourMomentOptionPricing.JumpSub_27_02.subTree
                      FourMomentOptionPricing.JumpSub_27_03.subTree))
                  FourMomentOptionPricing.JumpSub_27_04.subTree)
                FourMomentOptionPricing.JumpSub_27_05.subTree)
              FourMomentOptionPricing.JumpSub_27_06.subTree)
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
                      FourMomentOptionPricing.JumpSub_27_00.subOk
                      FourMomentOptionPricing.JumpSub_27_01.subOk)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_27_02.subOk
                      FourMomentOptionPricing.JumpSub_27_03.subOk))
                  FourMomentOptionPricing.JumpSub_27_04.subOk)
                FourMomentOptionPricing.JumpSub_27_05.subOk)
              FourMomentOptionPricing.JumpSub_27_06.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_27
