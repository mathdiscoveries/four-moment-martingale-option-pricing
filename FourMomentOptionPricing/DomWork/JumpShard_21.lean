/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_21_00
public import FourMomentOptionPricing.DomWork.JumpSub_21_01
public import FourMomentOptionPricing.DomWork.JumpSub_21_02
public import FourMomentOptionPricing.DomWork.JumpSub_21_03
public import FourMomentOptionPricing.DomWork.JumpSub_21_04
public import FourMomentOptionPricing.DomWork.JumpSub_21_05
public import FourMomentOptionPricing.DomWork.JumpSub_21_06
public import FourMomentOptionPricing.DomWork.JumpSub_21_07
public import FourMomentOptionPricing.DomWork.JumpSub_21_08
public import FourMomentOptionPricing.DomWork.JumpSub_21_09

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_21`)

Covers `t ∈ [0.627813, 0.634375]` (`356` Accept leaves across `10` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_21

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2827416141058540
def tHi : Int := 2856971013613158

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3980781848363008
      (.splitX 900719925474098
        (.splitV 1769320367521792
          (.splitV 564563921903273
            (.splitV 318908756123778
              (.splitV 239686241177438
                (.splitV 207793249789548
                  FourMomentOptionPricing.JumpSub_21_00.subTree
                  (.splitV 223739745483493
                    FourMomentOptionPricing.JumpSub_21_01.subTree
                    FourMomentOptionPricing.JumpSub_21_02.subTree))
                (.splitV 276474304473093
                  (.splitV 258080272825265
                    (.splitV 248883257001351
                      FourMomentOptionPricing.JumpSub_21_03.subTree
                      FourMomentOptionPricing.JumpSub_21_04.subTree)
                    (.splitV 267277288649179
                      FourMomentOptionPricing.JumpSub_21_05.subTree
                      FourMomentOptionPricing.JumpSub_21_06.subTree))
                  FourMomentOptionPricing.JumpSub_21_07.subTree))
              FourMomentOptionPricing.JumpSub_21_08.subTree)
            FourMomentOptionPricing.JumpSub_21_09.subTree)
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
                  FourMomentOptionPricing.JumpSub_21_00.subOk
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_21_01.subOk
                    FourMomentOptionPricing.JumpSub_21_02.subOk))
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_21_03.subOk
                      FourMomentOptionPricing.JumpSub_21_04.subOk)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_21_05.subOk
                      FourMomentOptionPricing.JumpSub_21_06.subOk))
                  FourMomentOptionPricing.JumpSub_21_07.subOk))
              FourMomentOptionPricing.JumpSub_21_08.subOk)
            FourMomentOptionPricing.JumpSub_21_09.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_21
