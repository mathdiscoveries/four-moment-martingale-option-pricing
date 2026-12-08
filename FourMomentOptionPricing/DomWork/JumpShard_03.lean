/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_03_00
public import FourMomentOptionPricing.DomWork.JumpSub_03_01
public import FourMomentOptionPricing.DomWork.JumpSub_03_02
public import FourMomentOptionPricing.DomWork.JumpSub_03_03
public import FourMomentOptionPricing.DomWork.JumpSub_03_04
public import FourMomentOptionPricing.DomWork.JumpSub_03_05
public import FourMomentOptionPricing.DomWork.JumpSub_03_06
public import FourMomentOptionPricing.DomWork.JumpSub_03_07
public import FourMomentOptionPricing.DomWork.JumpSub_03_08
public import FourMomentOptionPricing.DomWork.JumpSub_03_09
public import FourMomentOptionPricing.DomWork.JumpSub_03_10
public import FourMomentOptionPricing.DomWork.JumpSub_03_11
public import FourMomentOptionPricing.DomWork.JumpSub_03_12
public import FourMomentOptionPricing.DomWork.JumpSub_03_13
public import FourMomentOptionPricing.DomWork.JumpSub_03_14
public import FourMomentOptionPricing.DomWork.JumpSub_03_15

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_03`)

Covers `t ∈ [0.437500, 0.450625]` (`444` Accept leaves across `16` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_03

open FourMomentOptionPricing.JumpCore

def tLo : Int := 1970324836974591
def tHi : Int := 2029434582083829

def tree : JumpTree :=
  (.splitT 1999879709529210
    (.splitV 3957760823656448
      (.splitX 1351079888211148
        (.splitV 1424829630644224
          (.splitV 506630523898264
            (.splitV 302103362354193
              (.splitV 233285455193907
                (.splitV 206714720144363
                  (.splitV 193429352619591
                    (.splitV 186786668857205
                      FourMomentOptionPricing.JumpSub_03_00.subTree
                      FourMomentOptionPricing.JumpSub_03_01.subTree)
                    (.splitV 200072036381977
                      FourMomentOptionPricing.JumpSub_03_02.subTree
                      FourMomentOptionPricing.JumpSub_03_03.subTree))
                  FourMomentOptionPricing.JumpSub_03_04.subTree)
                FourMomentOptionPricing.JumpSub_03_05.subTree)
              FourMomentOptionPricing.JumpSub_03_06.subTree)
            FourMomentOptionPricing.JumpSub_03_07.subTree)
          .exclude)
        .exclude)
      .exclude)
    (.splitV 4118839277125632
      (.splitX 1351079888211148
        (.splitV 1482828869009408
          (.splitV 516839144876815
            (.splitV 305131878392127
              (.splitV 234451855512012
                (.splitV 205511779625423
                  (.splitV 192827882360121
                    (.splitV 186485933727470
                      FourMomentOptionPricing.JumpSub_03_08.subTree
                      FourMomentOptionPricing.JumpSub_03_09.subTree)
                    (.splitV 199169830992772
                      FourMomentOptionPricing.JumpSub_03_10.subTree
                      FourMomentOptionPricing.JumpSub_03_11.subTree))
                  FourMomentOptionPricing.JumpSub_03_12.subTree)
                FourMomentOptionPricing.JumpSub_03_13.subTree)
              FourMomentOptionPricing.JumpSub_03_14.subTree)
            FourMomentOptionPricing.JumpSub_03_15.subTree)
          .exclude)
        .exclude)
      .exclude))

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitT (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitV (by decide)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_03_00.subOk
                      FourMomentOptionPricing.JumpSub_03_01.subOk)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_03_02.subOk
                      FourMomentOptionPricing.JumpSub_03_03.subOk))
                  FourMomentOptionPricing.JumpSub_03_04.subOk)
                FourMomentOptionPricing.JumpSub_03_05.subOk)
              FourMomentOptionPricing.JumpSub_03_06.subOk)
            FourMomentOptionPricing.JumpSub_03_07.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitV (by decide)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_03_08.subOk
                      FourMomentOptionPricing.JumpSub_03_09.subOk)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_03_10.subOk
                      FourMomentOptionPricing.JumpSub_03_11.subOk))
                  FourMomentOptionPricing.JumpSub_03_12.subOk)
                FourMomentOptionPricing.JumpSub_03_13.subOk)
              FourMomentOptionPricing.JumpSub_03_14.subOk)
            FourMomentOptionPricing.JumpSub_03_15.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)))

end FourMomentOptionPricing.JumpShard_03
