/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_12_00
public import FourMomentOptionPricing.DomWork.JumpSub_12_01
public import FourMomentOptionPricing.DomWork.JumpSub_12_02
public import FourMomentOptionPricing.DomWork.JumpSub_12_03
public import FourMomentOptionPricing.DomWork.JumpSub_12_04
public import FourMomentOptionPricing.DomWork.JumpSub_12_05
public import FourMomentOptionPricing.DomWork.JumpSub_12_06
public import FourMomentOptionPricing.DomWork.JumpSub_12_07
public import FourMomentOptionPricing.DomWork.JumpSub_12_08

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_12`)

Covers `t ∈ [0.562187, 0.575312]` (`171` Accept leaves across `9` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_12

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2531867415512350
def tHi : Int := 2590977160621588

def tree : JumpTree :=
  (.splitT 2561422288066969
    (.splitX 1351079888211148
      (.splitV 2829112137744384
        (.splitX 900719925474098
          (.splitV 1257428985315328
            (.splitV 475939353687460
              (.splitV 292809856112651
                FourMomentOptionPricing.JumpSub_12_00.subTree
                FourMomentOptionPricing.JumpSub_12_01.subTree)
              FourMomentOptionPricing.JumpSub_12_02.subTree)
            .exclude)
          .exclude)
        .exclude)
      .exclude)
    (.splitX 1351079888211148
      (.splitV 2926762514186240
        (.splitX 900719925474098
          (.splitV 1300859694612480
            (.splitV 484088885884319
              (.splitV 295306114131272
                (.splitV 230646093013674
                  (.splitV 205395039054246
                    (.splitV 192769512074532
                      FourMomentOptionPricing.JumpSub_12_03.subTree
                      FourMomentOptionPricing.JumpSub_12_04.subTree)
                    FourMomentOptionPricing.JumpSub_12_05.subTree)
                  FourMomentOptionPricing.JumpSub_12_06.subTree)
                FourMomentOptionPricing.JumpSub_12_07.subTree)
              FourMomentOptionPricing.JumpSub_12_08.subTree)
            .exclude)
          .exclude)
        .exclude)
      .exclude))

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitT (by decide)
    (chk_splitX (by decide)
      (chk_splitV (by decide)
        (chk_splitX (by decide)
          (chk_splitV (by decide)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                FourMomentOptionPricing.JumpSub_12_00.subOk
                FourMomentOptionPricing.JumpSub_12_01.subOk)
              FourMomentOptionPricing.JumpSub_12_02.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (chk_splitX (by decide)
      (chk_splitV (by decide)
        (chk_splitX (by decide)
          (chk_splitV (by decide)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_12_03.subOk
                      FourMomentOptionPricing.JumpSub_12_04.subOk)
                    FourMomentOptionPricing.JumpSub_12_05.subOk)
                  FourMomentOptionPricing.JumpSub_12_06.subOk)
                FourMomentOptionPricing.JumpSub_12_07.subOk)
              FourMomentOptionPricing.JumpSub_12_08.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel)))

end FourMomentOptionPricing.JumpShard_12
