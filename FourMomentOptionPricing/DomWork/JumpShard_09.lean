/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_09_00
public import FourMomentOptionPricing.DomWork.JumpSub_09_01
public import FourMomentOptionPricing.DomWork.JumpSub_09_02
public import FourMomentOptionPricing.DomWork.JumpSub_09_03
public import FourMomentOptionPricing.DomWork.JumpSub_09_04
public import FourMomentOptionPricing.DomWork.JumpSub_09_05
public import FourMomentOptionPricing.DomWork.JumpSub_09_06
public import FourMomentOptionPricing.DomWork.JumpSub_09_07
public import FourMomentOptionPricing.DomWork.JumpSub_09_08
public import FourMomentOptionPricing.DomWork.JumpSub_09_09
public import FourMomentOptionPricing.DomWork.JumpSub_09_10
public import FourMomentOptionPricing.DomWork.JumpSub_09_11
public import FourMomentOptionPricing.DomWork.JumpSub_09_12
public import FourMomentOptionPricing.DomWork.JumpSub_09_13
public import FourMomentOptionPricing.DomWork.JumpSub_09_14
public import FourMomentOptionPricing.DomWork.JumpSub_09_15
public import FourMomentOptionPricing.DomWork.JumpSub_09_16

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_09`)

Covers `t ∈ [0.483437, 0.503125]` (`291` Accept leaves across `17` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_09

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2177208944856924
def tHi : Int := 2265873562520780

def tree : JumpTree :=
  (.splitT 2206763817411543
    (.splitX 1351079888211148
      (.splitV 1861473185824768
        (.splitX 900719925474098
          FourMomentOptionPricing.JumpSub_09_00.subTree
          (.splitV 196331545034752
            .exclude
            (.splitV 604537762768992
              (.splitV 344513908276993
                (.splitV 260074889018495
                  FourMomentOptionPricing.JumpSub_09_01.subTree
                  FourMomentOptionPricing.JumpSub_09_02.subTree)
                FourMomentOptionPricing.JumpSub_09_03.subTree)
              FourMomentOptionPricing.JumpSub_09_04.subTree)))
        .exclude)
      .exclude)
    (.splitT 2236318689966161
      (.splitX 1351079888211148
        (.splitV 1930261382037504
          (.splitX 900719925474098
            FourMomentOptionPricing.JumpSub_09_05.subTree
            (.splitV 203684529045504
              .exclude
              (.splitV 627028213507998
                (.splitV 357373678894543
                  (.splitV 269798979758808
                    (.splitV 234422435208600
                      FourMomentOptionPricing.JumpSub_09_06.subTree
                      FourMomentOptionPricing.JumpSub_09_07.subTree)
                    FourMomentOptionPricing.JumpSub_09_08.subTree)
                  FourMomentOptionPricing.JumpSub_09_09.subTree)
                FourMomentOptionPricing.JumpSub_09_10.subTree)))
          .exclude)
        .exclude)
      (.splitX 1351079888211148
        (.splitV 2000905004122112
          (.splitX 900719925474098
            FourMomentOptionPricing.JumpSub_09_11.subTree
            (.splitV 211243671486464
              .exclude
              (.splitV 650137308086832
                (.splitV 370590598815713
                  (.splitV 279794422232106
                    (.splitV 243114789788165
                      FourMomentOptionPricing.JumpSub_09_12.subTree
                      FourMomentOptionPricing.JumpSub_09_13.subTree)
                    FourMomentOptionPricing.JumpSub_09_14.subTree)
                  FourMomentOptionPricing.JumpSub_09_15.subTree)
                FourMomentOptionPricing.JumpSub_09_16.subTree)))
          .exclude)
        .exclude)))

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitT (by decide)
    (chk_splitX (by decide)
      (chk_splitV (by decide)
        (chk_splitX (by decide)
          FourMomentOptionPricing.JumpSub_09_00.subOk
          (chk_splitV (by decide)
            (by decide +kernel)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  FourMomentOptionPricing.JumpSub_09_01.subOk
                  FourMomentOptionPricing.JumpSub_09_02.subOk)
                FourMomentOptionPricing.JumpSub_09_03.subOk)
              FourMomentOptionPricing.JumpSub_09_04.subOk)))
        (by decide +kernel))
      (by decide +kernel))
    (chk_splitT (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitX (by decide)
            FourMomentOptionPricing.JumpSub_09_05.subOk
            (chk_splitV (by decide)
              (by decide +kernel)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_09_06.subOk
                      FourMomentOptionPricing.JumpSub_09_07.subOk)
                    FourMomentOptionPricing.JumpSub_09_08.subOk)
                  FourMomentOptionPricing.JumpSub_09_09.subOk)
                FourMomentOptionPricing.JumpSub_09_10.subOk)))
          (by decide +kernel))
        (by decide +kernel))
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitX (by decide)
            FourMomentOptionPricing.JumpSub_09_11.subOk
            (chk_splitV (by decide)
              (by decide +kernel)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_09_12.subOk
                      FourMomentOptionPricing.JumpSub_09_13.subOk)
                    FourMomentOptionPricing.JumpSub_09_14.subOk)
                  FourMomentOptionPricing.JumpSub_09_15.subOk)
                FourMomentOptionPricing.JumpSub_09_16.subOk)))
          (by decide +kernel))
        (by decide +kernel))))

end FourMomentOptionPricing.JumpShard_09
