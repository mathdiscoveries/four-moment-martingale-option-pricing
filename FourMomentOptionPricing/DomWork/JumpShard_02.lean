/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_02_00
public import FourMomentOptionPricing.DomWork.JumpSub_02_01
public import FourMomentOptionPricing.DomWork.JumpSub_02_02
public import FourMomentOptionPricing.DomWork.JumpSub_02_03
public import FourMomentOptionPricing.DomWork.JumpSub_02_04
public import FourMomentOptionPricing.DomWork.JumpSub_02_05
public import FourMomentOptionPricing.DomWork.JumpSub_02_06
public import FourMomentOptionPricing.DomWork.JumpSub_02_07
public import FourMomentOptionPricing.DomWork.JumpSub_02_08
public import FourMomentOptionPricing.DomWork.JumpSub_02_09
public import FourMomentOptionPricing.DomWork.JumpSub_02_10
public import FourMomentOptionPricing.DomWork.JumpSub_02_11
public import FourMomentOptionPricing.DomWork.JumpSub_02_12
public import FourMomentOptionPricing.DomWork.JumpSub_02_13
public import FourMomentOptionPricing.DomWork.JumpSub_02_14
public import FourMomentOptionPricing.DomWork.JumpSub_02_15
public import FourMomentOptionPricing.DomWork.JumpSub_02_16
public import FourMomentOptionPricing.DomWork.JumpSub_02_17
public import FourMomentOptionPricing.DomWork.JumpSub_02_18
public import FourMomentOptionPricing.DomWork.JumpSub_02_19
public import FourMomentOptionPricing.DomWork.JumpSub_02_20

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_02`)

Covers `t ∈ [0.417812, 0.437500]` (`410` Accept leaves across `21` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_02

open FourMomentOptionPricing.JumpCore

def tLo : Int := 1881660219310735
def tHi : Int := 1970324836974591

def tree : JumpTree :=
  (.splitT 1911215091865353
    (.splitV 3495622342606848
      (.splitX 1351079888211148
        (.splitV 1258528496943104
          (.splitV 476147391880627
            (.splitV 292873844284327
              (.splitV 229694278203481
                (.splitV 204919131649150
                  (.splitV 192531558371984
                    (.splitV 186337771733401
                      FourMomentOptionPricing.JumpSub_02_00.subTree
                      FourMomentOptionPricing.JumpSub_02_01.subTree)
                    FourMomentOptionPricing.JumpSub_02_02.subTree)
                  FourMomentOptionPricing.JumpSub_02_03.subTree)
                FourMomentOptionPricing.JumpSub_02_04.subTree)
              FourMomentOptionPricing.JumpSub_02_05.subTree)
            FourMomentOptionPricing.JumpSub_02_06.subTree)
          .exclude)
        .exclude)
      .exclude)
    (.splitT 1940769964419972
      (.splitV 3646255435612160
        (.splitX 1351079888211148
          (.splitV 1312748164087808
            (.splitV 486295882878608
              (.splitV 295978509822851
                (.splitV 230908527910760
                  (.splitV 205526256502789
                    (.splitV 192835120798804
                      (.splitV 186489552946811
                        FourMomentOptionPricing.JumpSub_02_07.subTree
                        FourMomentOptionPricing.JumpSub_02_08.subTree)
                      FourMomentOptionPricing.JumpSub_02_09.subTree)
                    FourMomentOptionPricing.JumpSub_02_10.subTree)
                  FourMomentOptionPricing.JumpSub_02_11.subTree)
                FourMomentOptionPricing.JumpSub_02_12.subTree)
              FourMomentOptionPricing.JumpSub_02_13.subTree)
            .exclude)
          .exclude)
        .exclude)
      (.splitV 3800255782977536
        (.splitX 1351079888211148
          (.splitV 1368136062337024
            (.splitV 496448871910618
              (.splitV 299052300077772
                (.splitV 232104444351635
                  (.splitV 206124214723227
                    (.splitV 193134099909023
                      (.splitV 186639042501921
                        FourMomentOptionPricing.JumpSub_02_14.subTree
                        FourMomentOptionPricing.JumpSub_02_15.subTree)
                      FourMomentOptionPricing.JumpSub_02_16.subTree)
                    FourMomentOptionPricing.JumpSub_02_17.subTree)
                  FourMomentOptionPricing.JumpSub_02_18.subTree)
                FourMomentOptionPricing.JumpSub_02_19.subTree)
              FourMomentOptionPricing.JumpSub_02_20.subTree)
            .exclude)
          .exclude)
        .exclude)))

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
                      FourMomentOptionPricing.JumpSub_02_00.subOk
                      FourMomentOptionPricing.JumpSub_02_01.subOk)
                    FourMomentOptionPricing.JumpSub_02_02.subOk)
                  FourMomentOptionPricing.JumpSub_02_03.subOk)
                FourMomentOptionPricing.JumpSub_02_04.subOk)
              FourMomentOptionPricing.JumpSub_02_05.subOk)
            FourMomentOptionPricing.JumpSub_02_06.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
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
                        FourMomentOptionPricing.JumpSub_02_07.subOk
                        FourMomentOptionPricing.JumpSub_02_08.subOk)
                      FourMomentOptionPricing.JumpSub_02_09.subOk)
                    FourMomentOptionPricing.JumpSub_02_10.subOk)
                  FourMomentOptionPricing.JumpSub_02_11.subOk)
                FourMomentOptionPricing.JumpSub_02_12.subOk)
              FourMomentOptionPricing.JumpSub_02_13.subOk)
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
                        FourMomentOptionPricing.JumpSub_02_14.subOk
                        FourMomentOptionPricing.JumpSub_02_15.subOk)
                      FourMomentOptionPricing.JumpSub_02_16.subOk)
                    FourMomentOptionPricing.JumpSub_02_17.subOk)
                  FourMomentOptionPricing.JumpSub_02_18.subOk)
                FourMomentOptionPricing.JumpSub_02_19.subOk)
              FourMomentOptionPricing.JumpSub_02_20.subOk)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))))

end FourMomentOptionPricing.JumpShard_02
