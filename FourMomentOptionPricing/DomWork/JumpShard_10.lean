/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_10_00
public import FourMomentOptionPricing.DomWork.JumpSub_10_01
public import FourMomentOptionPricing.DomWork.JumpSub_10_02
public import FourMomentOptionPricing.DomWork.JumpSub_10_03
public import FourMomentOptionPricing.DomWork.JumpSub_10_04
public import FourMomentOptionPricing.DomWork.JumpSub_10_05
public import FourMomentOptionPricing.DomWork.JumpSub_10_06
public import FourMomentOptionPricing.DomWork.JumpSub_10_07
public import FourMomentOptionPricing.DomWork.JumpSub_10_08
public import FourMomentOptionPricing.DomWork.JumpSub_10_09
public import FourMomentOptionPricing.DomWork.JumpSub_10_10
public import FourMomentOptionPricing.DomWork.JumpSub_10_11
public import FourMomentOptionPricing.DomWork.JumpSub_10_12
public import FourMomentOptionPricing.DomWork.JumpSub_10_13
public import FourMomentOptionPricing.DomWork.JumpSub_10_14
public import FourMomentOptionPricing.DomWork.JumpSub_10_15
public import FourMomentOptionPricing.DomWork.JumpSub_10_16
public import FourMomentOptionPricing.DomWork.JumpSub_10_17

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_10`)

Covers `t ∈ [0.503125, 0.522812]` (`340` Accept leaves across `18` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_10

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2265873562520780
def tHi : Int := 2354538180184637

def tree : JumpTree :=
  (.splitT 2295428435075399
    (.splitX 1351079888211148
      (.splitV 2073472771555328
        (.splitX 900719925474098
          FourMomentOptionPricing.JumpSub_10_00.subTree
          (.splitV 218940252880896
            .exclude
            (.splitV 673770474973470
              (.splitV 384077437731472
                (.splitV 289982777665803
                  (.splitV 251970043206043
                    FourMomentOptionPricing.JumpSub_10_01.subTree
                    FourMomentOptionPricing.JumpSub_10_02.subTree)
                  FourMomentOptionPricing.JumpSub_10_03.subTree)
                FourMomentOptionPricing.JumpSub_10_04.subTree)
              FourMomentOptionPricing.JumpSub_10_05.subTree)))
        .exclude)
      .exclude)
    (.splitT 2324983307630018
      (.splitX 1351079888211148
        (.splitV 2148033403813888
          (.splitX 900719925474098
            FourMomentOptionPricing.JumpSub_10_06.subTree
            (.splitV 226842992705536
              .exclude
              (.splitV 698044644526839
                (.splitV 397927802756404
                  (.splitV 300444892880542
                    (.splitV 261062863395229
                      FourMomentOptionPricing.JumpSub_10_07.subTree
                      FourMomentOptionPricing.JumpSub_10_08.subTree)
                    FourMomentOptionPricing.JumpSub_10_09.subTree)
                  FourMomentOptionPricing.JumpSub_10_10.subTree)
                FourMomentOptionPricing.JumpSub_10_11.subTree)))
          .exclude)
        .exclude)
      (.splitX 1351079888211148
        (.splitV 2224655620374528
          (.splitX 900719925474098
            FourMomentOptionPricing.JumpSub_10_12.subTree
            (.splitV 235020610437120
              .exclude
              (.splitV 723076705414295
                (.splitV 412235283181012
                  (.splitV 311261606846910
                    (.splitV 270467914634619
                      FourMomentOptionPricing.JumpSub_10_13.subTree
                      FourMomentOptionPricing.JumpSub_10_14.subTree)
                    FourMomentOptionPricing.JumpSub_10_15.subTree)
                  FourMomentOptionPricing.JumpSub_10_16.subTree)
                FourMomentOptionPricing.JumpSub_10_17.subTree)))
          .exclude)
        .exclude)))

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitT (by decide)
    (chk_splitX (by decide)
      (chk_splitV (by decide)
        (chk_splitX (by decide)
          FourMomentOptionPricing.JumpSub_10_00.subOk
          (chk_splitV (by decide)
            (by decide +kernel)
            (chk_splitV (by decide)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_10_01.subOk
                    FourMomentOptionPricing.JumpSub_10_02.subOk)
                  FourMomentOptionPricing.JumpSub_10_03.subOk)
                FourMomentOptionPricing.JumpSub_10_04.subOk)
              FourMomentOptionPricing.JumpSub_10_05.subOk)))
        (by decide +kernel))
      (by decide +kernel))
    (chk_splitT (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitX (by decide)
            FourMomentOptionPricing.JumpSub_10_06.subOk
            (chk_splitV (by decide)
              (by decide +kernel)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_10_07.subOk
                      FourMomentOptionPricing.JumpSub_10_08.subOk)
                    FourMomentOptionPricing.JumpSub_10_09.subOk)
                  FourMomentOptionPricing.JumpSub_10_10.subOk)
                FourMomentOptionPricing.JumpSub_10_11.subOk)))
          (by decide +kernel))
        (by decide +kernel))
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitX (by decide)
            FourMomentOptionPricing.JumpSub_10_12.subOk
            (chk_splitV (by decide)
              (by decide +kernel)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_10_13.subOk
                      FourMomentOptionPricing.JumpSub_10_14.subOk)
                    FourMomentOptionPricing.JumpSub_10_15.subOk)
                  FourMomentOptionPricing.JumpSub_10_16.subOk)
                FourMomentOptionPricing.JumpSub_10_17.subOk)))
          (by decide +kernel))
        (by decide +kernel))))

end FourMomentOptionPricing.JumpShard_10
