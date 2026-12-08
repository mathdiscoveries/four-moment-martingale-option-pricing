/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_11_00
public import FourMomentOptionPricing.DomWork.JumpSub_11_01
public import FourMomentOptionPricing.DomWork.JumpSub_11_02
public import FourMomentOptionPricing.DomWork.JumpSub_11_03
public import FourMomentOptionPricing.DomWork.JumpSub_11_04
public import FourMomentOptionPricing.DomWork.JumpSub_11_05
public import FourMomentOptionPricing.DomWork.JumpSub_11_06
public import FourMomentOptionPricing.DomWork.JumpSub_11_07
public import FourMomentOptionPricing.DomWork.JumpSub_11_08
public import FourMomentOptionPricing.DomWork.JumpSub_11_09

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_11`)

Covers `t ∈ [0.522812, 0.562187]` (`270` Accept leaves across `10` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_11

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2354538180184637
def tHi : Int := 2531867415512350

def tree : JumpTree :=
  (.splitT 2443202797848494
    (.splitT 2384093052739256
      (.splitX 1351079888211148
        (.splitV 2303476860190720
          (.splitX 900719925474098
            FourMomentOptionPricing.JumpSub_11_00.subTree
            (.splitV 243404386598912
              .exclude
              (.splitV 748783261164076
                (.splitV 426915835240594
                  (.splitV 322355683998435
                    (.splitV 280112098150565
                      FourMomentOptionPricing.JumpSub_11_01.subTree
                      FourMomentOptionPricing.JumpSub_11_02.subTree)
                    FourMomentOptionPricing.JumpSub_11_03.subTree)
                  FourMomentOptionPricing.JumpSub_11_04.subTree)
                FourMomentOptionPricing.JumpSub_11_05.subTree)))
          .exclude)
        .exclude)
      FourMomentOptionPricing.JumpSub_11_06.subTree)
    (.splitT 2472757670403113
      FourMomentOptionPricing.JumpSub_11_07.subTree
      (.splitT 2502312542957732
        FourMomentOptionPricing.JumpSub_11_08.subTree
        FourMomentOptionPricing.JumpSub_11_09.subTree)))

theorem ok : checkJumpTree tree tLo tHi X0_J X1_J V0_J V1_J = true :=
  (chk_splitT (by decide)
    (chk_splitT (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          (chk_splitX (by decide)
            FourMomentOptionPricing.JumpSub_11_00.subOk
            (chk_splitV (by decide)
              (by decide +kernel)
              (chk_splitV (by decide)
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_11_01.subOk
                      FourMomentOptionPricing.JumpSub_11_02.subOk)
                    FourMomentOptionPricing.JumpSub_11_03.subOk)
                  FourMomentOptionPricing.JumpSub_11_04.subOk)
                FourMomentOptionPricing.JumpSub_11_05.subOk)))
          (by decide +kernel))
        (by decide +kernel))
      FourMomentOptionPricing.JumpSub_11_06.subOk)
    (chk_splitT (by decide)
      FourMomentOptionPricing.JumpSub_11_07.subOk
      (chk_splitT (by decide)
        FourMomentOptionPricing.JumpSub_11_08.subOk
        FourMomentOptionPricing.JumpSub_11_09.subOk)))

end FourMomentOptionPricing.JumpShard_11
