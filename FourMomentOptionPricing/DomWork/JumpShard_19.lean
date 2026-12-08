/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers
public import FourMomentOptionPricing.DomWork.JumpSub_19_00
public import FourMomentOptionPricing.DomWork.JumpSub_19_01
public import FourMomentOptionPricing.DomWork.JumpSub_19_02
public import FourMomentOptionPricing.DomWork.JumpSub_19_03
public import FourMomentOptionPricing.DomWork.JumpSub_19_04
public import FourMomentOptionPricing.DomWork.JumpSub_19_05
public import FourMomentOptionPricing.DomWork.JumpSub_19_06
public import FourMomentOptionPricing.DomWork.JumpSub_19_07
public import FourMomentOptionPricing.DomWork.JumpSub_19_08

@[expose] public section

/-!
# Verified Pure-Kernel Jump-MS Overlap Shard (`JumpShard_19`)

Covers `t ∈ [0.614688, 0.621250]` (`274` Accept leaves across `9` bounded sub-shards).
-/

namespace FourMomentOptionPricing.JumpShard_19

open FourMomentOptionPricing.JumpCore

def tLo : Int := 2768306395949302
def tHi : Int := 2797861268503921

def tree : JumpTree :=
  (.splitX 1351079888211148
    (.splitV 3714562595487744
      (.splitX 900719925474098
        (.splitV 1650985428582400
          (.splitV 545357767376894
            (.splitV 313437268871598
              (.splitV 237621208421651
                (.splitV 206896185146374
                  FourMomentOptionPricing.JumpSub_19_00.subTree
                  (.splitV 222258696784012
                    FourMomentOptionPricing.JumpSub_19_01.subTree
                    FourMomentOptionPricing.JumpSub_19_02.subTree))
                (.splitV 272909037215060
                  (.splitV 255265122818355
                    (.splitV 246443165620003
                      FourMomentOptionPricing.JumpSub_19_03.subTree
                      FourMomentOptionPricing.JumpSub_19_04.subTree)
                    FourMomentOptionPricing.JumpSub_19_05.subTree)
                  FourMomentOptionPricing.JumpSub_19_06.subTree))
              FourMomentOptionPricing.JumpSub_19_07.subTree)
            FourMomentOptionPricing.JumpSub_19_08.subTree)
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
                  FourMomentOptionPricing.JumpSub_19_00.subOk
                  (chk_splitV (by decide)
                    FourMomentOptionPricing.JumpSub_19_01.subOk
                    FourMomentOptionPricing.JumpSub_19_02.subOk))
                (chk_splitV (by decide)
                  (chk_splitV (by decide)
                    (chk_splitV (by decide)
                      FourMomentOptionPricing.JumpSub_19_03.subOk
                      FourMomentOptionPricing.JumpSub_19_04.subOk)
                    FourMomentOptionPricing.JumpSub_19_05.subOk)
                  FourMomentOptionPricing.JumpSub_19_06.subOk))
              FourMomentOptionPricing.JumpSub_19_07.subOk)
            FourMomentOptionPricing.JumpSub_19_08.subOk)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel))

end FourMomentOptionPricing.JumpShard_19
