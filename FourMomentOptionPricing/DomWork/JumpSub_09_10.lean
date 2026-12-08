/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_09_10

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.splitV 1340510832689152
      (.splitX 1013309916158360
        (.splitV 1085836451905536
          (.accept 127645287679966 2594682257340678 2445313860173824 2480498232262656 1 2498090418307072 2515682604351488 1)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

private theorem a_0 : checkJumpAccept 2206763817411543 2236318689966161 900719925474098 1013309916158360 627028213507998 1085836451905536 127645287679966 2594682257340678 2445313860173824 2480498232262656 1 2498090418307072 2515682604351488 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2206763817411543 2236318689966161 900719925474098 1013309916158360 1085836451905536 1340510832689152 = true := by decide +kernel
private theorem e_1 : checkJumpExclude 2206763817411543 2236318689966161 1013309916158360 1125899906842623 627028213507998 1340510832689152 = true := by decide +kernel
private theorem e_2 : checkJumpExclude 2206763817411543 2236318689966161 900719925474098 1125899906842623 1340510832689152 1930261382037504 = true := by decide +kernel
private theorem e_3 : checkJumpExclude 2206763817411543 2236318689966161 1125899906842623 1351079888211148 627028213507998 1930261382037504 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2206763817411543 2236318689966161 900719925474098 1351079888211148 627028213507998 1930261382037504 = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          a_0
          e_0)
        e_1)
      e_2)
    e_3)

end FourMomentOptionPricing.JumpSub_09_10
