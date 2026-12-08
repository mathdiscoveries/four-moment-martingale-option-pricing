/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_09_09

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.accept (-111680500558912) 1925096080886542 1706442046308352 1899956092796928 1 1847179534663680 1987917023019008 1)
    .exclude)

private theorem a_0 : checkJumpAccept 2206763817411543 2236318689966161 900719925474098 1125899906842623 357373678894543 627028213507998 (-111680500558912) 1925096080886542 1706442046308352 1899956092796928 1 1847179534663680 1987917023019008 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2206763817411543 2236318689966161 1125899906842623 1351079888211148 357373678894543 627028213507998 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2206763817411543 2236318689966161 900719925474098 1351079888211148 357373678894543 627028213507998 = true :=
  (chk_splitX (by decide)
    a_0
    e_0)

end FourMomentOptionPricing.JumpSub_09_09
