/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_11_04

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.accept (-32187197600323) 2078202909949350 1935140464885760 2163838883463168 1 2005509209063424 2163838883463168 1)
    .exclude)

private theorem a_0 : checkJumpAccept 2354538180184637 2384093052739256 900719925474098 1125899906842623 426915835240594 748783261164076 (-32187197600323) 2078202909949350 1935140464885760 2163838883463168 1 2005509209063424 2163838883463168 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2354538180184637 2384093052739256 1125899906842623 1351079888211148 426915835240594 748783261164076 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2354538180184637 2384093052739256 900719925474098 1351079888211148 426915835240594 748783261164076 = true :=
  (chk_splitX (by decide)
    a_0
    e_0)

end FourMomentOptionPricing.JumpSub_11_04
