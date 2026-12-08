/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_10_16

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.accept (-27790322891160) 2046836165301551 1899956092796928 2128654511374336 1 1970324836974592 2128654511374336 1)
    .exclude)

private theorem a_0 : checkJumpAccept 2324983307630018 2354538180184637 900719925474098 1125899906842623 412235283181012 723076705414295 (-27790322891160) 2046836165301551 1899956092796928 2128654511374336 1 1970324836974592 2128654511374336 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2324983307630018 2354538180184637 1125899906842623 1351079888211148 412235283181012 723076705414295 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2324983307630018 2354538180184637 900719925474098 1351079888211148 412235283181012 723076705414295 = true :=
  (chk_splitX (by decide)
    a_0
    e_0)

end FourMomentOptionPricing.JumpSub_10_16
