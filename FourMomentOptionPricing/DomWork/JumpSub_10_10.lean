/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_10_10

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.accept (-23557932996767) 2015801215488306 1864771720708096 2093470139285504 1 1935140464885760 2093470139285504 1)
    .exclude)

private theorem a_0 : checkJumpAccept 2295428435075399 2324983307630018 900719925474098 1125899906842623 397927802756404 698044644526839 (-23557932996767) 2015801215488306 1864771720708096 2093470139285504 1 1935140464885760 2093470139285504 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2295428435075399 2324983307630018 1125899906842623 1351079888211148 397927802756404 698044644526839 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2295428435075399 2324983307630018 900719925474098 1351079888211148 397927802756404 698044644526839 = true :=
  (chk_splitX (by decide)
    a_0
    e_0)

end FourMomentOptionPricing.JumpSub_10_10
