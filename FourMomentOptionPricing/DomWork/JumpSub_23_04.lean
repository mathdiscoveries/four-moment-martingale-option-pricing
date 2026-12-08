/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_23_04

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 788129934789835
    (.accept 525805795329676 2141379477937552 1724034232352768 2005509209063424 1 1671257674219520 1917548278841344 1)
    .exclude)

private theorem a_0 : checkJumpAccept 2886525886167777 2916080758722396 675539944105573 788129934789835 418480514629039 692693082230799 525805795329676 2141379477937552 1724034232352768 2005509209063424 1 1671257674219520 1917548278841344 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2886525886167777 2916080758722396 788129934789835 900719925474098 418480514629039 692693082230799 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2886525886167777 2916080758722396 675539944105573 900719925474098 418480514629039 692693082230799 = true :=
  (chk_splitX (by decide)
    a_0
    e_0)

end FourMomentOptionPricing.JumpSub_23_04
