/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_10_04

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.accept (-137157150569374) 1985284602942706 1847179534663680 1970324836974592 1 1899956092796928 2058285767196672 1)
    .exclude)

private theorem a_0 : checkJumpAccept 2265873562520780 2295428435075399 900719925474098 1125899906842623 384077437731472 673770474973470 (-137157150569374) 1985284602942706 1847179534663680 1970324836974592 1 1899956092796928 2058285767196672 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2265873562520780 2295428435075399 1125899906842623 1351079888211148 384077437731472 673770474973470 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2265873562520780 2295428435075399 900719925474098 1351079888211148 384077437731472 673770474973470 = true :=
  (chk_splitX (by decide)
    a_0
    e_0)

end FourMomentOptionPricing.JumpSub_10_04
