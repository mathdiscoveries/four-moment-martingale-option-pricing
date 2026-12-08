/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_09_03

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.accept (-106534471478487) 1895432227743718 1688849860263936 1864771720708096 1 1811995162574848 1952732650930176 1)
    .exclude)

private theorem a_0 : checkJumpAccept 2177208944856924 2206763817411543 900719925474098 1125899906842623 344513908276993 604537762768992 (-106534471478487) 1895432227743718 1688849860263936 1864771720708096 1 1811995162574848 1952732650930176 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2177208944856924 2206763817411543 1125899906842623 1351079888211148 344513908276993 604537762768992 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2177208944856924 2206763817411543 900719925474098 1351079888211148 344513908276993 604537762768992 = true :=
  (chk_splitX (by decide)
    a_0
    e_0)

end FourMomentOptionPricing.JumpSub_09_03
