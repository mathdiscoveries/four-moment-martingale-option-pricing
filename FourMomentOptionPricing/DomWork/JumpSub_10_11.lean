/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_10_11

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.splitV 1491693681508352
      (.splitX 1013309916158360
        (.splitV 1208294559449088
          (.accept 265610839474581 2507760441710875 2638827906662400 2638827906662400 1 2656420092706816 2638827906662400 1)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

private theorem a_0 : checkJumpAccept 2295428435075399 2324983307630018 900719925474098 1013309916158360 698044644526839 1208294559449088 265610839474581 2507760441710875 2638827906662400 2638827906662400 1 2656420092706816 2638827906662400 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2295428435075399 2324983307630018 900719925474098 1013309916158360 1208294559449088 1491693681508352 = true := by decide +kernel
private theorem e_1 : checkJumpExclude 2295428435075399 2324983307630018 1013309916158360 1125899906842623 698044644526839 1491693681508352 = true := by decide +kernel
private theorem e_2 : checkJumpExclude 2295428435075399 2324983307630018 900719925474098 1125899906842623 1491693681508352 2148033403813888 = true := by decide +kernel
private theorem e_3 : checkJumpExclude 2295428435075399 2324983307630018 1125899906842623 1351079888211148 698044644526839 2148033403813888 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2295428435075399 2324983307630018 900719925474098 1351079888211148 698044644526839 2148033403813888 = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          a_0
          e_0)
        e_1)
      e_2)
    e_3)

end FourMomentOptionPricing.JumpSub_10_11
