/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_09_04

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.splitV 1292682076880896
      (.splitX 1013309916158360
        (.splitV 1047147386503168
          (.accept 131318414523484 2551746702758599 2392537302040576 2445313860173824 1 2462906046218240 2462906046218240 1)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

private theorem a_0 : checkJumpAccept 2177208944856924 2206763817411543 900719925474098 1013309916158360 604537762768992 1047147386503168 131318414523484 2551746702758599 2392537302040576 2445313860173824 1 2462906046218240 2462906046218240 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2177208944856924 2206763817411543 900719925474098 1013309916158360 1047147386503168 1292682076880896 = true := by decide +kernel
private theorem e_1 : checkJumpExclude 2177208944856924 2206763817411543 1013309916158360 1125899906842623 604537762768992 1292682076880896 = true := by decide +kernel
private theorem e_2 : checkJumpExclude 2177208944856924 2206763817411543 900719925474098 1125899906842623 1292682076880896 1861473185824768 = true := by decide +kernel
private theorem e_3 : checkJumpExclude 2177208944856924 2206763817411543 1125899906842623 1351079888211148 604537762768992 1861473185824768 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2177208944856924 2206763817411543 900719925474098 1351079888211148 604537762768992 1861473185824768 = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          a_0
          e_0)
        e_1)
      e_2)
    e_3)

end FourMomentOptionPricing.JumpSub_09_04
