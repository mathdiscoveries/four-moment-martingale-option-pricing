/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_11_05

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.splitV 1599720698937344
      (.splitX 1013309916158360
        (.splitV 1295774453334016
          (.accept 261001187888034 2590517887962076 2726788836884480 2726788836884480 1 2797157581062144 2761973208973312 1)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

private theorem a_0 : checkJumpAccept 2354538180184637 2384093052739256 900719925474098 1013309916158360 748783261164076 1295774453334016 261001187888034 2590517887962076 2726788836884480 2726788836884480 1 2797157581062144 2761973208973312 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2354538180184637 2384093052739256 900719925474098 1013309916158360 1295774453334016 1599720698937344 = true := by decide +kernel
private theorem e_1 : checkJumpExclude 2354538180184637 2384093052739256 1013309916158360 1125899906842623 748783261164076 1599720698937344 = true := by decide +kernel
private theorem e_2 : checkJumpExclude 2354538180184637 2384093052739256 900719925474098 1125899906842623 1599720698937344 2303476860190720 = true := by decide +kernel
private theorem e_3 : checkJumpExclude 2354538180184637 2384093052739256 1125899906842623 1351079888211148 748783261164076 2303476860190720 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2354538180184637 2384093052739256 900719925474098 1351079888211148 748783261164076 2303476860190720 = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          a_0
          e_0)
        e_1)
      e_2)
    e_3)

end FourMomentOptionPricing.JumpSub_11_05
