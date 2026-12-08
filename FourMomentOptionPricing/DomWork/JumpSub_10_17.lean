/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_10_17

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.splitV 1544951275978752
      (.splitX 1013309916158360
        (.splitV 1251450390839296
          (.accept 263424811566822 2548924073812100 2674012278751232 2691604464795648 1 2726788836884480 2709196650840064 1)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

private theorem a_0 : checkJumpAccept 2324983307630018 2354538180184637 900719925474098 1013309916158360 723076705414295 1251450390839296 263424811566822 2548924073812100 2674012278751232 2691604464795648 1 2726788836884480 2709196650840064 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2324983307630018 2354538180184637 900719925474098 1013309916158360 1251450390839296 1544951275978752 = true := by decide +kernel
private theorem e_1 : checkJumpExclude 2324983307630018 2354538180184637 1013309916158360 1125899906842623 723076705414295 1544951275978752 = true := by decide +kernel
private theorem e_2 : checkJumpExclude 2324983307630018 2354538180184637 900719925474098 1125899906842623 1544951275978752 2224655620374528 = true := by decide +kernel
private theorem e_3 : checkJumpExclude 2324983307630018 2354538180184637 1125899906842623 1351079888211148 723076705414295 2224655620374528 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2324983307630018 2354538180184637 900719925474098 1351079888211148 723076705414295 2224655620374528 = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          a_0
          e_0)
        e_1)
      e_2)
    e_3)

end FourMomentOptionPricing.JumpSub_10_17
