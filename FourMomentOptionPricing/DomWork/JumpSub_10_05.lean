/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_10_05

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.splitV 1439947915526144
      (.splitX 1013309916158360
        (.splitV 1166375678640128
          (.accept 267558850508549 2467182047943134 2586051348529152 2603643534573568 1 2586051348529152 2603643534573568 1)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

private theorem a_0 : checkJumpAccept 2265873562520780 2295428435075399 900719925474098 1013309916158360 673770474973470 1166375678640128 267558850508549 2467182047943134 2586051348529152 2603643534573568 1 2586051348529152 2603643534573568 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2265873562520780 2295428435075399 900719925474098 1013309916158360 1166375678640128 1439947915526144 = true := by decide +kernel
private theorem e_1 : checkJumpExclude 2265873562520780 2295428435075399 1013309916158360 1125899906842623 673770474973470 1439947915526144 = true := by decide +kernel
private theorem e_2 : checkJumpExclude 2265873562520780 2295428435075399 900719925474098 1125899906842623 1439947915526144 2073472771555328 = true := by decide +kernel
private theorem e_3 : checkJumpExclude 2265873562520780 2295428435075399 1125899906842623 1351079888211148 673770474973470 2073472771555328 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2265873562520780 2295428435075399 900719925474098 1351079888211148 673770474973470 2073472771555328 = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          a_0
          e_0)
        e_1)
      e_2)
    e_3)

end FourMomentOptionPricing.JumpSub_10_05
