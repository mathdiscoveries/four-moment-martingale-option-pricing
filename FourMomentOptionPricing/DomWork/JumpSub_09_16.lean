/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_09_16

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.splitV 1389576539078656
      (.splitX 1013309916158360
        (.splitV 1125556309458944
          (.accept 269284431746909 2427023414205262 2550866976440320 2550866976440320 1 2550866976440320 2550866976440320 1)
          .exclude)
        .exclude)
      .exclude)
    .exclude)

private theorem a_0 : checkJumpAccept 2236318689966161 2265873562520780 900719925474098 1013309916158360 650137308086832 1125556309458944 269284431746909 2427023414205262 2550866976440320 2550866976440320 1 2550866976440320 2550866976440320 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2236318689966161 2265873562520780 900719925474098 1013309916158360 1125556309458944 1389576539078656 = true := by decide +kernel
private theorem e_1 : checkJumpExclude 2236318689966161 2265873562520780 1013309916158360 1125899906842623 650137308086832 1389576539078656 = true := by decide +kernel
private theorem e_2 : checkJumpExclude 2236318689966161 2265873562520780 900719925474098 1125899906842623 1389576539078656 2000905004122112 = true := by decide +kernel
private theorem e_3 : checkJumpExclude 2236318689966161 2265873562520780 1125899906842623 1351079888211148 650137308086832 2000905004122112 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2236318689966161 2265873562520780 900719925474098 1351079888211148 650137308086832 2000905004122112 = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      (chk_splitX (by decide)
        (chk_splitV (by decide)
          a_0
          e_0)
        e_1)
      e_2)
    e_3)

end FourMomentOptionPricing.JumpSub_09_16
