/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_09_15

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 1125899906842623
    (.accept (-116996644817960) 1955111525736032 1811995162574848 1935140464885760 1 1882363906752512 2023101395107840 1)
    .exclude)

private theorem a_0 : checkJumpAccept 2236318689966161 2265873562520780 900719925474098 1125899906842623 370590598815713 650137308086832 (-116996644817960) 1955111525736032 1811995162574848 1935140464885760 1 1882363906752512 2023101395107840 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2236318689966161 2265873562520780 1125899906842623 1351079888211148 370590598815713 650137308086832 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2236318689966161 2265873562520780 900719925474098 1351079888211148 370590598815713 650137308086832 = true :=
  (chk_splitX (by decide)
    a_0
    e_0)

end FourMomentOptionPricing.JumpSub_09_15
