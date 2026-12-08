/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpTreeHelpers

@[expose] public section

namespace FourMomentOptionPricing.JumpSub_23_05

open FourMomentOptionPricing.JumpCore

def subTree : JumpTree :=
  (.splitX 788129934789835
    (.splitV 1453142055059456
      (.accept 877546929314775 2679920712231172 2885118511284224 2885118511284224 1 2885118511284224 2867526325239808 1)
      .exclude)
    .exclude)

private theorem a_0 : checkJumpAccept 2886525886167777 2916080758722396 675539944105573 788129934789835 692693082230799 1453142055059456 877546929314775 2679920712231172 2885118511284224 2885118511284224 1 2885118511284224 2867526325239808 1 = true := by decide +kernel
private theorem e_0 : checkJumpExclude 2886525886167777 2916080758722396 675539944105573 788129934789835 1453142055059456 1897894508494848 = true := by decide +kernel
private theorem e_1 : checkJumpExclude 2886525886167777 2916080758722396 788129934789835 900719925474098 692693082230799 1897894508494848 = true := by decide +kernel

theorem subOk : checkJumpTree subTree 2886525886167777 2916080758722396 675539944105573 900719925474098 692693082230799 1897894508494848 = true :=
  (chk_splitX (by decide)
    (chk_splitV (by decide)
      a_0
      e_0)
    e_1)

end FourMomentOptionPricing.JumpSub_23_05
