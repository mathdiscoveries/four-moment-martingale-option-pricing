/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.JumpCore

@[expose] public section

/-!
# Structural Combinators for Per-Leaf Kernel-Verified `JumpTree` Shards

Allows each Accept/Exclude leaf of a `JumpTree` shard to be verified in its own
`private theorem` via `by decide +kernel`, freeing the kernel's WHNF cache after
every leaf (reducing peak RAM from >25 GB to <1 GB and avoiding single-theorem
`maxHeartbeats` limits) while preserving 100% pure-kernel verification (`[propext]` only).
-/

namespace FourMomentOptionPricing.JumpCore

open FourMomentOptionPricing.IntervalJet

lemma chk_splitT {tm t0 t1 x0 x1 v0 v1 : Int} {lo hi : JumpTree}
    (hm : (fastBle t0 tm && fastBle tm t1) = true)
    (hlo : checkJumpTree lo t0 tm x0 x1 v0 v1 = true)
    (hhi : checkJumpTree hi tm t1 x0 x1 v0 v1 = true) :
    checkJumpTree (.splitT tm lo hi) t0 t1 x0 x1 v0 v1 = true := by
  simp only [checkJumpTree, Bool.and_eq_true, and_assoc] at hm ⊢
  exact ⟨hm.1, hm.2, hlo, hhi⟩

lemma chk_splitX {xm t0 t1 x0 x1 v0 v1 : Int} {lo hi : JumpTree}
    (hm : (fastBle x0 xm && fastBle xm x1) = true)
    (hlo : checkJumpTree lo t0 t1 x0 xm v0 v1 = true)
    (hhi : checkJumpTree hi t0 t1 xm x1 v0 v1 = true) :
    checkJumpTree (.splitX xm lo hi) t0 t1 x0 x1 v0 v1 = true := by
  simp only [checkJumpTree, Bool.and_eq_true, and_assoc] at hm ⊢
  exact ⟨hm.1, hm.2, hlo, hhi⟩

lemma chk_splitV {vm t0 t1 x0 x1 v0 v1 : Int} {lo hi : JumpTree}
    (hm : (fastBle v0 vm && fastBle vm v1) = true)
    (hlo : checkJumpTree lo t0 t1 x0 x1 v0 vm = true)
    (hhi : checkJumpTree hi t0 t1 x0 x1 vm v1 = true) :
    checkJumpTree (.splitV vm lo hi) t0 t1 x0 x1 v0 v1 = true := by
  simp only [checkJumpTree, Bool.and_eq_true, and_assoc] at hm ⊢
  exact ⟨hm.1, hm.2, hlo, hhi⟩

end FourMomentOptionPricing.JumpCore
