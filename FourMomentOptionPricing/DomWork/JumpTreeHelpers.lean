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

lemma chk_splitT {tm t0 t1 x0 x1 v0 v1 : Int} {lo hi : JumpTree}
    (hm : decide (t0 ≤ tm ∧ tm ≤ t1) = true)
    (hlo : checkJumpTree lo t0 tm x0 x1 v0 v1 = true)
    (hhi : checkJumpTree hi tm t1 x0 x1 v0 v1 = true) :
    checkJumpTree (.splitT tm lo hi) t0 t1 x0 x1 v0 v1 = true := by
  simp only [checkJumpTree, hm, hlo, hhi, Bool.and_self]

lemma chk_splitX {xm t0 t1 x0 x1 v0 v1 : Int} {lo hi : JumpTree}
    (hm : decide (x0 ≤ xm ∧ xm ≤ x1) = true)
    (hlo : checkJumpTree lo t0 t1 x0 xm v0 v1 = true)
    (hhi : checkJumpTree hi t0 t1 xm x1 v0 v1 = true) :
    checkJumpTree (.splitX xm lo hi) t0 t1 x0 x1 v0 v1 = true := by
  simp only [checkJumpTree, hm, hlo, hhi, Bool.and_self]

lemma chk_splitV {vm t0 t1 x0 x1 v0 v1 : Int} {lo hi : JumpTree}
    (hm : decide (v0 ≤ vm ∧ vm ≤ v1) = true)
    (hlo : checkJumpTree lo t0 t1 x0 x1 v0 vm = true)
    (hhi : checkJumpTree hi t0 t1 x0 x1 vm v1 = true) :
    checkJumpTree (.splitV vm lo hi) t0 t1 x0 x1 v0 v1 = true := by
  simp only [checkJumpTree, hm, hlo, hhi, Bool.and_self]

end FourMomentOptionPricing.JumpCore
