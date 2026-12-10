/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FourMomentOptionPricing.DomWork.lemmas_03
public import FourMomentOptionPricing.DomWork.CertSV
public import FourMomentOptionPricing.DomWork.CertJump

@[expose] public section

/-!
# First-Principles Option Pricing Beyond Black-Scholes: Pure-Kernel Dominance Closure

Closes the exact target theorem `FourMomentOptionPricing.better_than_black_scholes_first_principles`
for the four-moment uniform dominance problem in 100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms
`{propext, Classical.choice, Quot.sound}` only):

1. `lemmas_03.lean` reduces `UniversalPricing` to the two pairwise moment-overlap compatibility
   bounds (`sv_ms_compatible` and `jump_ms_compatible`) via `MomentBands.surface`.
2. `CertSV.lean` proves `sv_ms_compatible` (`≤ 3/4` factor) via a kernel-verified fixed-point
   (`2^52`) Hermite weighted-Sobolev upper bound + Gaussian-bump Carr-Madan lower bound +
   2nd-order Jet curvature tree (`36` Accept leaves, `60` Exclude leaves; offline generator
   diagnostic observed max corner ratio near `0.642114`, not separately certified in Lean).
3. `CertJump.lean` proves `jump_ms_compatible` (`≤ 3/4` factor) by combining `16` separately
   kernel-checked `t`-shards covering `[7/25, 7/10] × [1/10, 1/2] × [1/25, 1]` (`1,112` Accept
   leaves, `862` Exclude leaves; offline generator diagnostic observed max corner ratio near
   `0.725559`, not separately certified in Lean).
-/

open MeasureTheory ProbabilityTheory

namespace FourMomentOptionPricing

/-- First-principles target theorem stated verbatim in `Challenge.lean`:
    there exists a moment-based option pricing operator `P (S K v m3 m4)` that recovers
    exact Black-Scholes at Gaussian moments (`S, K, v > 0`), satisfies the four weak
    one-maturity call-surface axioms `IsArbitrageFreeCall` over the Hamburger moment cone
    `0 < v, m3^2 / v + v^2 ≤ m4` (without by itself asserting high-strike `K → ∞` decay
    or a representing martingale measure), and uniformly cuts worst-case (all-strike sup)
    pricing error to at most `3/4` of the matched-variance Black-Scholes worst-case error
    across the three terminal-law benchmark families on their closed `InMarketClass`
    parameter boxes (`svMeasure` on `[1/25, 1] × [1/5, 4/5]`, `jumpMeasure` on
    `[1/25, 1] × [1/20, 1/5] × [-1/2, -1/10]`, and `multiScaleMeasure` on
    `[1/25, 1] × [1/5, 4/5] × [-1/2, -1/10]`). -/
theorem better_than_black_scholes_first_principles :
    ∃ P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      -- 1. Exact Black-Scholes correspondence at Gaussian moments (m3 = 0, m4 = 3 v^2)
      (∀ (S K v : ℝ) (hv : 0 < v), 0 < S → 0 < K →
        P S K v 0 (3 * v ^ 2) = bsCall S K ⟨v, hv.le⟩) ∧
      -- 2. Four weak one-maturity call-surface axioms IsArbitrageFreeCall on the Hamburger cone
      (∀ (v m3 m4 : ℝ), 0 < v → m3 ^ 2 / v + v ^ 2 ≤ m4 →
        IsArbitrageFreeCall (fun S K => P S K v m3 m4)) ∧
      -- 3. Uniform <= 3/4 worst-case error bound over Black-Scholes on the closed InMarketClass boxes
      (∀ μ : Measure ℝ, InMarketClass μ →
        let v := logVar μ
        let m3 := logM3 μ
        let m4 := logM4 μ
        ∃ hv : 0 ≤ v,
          supPricingError (fun S K => P S K v m3 m4) μ ≤
            (3 / 4 : ℝ) * supPricingError (fun S K => bsCall S K ⟨v, hv⟩) μ) :=
  universal_of_cross_bounds CertSV.sv_ms_compatible CertJump.jump_ms_compatible

end FourMomentOptionPricing
