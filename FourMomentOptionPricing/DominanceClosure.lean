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
2. `CertSV.lean` proves `sv_ms_compatible` via a kernel-verified fixed-point (`2^52`) Hermite
   weighted-Sobolev upper bound + Gaussian-bump Carr-Madan lower bound + 2nd-order Jet curvature
   tree (`36` Accept leaves, `60` Exclude leaves, worst-case corner ratio `0.642114 < 0.75`).
3. `CertJump.lean` proves `jump_ms_compatible` by combining `32` independently kernel-verified
   `t`-shards covering `[7/25, 7/10] × [1/10, 1/2] × [1/25, 1]` (`8,189` Accept leaves, `4,444`
   Exclude leaves, worst-case corner ratio `0.736065 < 0.75`).
-/

open MeasureTheory ProbabilityTheory

namespace FourMomentOptionPricing

/-- First-principles target theorem stated verbatim in `Challenge.lean`:
    there exists a universal, globally arbitrage-free moment-based option pricing operator
    `P (S K v m3 m4)` that recovers exact Black-Scholes at Gaussian moments and uniformly
    cuts worst-case pricing error by at least 25% (`≤ 3/4`) over Black-Scholes across all
    three distinct non-Gaussian market families (`svMeasure`, `jumpMeasure`, `multiScaleMeasure`). -/
theorem better_than_black_scholes_first_principles :
    ∃ P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      -- 1. Exact Black-Scholes correspondence at Gaussian moments (m3 = 0, m4 = 3 v^2)
      (∀ (S K v : ℝ) (hv : 0 < v), 0 < S → 0 < K →
        P S K v 0 (3 * v ^ 2) = bsCall S K ⟨v, hv.le⟩) ∧
      -- 2. Global static no-arbitrage for every Hamburger-realizable moment tuple
      (∀ (v m3 m4 : ℝ), 0 < v → m3 ^ 2 / v + v ^ 2 ≤ m4 →
        IsArbitrageFreeCall (fun S K => P S K v m3 m4)) ∧
      -- 3. Uniform >= 25% worst-case error reduction over Black-Scholes across all 3 families
      (∀ μ : Measure ℝ, InMarketClass μ →
        let v := logVar μ
        let m3 := logM3 μ
        let m4 := logM4 μ
        ∃ hv : 0 ≤ v,
          supPricingError (fun S K => P S K v m3 m4) μ ≤
            (3 / 4 : ℝ) * supPricingError (fun S K => bsCall S K ⟨v, hv⟩) μ) :=
  universal_of_cross_bounds CertSV.sv_ms_compatible CertJump.jump_ms_compatible

end FourMomentOptionPricing
