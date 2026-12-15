/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Measurement.Basic

/-!
# The Born rule

In a normal state `ω` the outcomes of a measurement `M` have a distribution `μ`.

## i. Overview

The Born rule `μ(s) = ω(M.effect s)` gives the probability of an event. For a density operator `ρ`
and a POVM `E` it reads `μ(s) = tr(ρ E(s))`.

## ii. Key results

- `ProbabilisticTheory.Measurement.distribution` : the distribution of outcomes.
- `ProbabilisticTheory.Measurement.measureReal_distribution` : the Born rule.
- `ProbabilisticTheory.Measurement.integral_distribution` : averages are expectation values.

## iii. Table of contents

- A. The distribution of outcomes

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory ProbabilisticTheory.Classical

namespace ProbabilisticTheory.Measurement

variable {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X] (M : P.Measurement X)
  (ω : P.State) (hω : ω.IsNormal)

/-! ## A. The distribution of outcomes -/

/-- The distribution of outcomes of `M` in the normal state `ω`. -/
noncomputable def distribution : ProbabilityMeasure X :=
  distributionEquiv ⟨ω.comap M.toChannel, M.isNormal.comp hω⟩

/-- The Born rule `μ(s) = ω(M.effect s)`. -/
lemma measureReal_distribution (s : Event X) :
    (M.distribution ω hω : Measure X).real s = ω (M.effect s) :=
  Classical.measureReal_distribution (ω.comap M.toChannel) (M.isNormal.comp hω) s

/-- The average of `f` over the outcomes is `ω(M f)`. -/
lemma integral_distribution (f : Observables (measurable X)) :
    ∫ x, f x ∂(M.distribution ω hω : Measure X) = ω (M.toChannel f) :=
  DFunLike.congr_fun (ofDistribution_distribution (ω.comap M.toChannel) (M.isNormal.comp hω)) f

/-- Reading off a classical configuration gives its distribution. -/
lemma distribution_outcome (ω : State (measurable X)) (hω : ω.IsNormal) :
    (outcome X).distribution ω hω = distributionEquiv ⟨ω, hω⟩ := rfl

end ProbabilisticTheory.Measurement
