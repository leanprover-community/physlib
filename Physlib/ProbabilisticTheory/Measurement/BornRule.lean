/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Measurement.Basic

/-!
# The Born rule

In a normal state the outcomes of a measurement have a probability distribution.

## i. Overview

Measure `M` in a normal state `ω`. The outcome then has a probability distribution `μ` on `X`.
The probability of an event `s` is the expectation value of its effect,
`μ(s) = ω(M.effect s)`. This is the Born rule. For a density operator `ρ` and a positive
operator-valued measure `E` it reads `μ(s) = tr(ρ E(s))`.

The average of a function `f` of the outcome is the expectation value of the observable it is sent
to, `∫ f dμ = ω(M f)`. Reading off the configuration of a classical system gives the distribution
of the configuration.

## ii. Key results

- `ProbabilisticTheory.Measurement.distribution` : the distribution `μ` of the outcomes.
- `ProbabilisticTheory.Measurement.measureReal_distribution` : the Born rule
  `μ(s) = ω(M.effect s)`.
- `ProbabilisticTheory.Measurement.integral_distribution` : the average `∫ f dμ = ω(M f)`.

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

/-- The probability distribution of the outcomes of `M` in the normal state `ω`. -/
noncomputable def distribution : ProbabilityMeasure X :=
  distributionEquiv ⟨ω.comap M.toChannel, M.isNormal.comp hω⟩

/-- The Born rule: the probability of an event is the expectation value of its effect. -/
lemma measureReal_distribution (s : Event X) :
    (M.distribution ω hω : Measure X).real s = ω (M.effect s) :=
  Classical.measureReal_distribution (ω.comap M.toChannel) (M.isNormal.comp hω) s

/-- The average of a function of the outcome is the expectation value of the observable it is
sent to. -/
lemma integral_distribution (f : Observables (measurable X)) :
    ∫ x, f x ∂(M.distribution ω hω : Measure X) = ω (M.toChannel f) :=
  DFunLike.congr_fun (ofDistribution_distribution (ω.comap M.toChannel) (M.isNormal.comp hω)) f

/-- Reading off the configuration of a classical system gives the distribution of the
configuration. -/
lemma distribution_outcome (ω : State (measurable X)) (hω : ω.IsNormal) :
    (outcome X).distribution ω hω = distributionEquiv ⟨ω, hω⟩ := rfl

end ProbabilisticTheory.Measurement
