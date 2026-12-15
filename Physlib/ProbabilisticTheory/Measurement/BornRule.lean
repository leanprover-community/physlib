/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Measurement.Basic

/-!
# The Born rule

A measurement turns every normal state into a probability distribution of outcomes.

## i. Overview

In a normal state `ω` the outcome statistics of a measurement `M` are those of the classical
normal state `ω ∘ M`, which is a probability distribution on the outcomes. The probability of an
event is `ω` evaluated on its effect. This is the Born rule. More generally the average of a
function of the outcome is the expectation of the observable it is sent to.

## ii. Key results

- `ProbabilisticTheory.Measurement.distribution` : the outcome distribution in a normal state.
- `ProbabilisticTheory.Measurement.measureReal_distribution` : the Born rule.
- `ProbabilisticTheory.Measurement.integral_distribution` : the average of a function of the
  outcome is the expectation of its observable.

## iii. Table of contents

- A. Outcome distributions

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory ProbabilisticTheory.Classical

namespace ProbabilisticTheory.Measurement

variable {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X] (M : P.Measurement X)
  (ω : P.State) (hω : ω.IsNormal)

/-! ## A. Outcome distributions -/

/-- The outcome distribution of a measurement in a normal state. -/
noncomputable def distribution : ProbabilityMeasure X :=
  distributionEquiv ⟨ω.comap M.toChannel, M.isNormal.comp hω⟩

/-- The Born rule: the probability of an event is the expectation of its effect. -/
lemma measureReal_distribution (s : Event X) :
    (M.distribution ω hω : Measure X).real s = ω (M.effect s) :=
  Classical.measureReal_distribution (ω.comap M.toChannel) (M.isNormal.comp hω) s

/-- The average of a function of the outcome is the expectation of its observable. -/
lemma integral_distribution (f : Observables (measurable X)) :
    ∫ x, f x ∂(M.distribution ω hω : Measure X) = ω (M.toChannel f) :=
  DFunLike.congr_fun (ofDistribution_distribution (ω.comap M.toChannel) (M.isNormal.comp hω)) f

/-- Reading off the configuration of a classical system gives its distribution. -/
lemma distribution_outcome (ω : State (measurable X)) (hω : ω.IsNormal) :
    (outcome X).distribution ω hω = distributionEquiv ⟨ω, hω⟩ := rfl

end ProbabilisticTheory.Measurement
