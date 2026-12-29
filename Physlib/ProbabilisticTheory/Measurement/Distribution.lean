/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Measurement.Basic
public import Physlib.ProbabilisticTheory.Classical.NormalState

/-!
# Outcome distributions

In a normal state a measurement has a probability distribution of outcomes.

## i. Overview

The probability of an event is the expectation value of its effect.

A channel `Φ` evolves a state `ω` to `ω ∘ Φ` in the Schrödinger picture and the effect `E s` of an
event `s` to `Φ (E s)` in the Heisenberg picture. The event has the probability `ω (Φ (E s))` in
both pictures.

## ii. Key results

- `ProbabilisticTheory.Measurement.distribution` : the distribution of outcomes.
- `ProbabilisticTheory.Measurement.measureReal_distribution` : the probability of an event is the
  expectation value of its effect.
- `ProbabilisticTheory.Measurement.distribution_comap` : the Schrödinger and the Heisenberg picture
  give the same distribution of outcomes.

## iii. Table of contents

- A. The distribution of outcomes
- B. The Schrödinger and the Heisenberg picture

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

/-- The probability of an event is the expectation value of its effect. -/
lemma measureReal_distribution (s : Event X) :
    (M.distribution ω hω : Measure X).real s = ω (M.effect s) :=
  Classical.measureReal_distribution (ω.comap M.toChannel) (M.isNormal.comp hω) s

/-- The average of a function of the outcome is the expectation value of its observable. -/
lemma integral_distribution (f : Observables (measurable X)) :
    ∫ x, f x ∂(M.distribution ω hω : Measure X) = ω (M.toChannel f) :=
  DFunLike.congr_fun (ofDistribution_distribution (ω.comap M.toChannel) (M.isNormal.comp hω)) f

/-! ## B. The Schrödinger and the Heisenberg picture -/

/-- An event `s` with effect `E s` has the probability `(ω ∘ Φ) (E s) = ω (Φ (E s))`. It is the same
for the evolved state `ω ∘ Φ` and for the evolved effects `Φ (E s)`. -/
lemma distribution_comap {Q : ProbabilisticTheory} {ω : Q.State} (hω : ω.IsNormal)
    {Φ : Channel P Q} (hΦ : Φ.IsNormal) :
    M.distribution (ω.comap Φ) (hΦ.comp hω) = (M.map Φ hΦ).distribution ω hω := rfl

end ProbabilisticTheory.Measurement
