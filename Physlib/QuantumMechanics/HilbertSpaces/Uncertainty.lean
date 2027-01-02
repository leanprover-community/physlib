/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Physlib.ProbabilisticTheory.CStarAlgebra.Uncertainty
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState
public import Physlib.QuantumMechanics.Operators.Uncertainty
/-!
# Uncertainty relations in vector states

The uncertainty matrix and the bounds for restricted observables in a vector state.

## i. Overview

For bounded self-adjoint observables, the uncertainty matrix of a ray is the Gram matrix
of the fluctuation vectors of a unit representative. For two observables these fluctuations
give the Robertson and Robertson–Schrödinger bounds on any domains containing that vector.

## ii. Key results

- `QuantumMechanics.gram_centered_vectorState_mk` identifies the uncertainty matrix.
- `QuantumMechanics.centeredCommutatorExpectation_vectorState_mk` and
  `QuantumMechanics.rawCommutatorExpectation_vectorState_mk` give the commutator expectations.
- `QuantumMechanics.robertson_vectorState_mk` and
  `QuantumMechanics.robertson_schrodinger_vectorState_mk` give the two bounds.

## iii. Table of contents

- A. The uncertainty matrix
- B. Commutator expectations
- C. Uncertainty bounds for two observables

## iv. References

* None.
-/

@[expose] public section

open ProbabilisticTheory Projectivization InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace LinearAlgebra.Projectivization QuantumMechanics

namespace QuantumMechanics

noncomputable section

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (v : H) (hv : v ≠ 0) (hn : ‖v‖ = 1)
variable (a b : selfAdjoint 𝓑(H))
variable {D E : Submodule ℂ H} (hD : v ∈ D) (hE : v ∈ E)

local notation "ω" => vectorState (mk ℂ v hv)
include hn

/-!
## A. The uncertainty matrix

Each observable can be restricted to its own domain containing the unit vector `v`.
For fluctuation vectors `δa` and `δb`, the real part of `⟪δa, δb⟫` gives the covariance.
Its imaginary part gives half the mean of the commutator observable `-i ⁅a, b⁆`.
-/

/-- The uncertainty matrix of a family of bounded observables is the Gram matrix of their
fluctuation vectors on a unit representative of the ray. -/
lemma gram_centered_vectorState_mk {ι : Type*} (A : ι → selfAdjoint 𝓑(H))
    (S : ι → Submodule ℂ H) (hS : ∀ i, v ∈ S i) :
    Matrix.gram ℂ (fun i ↦ LinearPMap.centered ((A i).val.toLinearMap.toPMap (S i)) ⟨v, hS i⟩) =
      ((ω).covarianceMatrix A).map Complex.ofReal +
        Complex.I • ((ω).commutatorMatrix A).map Complex.ofReal := by
  rw [(ω).covarianceMatrix_add_commutatorMatrix]
  ext i j
  rw [Matrix.gram_apply, ← centered_vectorState_mk_apply v hv hn (A i) (hS i),
    ← centered_vectorState_mk_apply v hv hn (A j) (hS j)]
  exact (extend_vectorState_mk_centered_mul v hv hn (A i) (A j)).symm

/-!
## B. Commutator expectations

The centered commutator uses only the two fluctuation vectors. To form the raw commutator
on `v`, the domain of `a` must also contain `b v` and the domain of `b` must contain `a v`.
-/

/-- The centered commutator expectation is `i` times the ray-state mean of `-i ⁅a, b⁆`. -/
lemma centeredCommutatorExpectation_vectorState_mk :
    LinearPMap.centeredCommutatorExpectation (a.val.toLinearMap.toPMap D)
      (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE =
      Complex.I * (ω (commutatorObservable a b) : ℂ) := by
  rw [LinearPMap.centeredCommutatorExpectation,
    ← centered_vectorState_mk_apply v hv hn a hD, ← centered_vectorState_mk_apply v hv hn b hE,
    ← extend_vectorState_mk_centered_mul v hv hn a b,
    ← extend_vectorState_mk_centered_mul v hv hn b a, ← map_sub, ← Ring.lie_def,
    State.extend_lie_eq_mul_commutatorObservable, State.commutatorObservable_centered]

/-- When both products act on the unit vector, the raw commutator expectation is `i` times
the ray-state mean of `-i ⁅a, b⁆`. -/
lemma rawCommutatorExpectation_vectorState_mk
    (hBA : a.val v ∈ E) (hAB : b.val v ∈ D) :
    LinearPMap.rawCommutatorExpectation (a.val.toLinearMap.toPMap D)
      (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE hBA hAB =
      Complex.I * (ω (commutatorObservable a b) : ℂ) := by
  have h := (ω).extend_lie_eq_mul_commutatorObservable a b
  rw [extend_vectorState_mk, hn, Ring.lie_def] at h
  simpa [LinearPMap.rawCommutatorExpectation, LinearMap.toPMap_apply] using h

/-!
## C. Uncertainty bounds for two observables

The centered bounds in `QuantumMechanics.Operators.Uncertainty` use the commutator expectation
`i c`, where `c = ω (-i ⁅a, b⁆)`. Using `(|c| / 2)² = (c / 2)² = c² / 4` and the ray-state
variances and covariance gives `State.robertson` and `State.robertson_schrodinger` for `ω`.
-/

/-- The Robertson bound relates the commutator expectation to the two operator variances. -/
lemma robertson_vectorState_mk :
    (|ω (commutatorObservable a b)| / 2) ^ 2 ≤
      LinearPMap.variance (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ *
        LinearPMap.variance (b.val.toLinearMap.toPMap E) ⟨v, hE⟩ :=
  LinearPMap.state_uncertainty_squared_of_centered_commutator
    (a.val.toLinearMap.toPMap D) (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE
    (centeredCommutatorExpectation_vectorState_mk v hv hn a b hD hE)

/-- The Robertson–Schrödinger bound includes the covariance of the restricted observables. -/
lemma robertson_schrodinger_vectorState_mk :
    (LinearPMap.covariance (a.val.toLinearMap.toPMap D)
      (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE) ^ 2 + (ω (commutatorObservable a b) / 2) ^ 2 ≤
      LinearPMap.variance (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ *
        LinearPMap.variance (b.val.toLinearMap.toPMap E) ⟨v, hE⟩ :=
  LinearPMap.state_uncertainty_squared_with_covariance_of_centered_commutator
    (a.val.toLinearMap.toPMap D) (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE
    (centeredCommutatorExpectation_vectorState_mk v hv hn a b hD hE)

end
end QuantumMechanics
