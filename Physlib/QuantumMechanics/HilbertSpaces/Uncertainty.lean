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

The agreement of the algebraic and Hilbert-space descriptions of fluctuations.

## i. Overview

Bounded self-adjoint observables can act as symmetric partial operators on domains containing
a unit state vector. Their expectation values, variances and covariances agree with those in the
vector state of the corresponding ray. This allows the uncertainty bounds to be transferred
between operator calculations and the C⋆-algebra of observables.

## ii. Key results

- `QuantumMechanics.vectorState_mk_apply_eq_expectedValue` : expectation on a unit representative.
- `QuantumMechanics.centered_vectorState_mk_apply` : the centered vector of a restricted observable.
- `QuantumMechanics.extend_vectorState_mk_centered_mul` : the expected centered product as an
  inner product.
- `QuantumMechanics.covariance_vectorState_mk` and `QuantumMechanics.variance_vectorState_mk` :
  equality of the algebraic and operator fluctuations.
- `QuantumMechanics.gram_centered_vectorState_mk` : the uncertainty matrix as a Gram matrix.
- `QuantumMechanics.centeredCommutatorExpectation_vectorState_mk` and
  `QuantumMechanics.rawCommutatorExpectation_vectorState_mk` : the commutator terms.
- `QuantumMechanics.robertson_vectorState_mk` and
  `QuantumMechanics.robertson_schrodinger_vectorState_mk` : the operator uncertainty bounds.

## iii. Table of contents

- A. Expectation values and centered products
- B. Covariance, variance and the uncertainty matrix
- C. Commutator expectations and uncertainty bounds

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
## A. Expectation values and centered products

The ray state divides the vector functional by the squared norm, so a unit representative
is needed for agreement with the unnormalized operator expectation.
-/

/-- The expectation in the vector state equals the expectation of the restricted observable
on the unit vector. -/
lemma vectorState_mk_apply_eq_expectedValue :
    ω a = LinearPMap.expectedValue (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ := by
  have h := (ω).extend_apply a
  rw [extend_vectorState_mk, hn] at h
  simpa [LinearPMap.expectedValue_eq_re_inner, LinearMap.toPMap_apply] using
    (congrArg Complex.re h).symm

/-- The centered observable applied to a unit vector is the centered vector of the restricted
operator. -/
lemma centered_vectorState_mk_apply :
    ((ω).centered a : 𝓑(H)) v = LinearPMap.centered (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ := by
  rw [State.coe_centered, LinearPMap.centered_eq,
    vectorState_mk_apply_eq_expectedValue v hv hn a hD]
  simp [LinearMap.toPMap_apply]

/-- The vector-state expectation of a product of centered observables is the inner product
of their centered vectors. -/
lemma extend_vectorState_mk_centered_mul :
    (ω).extend (((ω).centered a : 𝓑(H)) * (ω).centered b) =
      ⟪LinearPMap.centered (a.val.toLinearMap.toPMap D) ⟨v, hD⟩,
        LinearPMap.centered (b.val.toLinearMap.toPMap E) ⟨v, hE⟩⟫_ℂ := by
  rw [← centered_vectorState_mk_apply v hv hn a hD,
    ← centered_vectorState_mk_apply v hv hn b hE, extend_vectorState_mk, hn]
  simp only [Complex.ofReal_one, one_pow, div_one, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ((ω).centered a).2) v _ |>.symm

/-! ## B. Covariance, variance and the uncertainty matrix -/

/-- The vector-state covariance equals the covariance of the restricted operators. -/
lemma covariance_vectorState_mk :
    (ω).covariance a b = LinearPMap.covariance (a.val.toLinearMap.toPMap D)
      (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE := by
  exact congrArg Complex.re (extend_vectorState_mk_centered_mul v hv hn a b hD hE)

/-- The vector-state variance equals the variance of the restricted operator. -/
lemma variance_vectorState_mk :
    (ω).variance a = LinearPMap.variance (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ := by
  rw [State.variance_eq_covariance, covariance_vectorState_mk v hv hn a a hD hD,
    LinearPMap.covariance_self_eq_variance]

/-- The vector-state uncertainty matrix is the Gram matrix of the centered vectors of
a family of bounded observables restricted to domains containing the unit vector. -/
lemma gram_centered_vectorState_mk {ι : Type*} (A : ι → selfAdjoint 𝓑(H))
    (S : ι → Submodule ℂ H) (hS : ∀ i, v ∈ S i) :
    Matrix.gram ℂ (fun i ↦ LinearPMap.centered ((A i).val.toLinearMap.toPMap (S i)) ⟨v, hS i⟩) =
      ((ω).covarianceMatrix A).map Complex.ofReal +
        Complex.I • ((ω).commutatorMatrix A).map Complex.ofReal := by
  rw [(ω).covarianceMatrix_add_commutatorMatrix]
  ext i j
  exact (extend_vectorState_mk_centered_mul v hv hn (A i) (A j) (hS i) (hS j)).symm

/-!
## C. Commutator expectations and uncertainty bounds

The centered commutator expectation only requires the state vector to lie in both operator domains.
The raw commutator expectation also requires each operator's image of the state vector to lie in
the other operator's domain.
-/

/-- The scalar centered commutator expectation of the restricted operators equals `i` times
the vector-state expectation of the observable `-i ⁅a, b⁆`. -/
lemma centeredCommutatorExpectation_vectorState_mk :
    LinearPMap.centeredCommutatorExpectation (a.val.toLinearMap.toPMap D)
      (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE =
      Complex.I * (ω (commutatorObservable a b) : ℂ) := by
  rw [LinearPMap.centeredCommutatorExpectation,
    ← extend_vectorState_mk_centered_mul v hv hn a b hD hE,
    ← extend_vectorState_mk_centered_mul v hv hn b a hE hD, ← map_sub, ← Ring.lie_def,
    State.extend_lie_eq_mul_commutatorObservable, State.commutatorObservable_centered]

/-- The raw commutator expectation equals `i` times the vector-state expectation of the observable
`-i ⁅a, b⁆` when both operator products are defined on the state vector. -/
lemma rawCommutatorExpectation_vectorState_mk
    (hBA : a.val v ∈ E) (hAB : b.val v ∈ D) :
    LinearPMap.rawCommutatorExpectation (a.val.toLinearMap.toPMap D)
      (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE hBA hAB =
      Complex.I * (ω (commutatorObservable a b) : ℂ) := by
  have h := (ω).extend_lie_eq_mul_commutatorObservable a b
  rw [extend_vectorState_mk, hn, Ring.lie_def] at h
  simpa [LinearPMap.rawCommutatorExpectation, LinearMap.toPMap_apply] using h

/-- The Robertson bound in a vector state, expressed using the variances of the restricted
operators. -/
lemma robertson_vectorState_mk :
    (|ω (commutatorObservable a b)| / 2) ^ 2 ≤
      LinearPMap.variance (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ *
        LinearPMap.variance (b.val.toLinearMap.toPMap E) ⟨v, hE⟩ := by
  rw [← variance_vectorState_mk v hv hn a hD, ← variance_vectorState_mk v hv hn b hE,
    div_pow, sq_abs]
  convert (ω).robertson a b using 1; norm_num

/-- The Robertson–Schrödinger bound in a vector state, expressed using the covariance and
variances of the restricted operators. -/
lemma robertson_schrodinger_vectorState_mk :
    (LinearPMap.covariance (a.val.toLinearMap.toPMap D)
      (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE) ^ 2 + (ω (commutatorObservable a b) / 2) ^ 2 ≤
      LinearPMap.variance (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ *
        LinearPMap.variance (b.val.toLinearMap.toPMap E) ⟨v, hE⟩ := by
  rw [← covariance_vectorState_mk v hv hn a b hD hE,
    ← variance_vectorState_mk v hv hn a hD, ← variance_vectorState_mk v hv hn b hE]
  convert (ω).robertson_schrodinger a b using 1; ring

end
end QuantumMechanics
