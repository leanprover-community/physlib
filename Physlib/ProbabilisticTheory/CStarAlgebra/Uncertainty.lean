/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.PosSemidef
public import Physlib.Meta.TODO.Basic
public import Physlib.ProbabilisticTheory.CStarAlgebra.Statistics

/-!
# Uncertainty relations

Noncommuting observables cannot have arbitrarily small fluctuations in the same state.

## i. Overview

For a family of observables `aᵢ` in a state `ω` the values `ω ((aᵢ - ω aᵢ) (aⱼ - ω aⱼ))` form a
positive semidefinite matrix. Its real part is the covariance matrix `Σ`. Its imaginary part is the
commutator matrix `Ω` with entries `ω ⁅aᵢ, aⱼ⁆ / 2i`. Positivity of `Σ + i Ω` is the uncertainty
relation of the family and gives `|det Ω| ≤ det Σ`. For two observables it is the
Robertson–Schrödinger relation `Cov(a, b)² + |ω ⁅a, b⁆|² / 4 ≤ Var a · Var b`. Dropping the
covariance leaves the Robertson relation `|ω ⁅a, b⁆|² / 4 ≤ Var a · Var b`.

## ii. Key results

- `ProbabilisticTheory.State.commutatorMatrix` : the commutator matrix of a family of observables.
- `ProbabilisticTheory.State.covarianceMatrix_add_commutatorMatrix` : `Σ + i Ω` is the matrix of
  values of `ω` on products of centered observables.
- `ProbabilisticTheory.State.posSemidef_covarianceMatrix_add_commutatorMatrix` : the uncertainty
  relation for a family of observables.
- `ProbabilisticTheory.State.robertson_det` : `|det Ω| ≤ det Σ`.
- `ProbabilisticTheory.State.robertson_schrodinger` : the Robertson–Schrödinger relation.
- `ProbabilisticTheory.State.robertson` : the Robertson relation.

## iii. Table of contents

- A. The commutator matrix
- B. The uncertainty relation for a family of observables
- C. Two observables

## iv. References

* H. P. Robertson, The Uncertainty Principle (1929). [ref: robertson1929uncertainty]
* E. Schrödinger, Zum Heisenbergschen Unschärfeprinzip (1930). [ref: schrodinger1930heisenberg]
* H. P. Robertson, An Indeterminacy Relation for Several Observables and Its Classical
  Interpretation (1934). [ref: robertson1934indeterminacy]
* R. Simon, N. Mukunda, B. Dutta, Quantum-noise matrix for multimode systems: U(n) invariance,
  squeezing, and normal forms (1994). [ref: simon1994quantum]

-/

@[expose] public section

open scoped ComplexOrder

namespace ProbabilisticTheory.State

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

TODO "Connect the covariance, the variance and the uncertainty relations of states with their
  vector-state versions for symmetric operators in `QuantumMechanics.Operators.Uncertainty`."

/-! ## A. The commutator matrix -/

/-- The commutator matrix of a family of observables with entries `ω ⁅aᵢ, aⱼ⁆ / 2i`. -/
noncomputable def commutatorMatrix (ω : (ofCStarAlgebra 𝒜).State) {ι : Type*}
    (a : ι → selfAdjoint 𝒜) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ω (commutatorObservable (a i) (a j)) / 2

/-- `Σ + i Ω` is the matrix of values of `ω` on products of centered observables. -/
lemma covarianceMatrix_add_commutatorMatrix (ω : (ofCStarAlgebra 𝒜).State) {ι : Type*}
    (a : ι → selfAdjoint 𝒜) :
    (ω.covarianceMatrix a).map Complex.ofReal +
        Complex.I • (ω.commutatorMatrix a).map Complex.ofReal =
      Matrix.of fun i j ↦ ω.extend ((ω.centered (a i) : 𝒜) * ω.centered (a j)) := by
  ext i j
  simp [covarianceMatrix, commutatorMatrix, covariance, im_extend_mul,
    commutatorObservable_centered, Complex.ext_iff]

/-! ## B. The uncertainty relation for a family of observables -/

/-- The uncertainty relation for a family of observables: `Σ + i Ω` is positive semidefinite. -/
lemma posSemidef_covarianceMatrix_add_commutatorMatrix (ω : (ofCStarAlgebra 𝒜).State)
    {ι : Type*} (a : ι → selfAdjoint 𝒜) :
    ((ω.covarianceMatrix a).map Complex.ofReal +
      Complex.I • (ω.commutatorMatrix a).map Complex.ofReal).PosSemidef := by
  rw [covarianceMatrix_add_commutatorMatrix]
  exact ω.posSemidef_extend_mul (ω.centered ∘ a)

/-- The Robertson relation for several observables `|det Ω| ≤ det Σ`. -/
theorem robertson_det (ω : (ofCStarAlgebra 𝒜).State) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → selfAdjoint 𝒜) : |(ω.commutatorMatrix a).det| ≤ (ω.covarianceMatrix a).det :=
  Matrix.abs_det_le_det_of_posSemidef (posSemidef_covarianceMatrix_add_commutatorMatrix ω a)

/-! ## C. Two observables -/

/-- The Robertson–Schrödinger relation `Cov(a, b)² + |ω ⁅a, b⁆|² / 4 ≤ Var a · Var b`. -/
theorem robertson_schrodinger (ω : (ofCStarAlgebra 𝒜).State) (a b : selfAdjoint 𝒜) :
    ω.covariance a b ^ 2 + ω (commutatorObservable a b) ^ 2 / 4 ≤
      ω.variance a * ω.variance b := by
  have h := ω.robertson_det ![a, b]
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
  simp [covarianceMatrix, commutatorMatrix, covariance_comm ω b a, commutatorObservable_swap a b]
    at h
  rw [neg_div, abs_neg, abs_mul_abs_self] at h
  rw [variance_eq_covariance, variance_eq_covariance]
  linarith

/-- The Robertson relation `|ω ⁅a, b⁆|² / 4 ≤ Var a · Var b`. -/
theorem robertson (ω : (ofCStarAlgebra 𝒜).State) (a b : selfAdjoint 𝒜) :
    ω (commutatorObservable a b) ^ 2 / 4 ≤ ω.variance a * ω.variance b :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (robertson_schrodinger ω a b)

end ProbabilisticTheory.State
