/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Physlib.Mathematics.LeviCivita.Basic
public import Physlib.Relativity.PauliMatrices.Basic
public import Physlib.SpaceAndTime.Space.Module
public import PhyslibAlpha.QFT.ConformalFieldTheory.TwistedFermion.Basic
public import PhyslibAlpha.QFT.Euclidean.DiracTwoDimension.Basic
/-!

# Two-dimensional Euclidean gamma matrices

Clifford multiplication, Euclidean gamma matrices, chirality operator, chiral projectors, trace
identities, and the connection to the (1+1)-dimensional chiral Dirac Hamiltonian.

## i. Overview

In two-dimensional Euclidean spacetime (`Space 2`), Clifford multiplication maps a real Euclidean
vector `v` to a `ℂ`-linear endomorphism `gammaMatrix v` of `DiracTwoDimension`. In the chiral
basis `chiralBasis`, the two basis gamma endomorphisms `gamma 0` and `gamma 1` are represented by
the Hermitian Pauli matrices `σ1` and `-σ2` from `Physlib.Relativity.PauliMatrices.Basic`.

We prove the Euclidean Clifford anticommutation relations
`gamma μ * gamma ν + gamma ν * gamma μ = (2 * δ[μ,ν]) • 1` (using `KroneckerDelta`) and
`gammaMatrix v * gammaMatrix w + gammaMatrix w * gammaMatrix v = (2 * inner ℝ v w) • 1`. Each
basis gamma matrix is Hermitian, unitary, and traceless. The product of two basis gamma matrices
obeys `(endomorphismEquivMatrix (gamma μ * gamma ν)).trace = 2 * δ[μ,ν]`.

The chirality endomorphism `gamma5 = I • (gamma 0 * gamma 1)` has matrix `σ3` in `chiralBasis`.
It squares to `1` and anticommutes with every `gammaMatrix v`. It also obeys the two-dimensional
duality identity `gamma μ * gamma5 = I • ∑ ν, leviCivitaSymbol ![μ, ν] • gamma ν`. We define the
complementary chiral projectors `positiveChiralProjector` and `negativeChiralProjector`. We prove
that `vectorRepresentation` commutes with `gammaMatrix` and that `axialRepresentation` commutes
with `gamma5`. Finally, we show that `I • endomorphismEquivMatrix (gamma 0 * gamma 1)` reproduces
the chirality matrix `σ3` in `ConformalFieldTheory.TwistedFermion.diracHamiltonian`.

## ii. Key results

- `DiracTwoDimension.gammaMatrix` : Clifford multiplication
  `Space 2 →ₗ[ℝ] Module.End ℂ DiracTwoDimension`.
- `DiracTwoDimension.gamma` : basis Euclidean gamma endomorphisms (`gamma 0` has matrix `σ1`,
  `gamma 1` has matrix `-σ2`).
- `DiracTwoDimension.gamma_anticomm`, `DiracTwoDimension.gammaMatrix_anticomm`,
  `DiracTwoDimension.gammaMatrix_mul_self` : Euclidean Clifford anticommutation relations.
- `DiracTwoDimension.gamma5`, `DiracTwoDimension.gamma5_mul_gamma`,
  `DiracTwoDimension.gamma_mul_gamma5` : chirality operator and 2D Levi-Civita duality identity.
- `DiracTwoDimension.positiveChiralProjector`, `DiracTwoDimension.negativeChiralProjector` :
  complementary orthogonal idempotent projectors onto the two chiral components.
- `DiracTwoDimension.trace_gamma_mul_gamma` : trace identity
  `(endomorphismEquivMatrix (gamma μ * gamma ν)).trace = 2 * δ[μ,ν]`.
- `DiracTwoDimension.vectorRepresentation_commute_gammaMatrix`,
  `DiracTwoDimension.axialRepresentation_commute_gamma5` : U(1) equivariance properties.
- `DiracTwoDimension.twistedFermion_diracHamiltonian_eq_gamma` : identification of the chirality
  matrix in `TwistedFermion.diracHamiltonian` with
  `I • endomorphismEquivMatrix (gamma 0 * gamma 1)`.

## iii. Table of contents

- A. Clifford multiplication and basis gamma matrices
- B. Euclidean Clifford anticommutation relations
- C. Chirality and the Levi-Civita duality identity
- D. Chiral projectors
- E. Trace identities, U(1) equivariance, and link to TwistedFermion

## iv. References

* M. Stone, *Gamma matrices, Majorana fermions, and discrete symmetries in Minkowski and
  Euclidean signature*, Section 2 (https://arxiv.org/pdf/2009.00518).
  [ref: stone_2020_gamma_matrices]
-/

@[expose] public section

namespace Euclidean.DiracTwoDimension

noncomputable section

open Complex Matrix PauliMatrix KroneckerDelta
open scoped PauliMatrix

/-!

## A. Clifford multiplication and basis gamma matrices

Clifford multiplication assigns to each vector `v : Space 2` the endomorphism of
`DiracTwoDimension` whose matrix in `chiralBasis` is `v 0 • σ1 + v 1 • (-σ2)`.

-/

/-- Clifford multiplication by a two-dimensional Euclidean vector `v : Space 2`, represented in
`chiralBasis` by `v 0 • σ1 + v 1 • (-σ2)`. -/
def gammaMatrix : Space 2 →ₗ[ℝ] Module.End ℂ DiracTwoDimension where
  toFun v := endomorphismEquivMatrix.symm
    (((v 0 : ℝ) : ℂ) • σ1 + ((v 1 : ℝ) : ℂ) • (-σ2))
  map_add' v w := by
    rw [← map_add]
    congr 1
    simp only [Space.add_apply, Complex.ofReal_add, add_smul]
    abel
  map_smul' r v := by
    rw [RingHom.id_apply]
    apply endomorphismEquivMatrix.injective
    have hsmul : ∀ (a : ℝ) (f : Module.End ℂ DiracTwoDimension),
        endomorphismEquivMatrix (a • f) = (a : ℂ) • endomorphismEquivMatrix f := by
      intro a f
      rw [← Complex.coe_smul, map_smul]
    rw [hsmul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    simp only [Space.smul_apply, Complex.ofReal_mul, smul_add, smul_smul]

/-- In `chiralBasis`, `gammaMatrix v` has matrix `(v 0 : ℂ) • σ1 + (v 1 : ℂ) • (-σ2)`. -/
@[simp]
lemma gammaMatrix_toMatrix (v : Space 2) :
    endomorphismEquivMatrix (gammaMatrix v) =
      ((v 0 : ℝ) : ℂ) • σ1 + ((v 1 : ℝ) : ℂ) • (-σ2) :=
  endomorphismEquivMatrix.apply_symm_apply _

/-- The `μ`-th Euclidean gamma endomorphism `gamma μ = gammaMatrix (Space.basis μ)`. -/
def gamma (μ : Fin 2) : Module.End ℂ DiracTwoDimension :=
  gammaMatrix (Space.basis μ)

/-- In `chiralBasis`, `gamma 0` has matrix `σ1` and `gamma 1` has matrix `-σ2`. -/
@[simp]
lemma gamma_toMatrix (μ : Fin 2) :
    endomorphismEquivMatrix (gamma μ) =
      match μ with
      | 0 => σ1
      | 1 => -σ2 := by
  fin_cases μ
  · simp [gamma, Space.basis_apply]
  · simp [gamma, Space.basis_apply]

/-- Clifford multiplication expands as `gammaMatrix v = ∑ μ : Fin 2, v μ • gamma μ`. -/
lemma gammaMatrix_eq_sum (v : Space 2) :
    gammaMatrix v = ∑ μ : Fin 2, v μ • gamma μ := by
  apply endomorphismEquivMatrix.injective
  simp only [gammaMatrix_toMatrix, Fin.sum_univ_two, Fin.isValue, map_add, ← Complex.coe_smul,
    map_smul, gamma_toMatrix]

/-- Each Euclidean gamma matrix is Hermitian in `chiralBasis`. -/
lemma gamma_toMatrix_conjTranspose (μ : Fin 2) :
    (endomorphismEquivMatrix (gamma μ))ᴴ = endomorphismEquivMatrix (gamma μ) := by
  fin_cases μ
  · simpa only [gamma_toMatrix] using pauliMatrix_selfAdjoint (Sum.inr 0)
  · simp only [gamma_toMatrix, Matrix.conjTranspose_neg, pauliMatrix_selfAdjoint]

/-- Clifford multiplication by any real vector `v : Space 2` is Hermitian in `chiralBasis`. -/
lemma gammaMatrix_toMatrix_conjTranspose (v : Space 2) :
    (endomorphismEquivMatrix (gammaMatrix v))ᴴ = endomorphismEquivMatrix (gammaMatrix v) := by
  simp only [gammaMatrix_toMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_neg, pauliMatrix_selfAdjoint]

/-!

## B. Euclidean Clifford anticommutation relations

The basis gamma endomorphisms obey `gamma μ * gamma ν + gamma ν * gamma μ = (2 * δ[μ,ν]) • 1`.
By linearity, Clifford multiplication by two Euclidean vectors `v, w : Space 2` anticommutes to
`(2 * inner ℝ v w) • 1`, and `gammaMatrix v * gammaMatrix v = ‖v‖ ^ 2 • 1`.

-/

/-- The Euclidean Clifford anticommutation relation
`gamma μ * gamma ν + gamma ν * gamma μ = (2 * δ[μ,ν]) • 1`. -/
lemma gamma_anticomm (μ ν : Fin 2) :
    gamma μ * gamma ν + gamma ν * gamma μ =
      ((2 * δ[μ,ν] : ℕ) : ℂ) • (1 : Module.End ℂ DiracTwoDimension) := by
  apply endomorphismEquivMatrix.injective
  simp only [map_add, map_mul, map_smul, map_one, gamma_toMatrix]
  fin_cases μ <;> fin_cases ν <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, kroneckerDelta] <;> norm_num

/-- Every basis Euclidean gamma endomorphism squares to `1`. -/
@[simp]
lemma gamma_mul_self (μ : Fin 2) : gamma μ * gamma μ = 1 := by
  apply endomorphismEquivMatrix.injective
  fin_cases μ
  · simp [gamma_toMatrix]
  · simp [gamma_toMatrix]

/-- Each basis Euclidean gamma matrix is unitary in `chiralBasis`. -/
lemma gamma_toMatrix_mem_unitary (μ : Fin 2) :
    endomorphismEquivMatrix (gamma μ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hmul : endomorphismEquivMatrix (gamma μ) * endomorphismEquivMatrix (gamma μ) = 1 := by
    rw [← map_mul, gamma_mul_self, map_one]
  simpa only [Matrix.star_eq_conjTranspose, gamma_toMatrix_conjTranspose] using hmul

/-- Distinct basis gamma endomorphisms anticommute: `gamma μ * gamma ν = -(gamma ν * gamma μ)`. -/
lemma gamma_mul_gamma_of_ne {μ ν : Fin 2} (h : μ ≠ ν) :
    gamma μ * gamma ν = -(gamma ν * gamma μ) := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [KroneckerDelta.eq_zero_of_ne h, mul_zero, Nat.cast_zero, zero_smul] using
    gamma_anticomm μ ν

/-- Clifford multiplication obeys the Euclidean anticommutation relation
`gammaMatrix v * gammaMatrix w + gammaMatrix w * gammaMatrix v = (2 * inner ℝ v w) • 1`. -/
lemma gammaMatrix_anticomm (v w : Space 2) :
    gammaMatrix v * gammaMatrix w + gammaMatrix w * gammaMatrix v =
      (2 * (inner ℝ v w : ℂ)) • (1 : Module.End ℂ DiracTwoDimension) := by
  have h10 : gamma 1 * gamma 0 = -(gamma 0 * gamma 1) :=
    gamma_mul_gamma_of_ne (by decide : (1 : Fin 2) ≠ 0)
  rw [gammaMatrix_eq_sum v, gammaMatrix_eq_sum w, Space.inner_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, ← Complex.coe_smul, Complex.ofReal_add,
    Complex.ofReal_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, gamma_mul_self, h10,
    smul_neg]
  module

/-- Squaring `gammaMatrix v` gives `‖v‖ ^ 2 • 1`. -/
lemma gammaMatrix_mul_self (v : Space 2) :
    gammaMatrix v * gammaMatrix v =
      ((‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Module.End ℂ DiracTwoDimension) := by
  have h := gammaMatrix_anticomm v v
  have hnorm : inner ℝ v v = ‖v‖ ^ 2 := by
    rw [Space.inner_apply, Space.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => (sq (v i)).symm
  rw [← two_smul ℂ (gammaMatrix v * gammaMatrix v), hnorm] at h
  have h2 : (2 : ℂ) • (gammaMatrix v * gammaMatrix v) =
      (2 : ℂ) • (((‖v‖ ^ 2 : ℝ) : ℂ) • (1 : Module.End ℂ DiracTwoDimension)) := by
    simpa only [smul_smul] using h
  exact smul_right_injective _ two_ne_zero h2

/-!

## C. Chirality and the Levi-Civita duality identity

The two-dimensional chirality endomorphism `gamma5 = I • (gamma 0 * gamma 1)` has matrix `σ3` in
`chiralBasis`. It satisfies the uniquely two-dimensional duality relation
`gamma μ * gamma5 = I • ∑ ν, leviCivitaSymbol ![μ, ν] • gamma ν`.

-/

/-- The chirality endomorphism `gamma5 = I • (gamma 0 * gamma 1)`. -/
def gamma5 : Module.End ℂ DiracTwoDimension :=
  I • (gamma 0 * gamma 1)

/-- In `chiralBasis`, the product `gamma 0 * gamma 1` has matrix `(-I) • σ3`. -/
lemma gamma_zero_mul_gamma_one_toMatrix :
    endomorphismEquivMatrix (gamma 0 * gamma 1) = (-I) • σ3 := by
  rw [map_mul, gamma_toMatrix, gamma_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

/-- In `chiralBasis`, `gamma5` has matrix `σ3`. -/
@[simp]
lemma gamma5_toMatrix : endomorphismEquivMatrix gamma5 = σ3 := by
  rw [gamma5, map_smul, gamma_zero_mul_gamma_one_toMatrix, smul_smul]
  have hI : I * (-I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul]

/-- The chirality matrix is Hermitian in `chiralBasis`. -/
lemma gamma5_toMatrix_conjTranspose :
    (endomorphismEquivMatrix gamma5)ᴴ = endomorphismEquivMatrix gamma5 := by
  rw [gamma5_toMatrix]
  exact pauliMatrix_selfAdjoint (Sum.inr 2)

/-- The chirality endomorphism squares to `1`. -/
@[simp]
lemma gamma5_mul_self : gamma5 * gamma5 = 1 := by
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, map_one, gamma5_toMatrix, pauliMatrix_mul_self]

/-- The chirality endomorphism anticommutes with each basis gamma endomorphism:
`gamma5 * gamma μ = -(gamma μ * gamma5)`. -/
lemma gamma5_mul_gamma (μ : Fin 2) : gamma5 * gamma μ = -(gamma μ * gamma5) := by
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, map_neg, gamma5_toMatrix, gamma_toMatrix]
  fin_cases μ
  · simp [σ3_mul_σ1]
  · simp [σ3_mul_σ2]

/-- The chirality endomorphism anticommutes with Clifford multiplication by every `v : Space 2`:
`gamma5 * gammaMatrix v = -(gammaMatrix v * gamma5)`. -/
lemma gamma5_mul_gammaMatrix (v : Space 2) :
    gamma5 * gammaMatrix v = -(gammaMatrix v * gamma5) := by
  rw [gammaMatrix_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    gamma5_mul_gamma, smul_neg, Finset.sum_neg_distrib]

/-- The two-dimensional Euclidean chirality duality identity:
`gamma μ * gamma5 = I • ∑ ν : Fin 2, (leviCivitaSymbol ![μ, ν] : ℂ) • gamma ν`. -/
lemma gamma_mul_gamma5 (μ : Fin 2) :
    gamma μ * gamma5 = I • ∑ ν : Fin 2, (leviCivitaSymbol ![μ, ν] : ℂ) • gamma ν := by
  have heps00 : leviCivitaSymbol ![(0 : Fin 2), 0] = 0 := by decide
  have heps01 : leviCivitaSymbol ![(0 : Fin 2), 1] = 1 := by decide
  have heps10 : leviCivitaSymbol ![(1 : Fin 2), 0] = -1 := by decide
  have heps11 : leviCivitaSymbol ![(1 : Fin 2), 1] = 0 := by decide
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, map_smul, Fin.sum_univ_two, Fin.isValue, map_add, gamma5_toMatrix,
    gamma_toMatrix]
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, heps00, heps01, Int.cast_zero, Int.cast_one,
      zero_smul, one_smul, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliMatrix]
  · simp only [Fin.mk_one, Fin.isValue, heps10, heps11, Int.cast_neg, Int.cast_one, Int.cast_zero,
      neg_smul, one_smul, zero_smul, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

/-!

## D. Chiral projectors

The operators `(1 + gamma5) / 2` and `(1 - gamma5) / 2` project `DiracTwoDimension` onto its
positive-chirality and negative-chirality subspaces.

-/

/-- The projector `(1 + gamma5) / 2` onto the positive-chirality subspace (`gamma5 = +1`). -/
def positiveChiralProjector : Module.End ℂ DiracTwoDimension :=
  (2 : ℂ)⁻¹ • (1 + gamma5)

/-- The projector `(1 - gamma5) / 2` onto the negative-chirality subspace (`gamma5 = -1`). -/
def negativeChiralProjector : Module.End ℂ DiracTwoDimension :=
  (2 : ℂ)⁻¹ • (1 - gamma5)

/-- In `chiralBasis`, `positiveChiralProjector` has matrix `diagonal ![1, 0]`. -/
@[simp]
lemma positiveChiralProjector_toMatrix :
    endomorphismEquivMatrix positiveChiralProjector = Matrix.diagonal ![1, 0] := by
  simp only [positiveChiralProjector, map_smul, map_add, map_one, gamma5_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, pauliMatrix]

/-- In `chiralBasis`, `negativeChiralProjector` has matrix `diagonal ![0, 1]`. -/
@[simp]
lemma negativeChiralProjector_toMatrix :
    endomorphismEquivMatrix negativeChiralProjector = Matrix.diagonal ![0, 1] := by
  simp only [negativeChiralProjector, map_smul, map_sub, map_one, gamma5_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, pauliMatrix]

/-- The positive chiral projector is idempotent. -/
@[simp]
lemma positiveChiralProjector_mul_self :
    positiveChiralProjector * positiveChiralProjector = positiveChiralProjector := by
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, positiveChiralProjector_toMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The negative chiral projector is idempotent. -/
@[simp]
lemma negativeChiralProjector_mul_self :
    negativeChiralProjector * negativeChiralProjector = negativeChiralProjector := by
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, negativeChiralProjector_toMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The positive and negative chiral projectors are orthogonal. -/
@[simp]
lemma positiveChiralProjector_mul_negativeChiralProjector :
    positiveChiralProjector * negativeChiralProjector = 0 := by
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, map_zero, positiveChiralProjector_toMatrix,
    negativeChiralProjector_toMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The negative and positive chiral projectors are orthogonal. -/
@[simp]
lemma negativeChiralProjector_mul_positiveChiralProjector :
    negativeChiralProjector * positiveChiralProjector = 0 := by
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, map_zero, positiveChiralProjector_toMatrix,
    negativeChiralProjector_toMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The two chiral projectors sum to the identity endomorphism. -/
@[simp]
lemma positiveChiralProjector_add_negativeChiralProjector :
    positiveChiralProjector + negativeChiralProjector = 1 := by
  apply endomorphismEquivMatrix.injective
  simp only [map_add, map_one, positiveChiralProjector_toMatrix, negativeChiralProjector_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-!

## E. Trace identities, U(1) equivariance, and link to TwistedFermion

We prove the standard two-dimensional trace identities, verify that `vectorRepresentation`
commutes with Clifford multiplication, and relate `gamma 0 * gamma 1` directly to the chirality
matrix `σ3` appearing in `ConformalFieldTheory.TwistedFermion.diracHamiltonian`.

-/

/-- Each basis Euclidean gamma matrix is traceless. -/
lemma trace_gamma (μ : Fin 2) : (endomorphismEquivMatrix (gamma μ)).trace = 0 := by
  fin_cases μ
  · simp [gamma_toMatrix]
  · simp [gamma_toMatrix]

/-- The chirality matrix `gamma5` is traceless. -/
lemma trace_gamma5 : (endomorphismEquivMatrix gamma5).trace = 0 := by
  simp [gamma5_toMatrix]

/-- Trace of the product of two basis Euclidean gamma matrices:
`(endomorphismEquivMatrix (gamma μ * gamma ν)).trace = 2 * δ[μ,ν]`. -/
lemma trace_gamma_mul_gamma (μ ν : Fin 2) :
    (endomorphismEquivMatrix (gamma μ * gamma ν)).trace = ((2 * δ[μ,ν] : ℕ) : ℂ) := by
  rw [map_mul, gamma_toMatrix, gamma_toMatrix]
  fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.trace, Fin.sum_univ_two, pauliMatrix, kroneckerDelta] <;> norm_num

/-- Global vector U(1) transformations commute with Clifford multiplication by any `v : Space 2`. -/
lemma vectorRepresentation_commute_gammaMatrix (g : GlobalGaugeGroup.U1.toSubgroup)
    (v : Space 2) :
    vectorRepresentation g * gammaMatrix v = gammaMatrix v * vectorRepresentation g := by
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, vectorRepresentation_toMatrix, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one]

/-- Global axial U(1) transformations commute with the chirality operator `gamma5`. -/
lemma axialRepresentation_commute_gamma5 (g : GlobalGaugeGroup.U1.toSubgroup) :
    axialRepresentation g * gamma5 = gamma5 * axialRepresentation g := by
  apply endomorphismEquivMatrix.injective
  simp only [map_mul, axialRepresentation_toMatrix, gamma5_toMatrix]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

/-- The chirality matrix `σ3` in `ConformalFieldTheory.TwistedFermion.diracHamiltonian` equals
`endomorphismEquivMatrix gamma5 = I • endomorphismEquivMatrix (gamma 0 * gamma 1)`. -/
lemma twistedFermion_diracHamiltonian_eq_gamma (c : SpeedOfLight) (ψ : ℝ → Fin 2 → ℂ) :
    ConformalFieldTheory.TwistedFermion.diracHamiltonian c ψ =
      fun x => ((c : ℝ) : ℂ) •
        ((I • endomorphismEquivMatrix (gamma 0 * gamma 1)) *ᵥ
          fun s => QuantumMechanics.OneDimension.momentumOperator (fun y => ψ y s) x) := by
  have hσ3 : I • endomorphismEquivMatrix (gamma 0 * gamma 1) = σ3 := by
    rw [← map_smul]
    exact gamma5_toMatrix
  rw [hσ3]
  rfl

end

end Euclidean.DiracTwoDimension
