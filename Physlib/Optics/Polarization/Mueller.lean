/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.CoherencyStokes

/-!

# Mueller Calculus and the Jones–Mueller Homomorphism

Cone-preserving `4 × 4` real Mueller matrices acting on `Optics.StokesVector`, together with
the multiplicative monoid homomorphism sending each deterministic `Optics.JonesMatrix` to its
induced Mueller matrix.

## i. Overview

Here `MuellerMatrix` means a real linear map preserving the Stokes cone, also called a
pre-Mueller matrix. This condition guarantees admissible output for each individual input
Stokes vector. It does not require a decomposition into an incoherent ensemble of Jones
systems, passivity, or compatibility with additional spatial degrees of freedom.

Using the Stokes-ordered Pauli basis `stokesPauli` (`![σ0, σ3, σ1, σ2]`), every `JonesMatrix`
defines a real `4 × 4` matrix with entries `Mᵢⱼ = Re(Tr(σᵢ J σⱼ Jᴴ)) / 2`. This matches the
coherency congruence action `J C Jᴴ` on the physical Stokes cone, so it preserves identity and
composition and is invariant under unit-modulus global phase.

## ii. Key results

- `Optics.MuellerMatrix` : Bundled cone-preserving `4 × 4` real Mueller matrix.
- `Optics.MuellerMatrix.instSemiring` : Semiring structure on Mueller matrices.
- `Optics.MuellerMatrix.instModuleStokes` : Module action of Mueller matrices on Stokes vectors.
- `Optics.MuellerMatrix.ext_smul` : Extensionality of Mueller matrices via action on Stokes states.
- `Optics.MuellerMatrix.instFaithfulSMulStokes` : Faithfulness of the Mueller action.
- `Optics.JonesMatrix.toMueller` : Real `4 × 4` Mueller matrix induced by a `JonesMatrix`.
- `Optics.JonesMatrix.mat_toMueller_apply` : Entrywise Pauli-trace formula for `toMueller`.
- `Optics.JonesMatrix.toMueller_smul_toStokes` : Equivariance connecting `JonesVector` and
  `StokesVector`.
- `Optics.JonesMatrix.toMuellerHom` : Multiplicative monoid homomorphism
  `JonesMatrix →* MuellerMatrix`.
- `Optics.JonesMatrix.toMueller_smul` : Complex amplitude scaling law for `toMueller`.
- `Optics.JonesMatrix.toMueller_zero` : The zero Jones matrix induces the zero Mueller matrix.
- `Optics.JonesMatrix.toMueller_globalPhase` : Global phase invariance of `toMueller`.

## iii. Table of contents

- A. Bundled Mueller matrices and algebraic structure
- B. Jones-induced Mueller matrices and homomorphism

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapters 5 and 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped Matrix NNReal PauliMatrix

namespace Optics

/-!

## A. Bundled Mueller matrices and algebraic structure

-/

/-- A bundled `4 × 4` real Mueller matrix preserving the physical Stokes cone. -/
@[ext]
structure MuellerMatrix where
  /-- Underlying `4 × 4` real Mueller matrix. -/
  mat : Matrix (Fin 4) (Fin 4) ℝ
  /-- Nonnegativity of output total intensity for every physical input Stokes vector. -/
  s0_nonneg : ∀ s : StokesVector, 0 ≤ (mat *ᵥ s.toVec) 0
  /-- Preservation of the Poincaré-sphere inequality for every physical input Stokes vector. -/
  stokes_ineq : ∀ s : StokesVector,
    (mat *ᵥ s.toVec) 1 ^ 2 + (mat *ᵥ s.toVec) 2 ^ 2 + (mat *ᵥ s.toVec) 3 ^ 2 ≤
      (mat *ᵥ s.toVec) 0 ^ 2

namespace MuellerMatrix

instance : SMul MuellerMatrix StokesVector where
  smul M s :=
    { s0 := (M.mat *ᵥ s.toVec) 0
      s1 := (M.mat *ᵥ s.toVec) 1
      s2 := (M.mat *ᵥ s.toVec) 2
      s3 := (M.mat *ᵥ s.toVec) 3
      s0_nonneg := M.s0_nonneg s
      stokes_ineq := M.stokes_ineq s }

@[simp]
lemma toVec_smul (M : MuellerMatrix) (s : StokesVector) :
    (M • s).toVec = M.mat *ᵥ s.toVec := by
  funext i
  fin_cases i <;> rfl

instance : One MuellerMatrix where
  one :=
    { mat := 1
      s0_nonneg := fun s => by simpa using s.s0_nonneg
      stokes_ineq := fun s => by simpa using s.stokes_ineq }

@[simp]
lemma mat_one : (1 : MuellerMatrix).mat = 1 := rfl

instance : Mul MuellerMatrix where
  mul A B :=
    { mat := A.mat * B.mat
      s0_nonneg := fun s => by
        rw [← Matrix.mulVec_mulVec, ← toVec_smul B s]
        exact A.s0_nonneg (B • s)
      stokes_ineq := fun s => by
        rw [← Matrix.mulVec_mulVec, ← toVec_smul B s]
        exact A.stokes_ineq (B • s) }

@[simp]
lemma mat_mul (A B : MuellerMatrix) : (A * B).mat = A.mat * B.mat := rfl

instance : Zero MuellerMatrix where
  zero :=
    { mat := 0
      s0_nonneg := fun s => by simp
      stokes_ineq := fun s => by simp }

@[simp]
lemma mat_zero : (0 : MuellerMatrix).mat = 0 := rfl

instance : Add MuellerMatrix where
  add A B :=
    { mat := A.mat + B.mat
      s0_nonneg := fun s => by
        rw [Matrix.add_mulVec, ← toVec_smul, ← toVec_smul, ← StokesVector.toVec_add]
        exact (A • s + B • s).s0_nonneg
      stokes_ineq := fun s => by
        rw [Matrix.add_mulVec, ← toVec_smul, ← toVec_smul, ← StokesVector.toVec_add]
        exact (A • s + B • s).stokes_ineq }

@[simp]
lemma mat_add (A B : MuellerMatrix) : (A + B).mat = A.mat + B.mat := rfl

instance instSemiring : Semiring MuellerMatrix where
  add_assoc A B C := by ext : 1; simp [add_assoc]
  zero_add A := by ext : 1; simp
  add_zero A := by ext : 1; simp
  add_comm A B := by ext : 1; simp [add_comm]
  nsmul := nsmulRec
  left_distrib A B C := by ext : 1; simp [Matrix.mul_add]
  right_distrib A B C := by ext : 1; simp [Matrix.add_mul]
  zero_mul A := by ext : 1; simp
  mul_zero A := by ext : 1; simp
  mul_assoc A B C := by ext : 1; simp [Matrix.mul_assoc]
  one_mul A := by ext : 1; simp
  mul_one A := by ext : 1; simp

instance : SMul ℝ≥0 MuellerMatrix where
  smul a M :=
    { mat := (a : ℝ) • M.mat
      s0_nonneg := fun s => by
        rw [Matrix.smul_mulVec, ← toVec_smul, ← StokesVector.toVec_smul]
        exact (a • (M • s)).s0_nonneg
      stokes_ineq := fun s => by
        rw [Matrix.smul_mulVec, ← toVec_smul, ← StokesVector.toVec_smul]
        exact (a • (M • s)).stokes_ineq }

@[simp]
lemma mat_smul (a : ℝ≥0) (M : MuellerMatrix) : (a • M).mat = (a : ℝ) • M.mat := rfl

instance instModuleNNReal : Module ℝ≥0 MuellerMatrix where
  one_smul M := by ext : 1; simp
  mul_smul a b M := by ext : 1; simp [mul_smul]
  smul_zero a := by ext : 1; simp
  smul_add a A B := by ext : 1; simp
  add_smul a b M := by ext : 1; simp [add_smul]
  zero_smul M := by ext : 1; simp

instance instModuleStokes : Module MuellerMatrix StokesVector where
  one_smul s := StokesVector.toVec_injective (by simp)
  mul_smul A B s := StokesVector.toVec_injective (by simp [Matrix.mulVec_mulVec])
  smul_zero M := StokesVector.toVec_injective (by simp)
  smul_add M u v := StokesVector.toVec_injective (by simp [Matrix.mulVec_add])
  add_smul A B s := StokesVector.toVec_injective (by simp [Matrix.add_mulVec])
  zero_smul s := StokesVector.toVec_injective (by simp)

instance instSMulCommClassNNReal : SMulCommClass ℝ≥0 MuellerMatrix StokesVector where
  smul_comm a M s := StokesVector.toVec_injective (by simp [Matrix.mulVec_smul])

instance instSMulCommClassMueller : SMulCommClass MuellerMatrix ℝ≥0 StokesVector where
  smul_comm M a s := StokesVector.toVec_injective (by simp [Matrix.mulVec_smul])

instance instIsScalarTowerNNReal : IsScalarTower ℝ≥0 MuellerMatrix StokesVector where
  smul_assoc a M s := StokesVector.toVec_injective (by simp [Matrix.smul_mulVec])

/-- Two Mueller matrices are equal if they agree on all physical Stokes vectors. -/
lemma ext_smul {M₁ M₂ : MuellerMatrix} (h : ∀ s : StokesVector, M₁ • s = M₂ • s) :
    M₁ = M₂ := by
  ext : 1
  refine Matrix.ext_of_mulVec_single fun j => ?_
  let v : Fin 4 → ℝ := Pi.single 0 1 + Pi.single j 1
  let basis : StokesVector :=
    { s0 := v 0, s1 := v 1, s2 := v 2, s3 := v 3
      s0_nonneg := by fin_cases j <;> norm_num [v]
      stokes_ineq := by fin_cases j <;> norm_num [v] }
  have hsub : Pi.single j (1 : ℝ) = basis.toVec - StokesVector.unpolarized.toVec := by
    funext k; fin_cases k <;> simp [basis, v, StokesVector.unpolarized]
  simp [hsub, Matrix.mulVec_sub, ← toVec_smul, h]

instance instFaithfulSMulStokes : FaithfulSMul MuellerMatrix StokesVector where
  eq_of_smul_eq_smul := ext_smul

end MuellerMatrix

/-!

## B. Jones-induced Mueller matrices and homomorphism

-/

namespace JonesMatrix

private lemma stokesPauli_trace_mulVec (J : JonesMatrix) (s : StokesVector) :
    (Matrix.of fun i j =>
      (Matrix.trace (stokesPauli i * (J.mat * stokesPauli j * J.matᴴ))).re / 2) *ᵥ s.toVec =
      (J.actCoherencyMatrix s.toCoherencyMatrix).toStokes.toVec := by
  funext i
  rw [CoherencyMatrix.toStokes_toVec, mat_actCoherencyMatrix,
    StokesVector.mat_toCoherencyMatrix_eq_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul,
    Complex.mul_re, Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    zero_mul, sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The `4 × 4` real Mueller matrix induced by a deterministic `JonesMatrix`, with entries
`Mᵢⱼ = Re(Tr(σᵢ J σⱼ Jᴴ)) / 2`. -/
noncomputable def toMueller (J : JonesMatrix) : MuellerMatrix where
  mat := Matrix.of fun i j =>
    (Matrix.trace (stokesPauli i * (J.mat * stokesPauli j * J.matᴴ))).re / 2
  s0_nonneg := fun s => by
    rw [stokesPauli_trace_mulVec]
    exact (J.actCoherencyMatrix s.toCoherencyMatrix).toStokes.s0_nonneg
  stokes_ineq := fun s => by
    rw [stokesPauli_trace_mulVec]
    exact (J.actCoherencyMatrix s.toCoherencyMatrix).toStokes.stokes_ineq

/-- Entrywise Pauli-trace formula for `JonesMatrix.toMueller`. -/
lemma mat_toMueller_apply (J : JonesMatrix) (i j : Fin 4) :
    J.toMueller.mat i j =
      (Matrix.trace (stokesPauli i * (J.mat * stokesPauli j * J.matᴴ))).re / 2 := rfl

@[simp]
lemma toMueller_smul_stokes (J : JonesMatrix) (s : StokesVector) :
    J.toMueller • s = (J.actCoherencyMatrix s.toCoherencyMatrix).toStokes :=
  StokesVector.toVec_injective (by
    rw [MuellerMatrix.toVec_smul]
    exact stokesPauli_trace_mulVec J s)

/-- The Jones–Mueller map intertwines the linear action on `JonesVector` with the
Mueller action on the induced `StokesVector`. -/
lemma toMueller_smul_toStokes (J : JonesMatrix) (v : JonesVector) :
    J.toMueller • v.toStokes = (J • v).toStokes := by
  simp [JonesVector.toStokes, actCoherencyMatrix_toCoherencyMatrix]

@[simp]
lemma toMueller_one : (1 : JonesMatrix).toMueller = 1 := by
  apply MuellerMatrix.ext_smul
  intro s
  simp

@[simp]
lemma toMueller_mul (A B : JonesMatrix) :
    (A * B).toMueller = A.toMueller * B.toMueller := by
  apply MuellerMatrix.ext_smul
  intro s
  simp [mul_smul, actCoherencyMatrix_mul]

/-- The Jones–Mueller map as a multiplicative monoid homomorphism `JonesMatrix →* MuellerMatrix`. -/
noncomputable def toMuellerHom : JonesMatrix →* MuellerMatrix where
  toFun := toMueller
  map_one' := toMueller_one
  map_mul' := toMueller_mul

@[simp]
lemma toMuellerHom_apply (J : JonesMatrix) : toMuellerHom J = J.toMueller := rfl

/-- Scaling a Jones matrix by a complex amplitude scales its Mueller matrix by `‖c‖₊ ^ 2`. -/
lemma toMueller_smul (c : ℂ) (J : JonesMatrix) :
    (c • J).toMueller = (‖c‖₊ ^ 2) • J.toMueller := by
  ext i j
  simp [mat_toMueller_apply, smul_smul, Complex.conj_mul', ← Complex.ofReal_pow, mul_div_assoc]

/-- The zero Jones matrix induces the zero Mueller matrix. -/
@[simp]
lemma toMueller_zero : (0 : JonesMatrix).toMueller = 0 := by
  simpa using toMueller_smul 0 (1 : JonesMatrix)

/-- A unit-modulus global phase on a Jones matrix leaves its induced Mueller matrix unchanged. -/
lemma toMueller_globalPhase (c : ℂ) (hc : ‖c‖ = 1) (J : JonesMatrix) :
    (c • J).toMueller = J.toMueller := by
  simp [toMueller_smul, show ‖c‖₊ = 1 from NNReal.eq hc]

end JonesMatrix

end Optics
