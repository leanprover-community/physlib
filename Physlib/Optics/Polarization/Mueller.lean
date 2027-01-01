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

Using the cone equivalence `StokesVector.toCoherencyMatrix` / `CoherencyMatrix.toStokes` and the
congruence action `J C Jᴴ`, every `JonesMatrix` induces a real-linear Stokes transformation
`actStokes` whose matrix representation in the standard Stokes coordinates yields a bundled
`MuellerMatrix`. Because the four canonical physical states `unpolarized`, `horizontal`,
`diagonal`, and `rightCircular` span `ℝ⁴`, this matrix representation is uniquely determined,
preserves identity and composition, and is invariant under unit-modulus global phase.

## ii. Key results

- `Optics.StokesVector.toVec` : Coordinate embedding `StokesVector → (Fin 4 → ℝ)`.
- `Optics.MuellerMatrix` : Bundled cone-preserving `4 × 4` real Mueller matrix.
- `Optics.MuellerMatrix.ext_smul` : Extensionality of Mueller matrices via action on Stokes states.
- `Optics.JonesMatrix.actStokes` : Deterministic Jones action induced on `StokesVector`.
- `Optics.JonesMatrix.toMueller` : Real `4 × 4` Mueller matrix induced by a `JonesMatrix`.
- `Optics.JonesMatrix.toMueller_smul_toStokes` : Equivariance connecting `JonesVector` and
  `StokesVector`.
- `Optics.JonesMatrix.toMuellerHom` : Multiplicative monoid homomorphism
  `JonesMatrix →* MuellerMatrix`.
- `Optics.JonesMatrix.toMueller_globalPhase` : Global phase invariance of `toMueller`.

## iii. Table of contents

- A. Stokes coordinate vectors and bundled Mueller matrices
- B. Jones-induced Mueller matrices and homomorphism

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapters 5 and 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped ComplexOrder Matrix NNReal

namespace Optics

/-!

## A. Stokes coordinate vectors and bundled Mueller matrices

-/

namespace StokesVector

/-- View a bundled Stokes vector as a four-component real coordinate vector `![s0, s1, s2, s3]`. -/
def toVec (s : StokesVector) : Fin 4 → ℝ :=
  ![s.s0, s.s1, s.s2, s.s3]

@[simp]
lemma toVec_zero_idx (s : StokesVector) : s.toVec 0 = s.s0 := rfl

@[simp]
lemma toVec_one_idx (s : StokesVector) : s.toVec 1 = s.s1 := rfl

@[simp]
lemma toVec_two_idx (s : StokesVector) : s.toVec 2 = s.s2 := rfl

@[simp]
lemma toVec_three_idx (s : StokesVector) : s.toVec 3 = s.s3 := rfl

@[simp]
lemma toVec_zero : (0 : StokesVector).toVec = 0 := by
  funext i
  fin_cases i <;> rfl

@[simp]
lemma toVec_add (u v : StokesVector) : (u + v).toVec = u.toVec + v.toVec := by
  funext i
  fin_cases i <;> rfl

@[simp]
lemma toVec_smul (a : ℝ≥0) (s : StokesVector) : (a • s).toVec = (a : ℝ) • s.toVec := by
  funext i
  fin_cases i <;> rfl

lemma toVec_injective : Function.Injective toVec := by
  intro u v h
  ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

end StokesVector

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

instance instMonoid : Monoid MuellerMatrix where
  mul_assoc A B C := by ext : 1; simp [Matrix.mul_assoc]
  one_mul A := by ext : 1; simp
  mul_one A := by ext : 1; simp

instance instMulActionStokes : MulAction MuellerMatrix StokesVector where
  one_smul s := StokesVector.toVec_injective (by simp)
  mul_smul A B s := StokesVector.toVec_injective (by simp [Matrix.mulVec_mulVec])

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
        have h : ((A.mat + B.mat) *ᵥ s.toVec) = (A • s + B • s).toVec := by
          simp [Matrix.add_mulVec]
        rw [h]
        exact (A • s + B • s).s0_nonneg
      stokes_ineq := fun s => by
        have h : ((A.mat + B.mat) *ᵥ s.toVec) = (A • s + B • s).toVec := by
          simp [Matrix.add_mulVec]
        rw [h]
        exact (A • s + B • s).stokes_ineq }

@[simp]
lemma mat_add (A B : MuellerMatrix) : (A + B).mat = A.mat + B.mat := rfl

instance instAddCommMonoid : AddCommMonoid MuellerMatrix where
  add_assoc A B C := by ext : 1; simp [add_assoc]
  zero_add A := by ext : 1; simp
  add_zero A := by ext : 1; simp
  add_comm A B := by ext : 1; simp [add_comm]
  nsmul := nsmulRec

instance : SMul ℝ≥0 MuellerMatrix where
  smul a M :=
    { mat := (a : ℝ) • M.mat
      s0_nonneg := fun s => by
        have h : (((a : ℝ) • M.mat) *ᵥ s.toVec) = (a • (M • s)).toVec := by
          simp [Matrix.smul_mulVec]
        rw [h]
        exact (a • (M • s)).s0_nonneg
      stokes_ineq := fun s => by
        have h : (((a : ℝ) • M.mat) *ᵥ s.toVec) = (a • (M • s)).toVec := by
          simp [Matrix.smul_mulVec]
        rw [h]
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

@[simp]
lemma smul_add (M : MuellerMatrix) (u v : StokesVector) :
    M • (u + v) = M • u + M • v :=
  StokesVector.toVec_injective (by simp [Matrix.mulVec_add])

@[simp]
lemma smul_smul_nnreal (M : MuellerMatrix) (a : ℝ≥0) (s : StokesVector) :
    M • (a • s) = a • (M • s) :=
  StokesVector.toVec_injective (by simp [Matrix.mulVec_smul])

private lemma mulVec_eq_of_eq_on_canonical {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ s : StokesVector, A *ᵥ s.toVec = B *ᵥ s.toVec) : A = B := by
  have hsub (s : StokesVector) :
      A *ᵥ (s.toVec - StokesVector.unpolarized.toVec) =
        B *ᵥ (s.toVec - StokesVector.unpolarized.toVec) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, h s, h StokesVector.unpolarized]
  have hsingle (j : Fin 4) : A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1 := by
    fin_cases j
    · have heq : Pi.single (0 : Fin 4) (1 : ℝ) = StokesVector.unpolarized.toVec := by
        ext i; fin_cases i <;> simp [StokesVector.unpolarized]
      simpa [heq] using h StokesVector.unpolarized
    · have heq : Pi.single (1 : Fin 4) (1 : ℝ) =
          StokesVector.horizontal.toVec - StokesVector.unpolarized.toVec := by
        ext i; fin_cases i <;> simp [StokesVector.horizontal, StokesVector.unpolarized]
      simpa [heq] using hsub StokesVector.horizontal
    · have heq : Pi.single (2 : Fin 4) (1 : ℝ) =
          StokesVector.diagonal.toVec - StokesVector.unpolarized.toVec := by
        ext i; fin_cases i <;> simp [StokesVector.diagonal, StokesVector.unpolarized]
      simpa [heq] using hsub StokesVector.diagonal
    · have heq : Pi.single (3 : Fin 4) (1 : ℝ) =
          StokesVector.rightCircular.toVec - StokesVector.unpolarized.toVec := by
        ext i; fin_cases i <;> simp [StokesVector.rightCircular, StokesVector.unpolarized]
      simpa [heq] using hsub StokesVector.rightCircular
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (hsingle j) i

/-- Two Mueller matrices are equal if they agree on all physical Stokes vectors. -/
lemma ext_smul {M₁ M₂ : MuellerMatrix} (h : ∀ s : StokesVector, M₁ • s = M₂ • s) :
    M₁ = M₂ := by
  ext : 1
  exact mulVec_eq_of_eq_on_canonical fun s => by
    simpa [toVec_smul] using congrArg StokesVector.toVec (h s)

end MuellerMatrix

/-!

## B. Jones-induced Mueller matrices and homomorphism

-/

namespace JonesMatrix

/-- Deterministic action of a Jones matrix on a Stokes vector via coherency propagation. -/
noncomputable def actStokes (J : JonesMatrix) (s : StokesVector) : StokesVector :=
  (J.actCoherencyMatrix s.toCoherencyMatrix).toStokes

@[simp]
lemma actStokes_one (s : StokesVector) : (1 : JonesMatrix).actStokes s = s := by
  simp [actStokes]

@[simp]
lemma actStokes_mul (A B : JonesMatrix) (s : StokesVector) :
    (A * B).actStokes s = A.actStokes (B.actStokes s) := by
  simp [actStokes, actCoherencyMatrix_mul]

/-- A unit-modulus global phase on a Jones matrix leaves its induced Stokes action unchanged. -/
lemma actStokes_globalPhase (c : ℂ) (hc : ‖c‖ = 1) (J : JonesMatrix) (s : StokesVector) :
    (c • J).actStokes s = J.actStokes s := by
  have hc' : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]
    norm_num
  have hC : (c • J).actCoherencyMatrix s.toCoherencyMatrix =
      J.actCoherencyMatrix s.toCoherencyMatrix := by
    ext : 1
    simp only [mat_actCoherencyMatrix, mat_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hc', one_smul]
  simp [actStokes, hC]

/-- Extend the Stokes coordinates to all real four-vectors for matrix extraction.
Outside the cone the result need not be positive semidefinite. -/
noncomputable def rawToCoherency :
    (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v :=
    !![(v 0 + v 1) / 2, (v 2 - Complex.I * v 3) / 2;
      (v 2 + Complex.I * v 3) / 2, (v 0 - v 1) / 2]
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [Matrix.of_apply] <;>
      push_cast <;>
      ring
  map_smul' a v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [Matrix.of_apply] <;>
      simp only [Complex.ofReal_mul] <;>
      ring

/-- Real-linear coordinate extraction, used on Hermitian matrices. -/
noncomputable def rawToStokes :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun C := ![(C 0 0).re + (C 1 1).re, (C 0 0).re - (C 1 1).re,
    2 * (C 0 1).re, -2 * (C 0 1).im]
  map_add' C D := by
    ext i
    fin_cases i
    · change ((C + D) 0 0).re + ((C + D) 1 1).re =
        ((C 0 0).re + (C 1 1).re) + ((D 0 0).re + (D 1 1).re)
      simp only [Matrix.add_apply, Complex.add_re]
      ring
    · change ((C + D) 0 0).re - ((C + D) 1 1).re =
        ((C 0 0).re - (C 1 1).re) + ((D 0 0).re - (D 1 1).re)
      simp only [Matrix.add_apply, Complex.add_re]
      ring
    · change 2 * ((C + D) 0 1).re = 2 * (C 0 1).re + 2 * (D 0 1).re
      simp only [Matrix.add_apply, Complex.add_re]
      ring
    · change -2 * ((C + D) 0 1).im = -2 * (C 0 1).im + -2 * (D 0 1).im
      simp only [Matrix.add_apply, Complex.add_im]
      ring
  map_smul' a C := by
    ext i
    fin_cases i <;>
      dsimp <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      ring

/-- Extend the Jones action to the ambient real vector space. -/
noncomputable def stokesLinearMap (J : JonesMatrix) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := rawToStokes (J.mat * rawToCoherency v * J.matᴴ)
  map_add' v w := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' a v := by simp

/-- The real matrix in the standard Stokes coordinates. -/
noncomputable def toMuellerMat (J : JonesMatrix) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' J.stokesLinearMap

/-- Matrix multiplication agrees with the action on the physical cone. -/
lemma toMuellerMat_mulVec (J : JonesMatrix) (s : StokesVector) :
    J.toMuellerMat *ᵥ s.toVec = (J.actStokes s).toVec := by
  rw [toMuellerMat, LinearMap.toMatrix'_mulVec]
  rfl

/-- The `4 × 4` real Mueller matrix induced by a deterministic `JonesMatrix`. -/
noncomputable def toMueller (J : JonesMatrix) : MuellerMatrix where
  mat := J.toMuellerMat
  s0_nonneg := fun s => by
    rw [toMuellerMat_mulVec]
    exact (J.actStokes s).s0_nonneg
  stokes_ineq := fun s => by
    rw [toMuellerMat_mulVec]
    exact (J.actStokes s).stokes_ineq

@[simp]
lemma toMueller_smul (J : JonesMatrix) (s : StokesVector) :
    J.toMueller • s = J.actStokes s :=
  StokesVector.toVec_injective (by simp [toMueller, toMuellerMat_mulVec])

/-- The Jones–Mueller map intertwines the linear action on `JonesVector` with the
Mueller action on the induced `StokesVector`. -/
lemma toMueller_smul_toStokes (J : JonesMatrix) (v : JonesVector) :
    J.toMueller • v.toStokes = (J • v).toStokes := by
  simp [JonesVector.toStokes, actStokes, JonesMatrix.actCoherencyMatrix_toCoherencyMatrix]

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
  simp [mul_smul]

/-- The Jones–Mueller map as a multiplicative monoid homomorphism `JonesMatrix →* MuellerMatrix`. -/
noncomputable def toMuellerHom : JonesMatrix →* MuellerMatrix where
  toFun := toMueller
  map_one' := toMueller_one
  map_mul' := toMueller_mul

@[simp]
lemma toMuellerHom_apply (J : JonesMatrix) : toMuellerHom J = J.toMueller := rfl

/-- A unit-modulus global phase on a Jones matrix leaves its induced Mueller matrix unchanged. -/
lemma toMueller_globalPhase (c : ℂ) (hc : ‖c‖ = 1) (J : JonesMatrix) :
    (c • J).toMueller = J.toMueller := by
  apply MuellerMatrix.ext_smul
  intro s
  simp [actStokes_globalPhase c hc J s]

end JonesMatrix

end Optics
