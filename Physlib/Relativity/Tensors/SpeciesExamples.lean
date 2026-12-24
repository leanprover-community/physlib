/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Species
public import Physlib.Relativity.Tensors.ComplexTensor.Species
/-!

# Examples of the Lorentz species

Tests of the real and complex Lorentz species.

## i. Overview

Each test fails if its guarantee breaks.

Section A tests the real Lorentz species: tensors of the two colors have different types, the
lemmas of the species rewrite its operations, and each of its `simp` lemmas fires at a written-out
color. Section B tests the complex Lorentz species in the same way, also with indices of different
kinds.

## ii. Key results

None. The file holds tests only.

## iii. Table of contents

- A. The real Lorentz species
- B. The complex Lorentz species

## iv. References

None.

-/

@[expose] public section

/-!

## A. The real Lorentz species

`Lorentz.Vector d` and `Lorentz.CoVector d` are distinct structures, so Lean rejects a vector where
a covector is expected. Plain `simp` computes contractions with basis vectors, at `realBases d` and
at other bases, and `simp +instances` computes components.

-/

namespace Lorentz

open TensorProduct

variable {d : ℕ}

-- The species is an `abbrev`, so `rw` sees its representation at `.up` as `Vector.rep`.
example (Λ : LorentzGroup d) (u : Vector d) (μ : Fin 1 ⊕ Fin d) :
    (realSpecies d).rep ⟨(), .up⟩ Λ u μ = ∑ ν, Λ.1 μ ν • u ν := by
  rw [Vector.rep_apply_eq_sum]

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (v : Vector d) : CoVector d := v

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (α : CoVector d) : Vector d := α

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (t : Tensor (realSpecies d) ![.up]) : Tensor (realSpecies d) ![.down] := t

-- The contraction at `up` rewrites to `Lorentz.Vector.contract`.
example (u : Vector d) (α : CoVector d) :
    (realSpecies d).contr .up (u ⊗ₜ α) = ∑ μ, u μ * α μ := by
  rw [realSpecies_contr_up_tmul, Vector.contract_tmul]

-- `toDual_apply` fires at the species.
example (u : Vector d) (α : CoVector d) :
    (realSpecies d).toDual .up u α = (realSpecies d).contr .up (u ⊗ₜ α) := by
  simp

-- `e_μ` contracted with `α` is `α_μ`.
example (μ : Fin 1 ⊕ Fin d) (α : CoVector d) :
    (realSpecies d).contr .up ((realBases d).basis .up μ ⊗ₜ α) = α μ := by
  simp

-- `contr_tmul_symm` rewrites from the side of `c.dual`, through the hints of `Color.lean`.
example (u : Vector d) (α : CoVector d) :
    (realSpecies d).contr .down (α ⊗ₜ u) = (realSpecies d).contr .up (u ⊗ₜ α) := by
  rw [← (realSpecies d).contr_tmul_symm]

-- The components of `u ⊗ α` and of `Λ • (u ⊗ α)`, by `simp +instances`.
example (u : Vector d) (α : CoVector d) (μ ν : Fin 1 ⊕ Fin d) :
    ((realBases d).tensorBasis ![.up, .down]).repr
      ((realSpecies d).pure (c := ![.up, .down]) fun | 0 => u | 1 => α) ![μ, ν] = u μ * α ν := by
  simp +instances [Fin.prod_univ_two]

example (Λ : LorentzGroup d) (u : Vector d) (α : CoVector d) (μ ν : Fin 1 ⊕ Fin d) :
    ((realBases d).tensorBasis ![.up, .down]).repr
      (Λ • (realSpecies d).pure (c := ![.up, .down]) fun | 0 => u | 1 => α) ![μ, ν] =
      (∑ σ, Λ.1 μ σ * u σ) * ∑ τ, (Λ⁻¹).1 τ ν * α τ := by
  simp +instances [Vector.rep_apply_eq_sum, CoVector.rep_apply_eq_sum, Fin.prod_univ_two]

-- The components of `Λ • T` for any `T^μ_ν`, `(Λ • T)^μ_ν = Λ^μ_σ (Λ⁻¹)^τ_ν T^σ_τ`, from
-- `tensorBasis_repr_smul`.
example (Λ : LorentzGroup d) (T : Tensor (realSpecies d) ![.up, .down]) (μ ν : Fin 1 ⊕ Fin d) :
    ((realBases d).tensorBasis ![.up, .down]).repr (Λ • T) ![μ, ν] =
      ∑ σ, ∑ τ, Λ.1 μ σ * (Λ⁻¹).1 τ ν *
        ((realBases d).tensorBasis ![.up, .down]).repr T ![σ, τ] := by
  rw [(realBases d).tensorBasis_repr_smul,
    ← (piFinTwoEquiv fun _ => Fin 1 ⊕ Fin d).symm.sum_comp, Fintype.sum_prod_type]
  simp +instances [-Fintype.sum_sum_type, Fin.prod_univ_two, mul_assoc, LorentzGroup.coe_inv,
    Matrix.transpose_apply]
  rfl

-- With other bases than `realBases d`, the lemmas of `Basis.lean` give the components and `δ` at
-- the upper color before the contraction lemma of the species fires.
example (B : (realSpecies d).DualBases fun _ => Fin 1 ⊕ Fin d) (u : Vector d)
    (ν : Fin 1 ⊕ Fin d) :
    (realSpecies d).contr ⟨(), .up⟩ (u ⊗ₜ B.basis ⟨(), .down⟩ ν) =
      (B.basis ⟨(), .up⟩).repr u ν := by
  simp

example (B : (realSpecies d).DualBases fun _ => Fin 1 ⊕ Fin d) (μ ν : Fin 1 ⊕ Fin d) :
    (realSpecies d).contr ⟨(), .up⟩ (B.basis ⟨(), .up⟩ μ ⊗ₜ B.basis ⟨(), .down⟩ ν) =
      if μ = ν then 1 else 0 := by
  simp

-- Each `simp` lemma of the species fires under plain `simp` at a written-out color.
example (u : Vector d) (α : CoVector d) :
    (realSpecies d).contr .up (u ⊗ₜ α) = Vector.contract (u ⊗ₜ α) := by simp
example (α : CoVector d) (u : Vector d) :
    (realSpecies d).contr .down (α ⊗ₜ u) = CoVector.contract (α ⊗ₜ u) := by simp
example (u : Vector d) (μ : Fin 1 ⊕ Fin d) : ((realBases d).basis .up).repr u μ = u μ := by simp
example (α : CoVector d) (μ : Fin 1 ⊕ Fin d) :
    ((realBases d).basis .down).repr α μ = α μ := by simp
example (Λ : LorentzGroup d) : LinearMap.toMatrix ((realBases d).basis .up)
    ((realBases d).basis .up) ((realSpecies d).rep .up Λ) = Λ.1 := by simp
example (Λ : LorentzGroup d) : LinearMap.toMatrix ((realBases d).basis .down)
    ((realBases d).basis .down) ((realSpecies d).rep .down Λ) = Λ.1⁻¹.transpose := by simp

end Lorentz

/-!

## B. The complex Lorentz species

The six vector spaces are distinct structures, so tensors of different kinds or colors have
different types. The tests follow those of A, also with indices of different kinds.

-/

namespace Lorentz

open TensorProduct MatrixGroups Fermion

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (t : Tensor complexSpecies ![⟨ComplexKind.leftHanded, .up⟩]) :
    Tensor complexSpecies ![⟨ComplexKind.rightHanded, .up⟩] := t

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (t : Tensor complexSpecies ![⟨ComplexKind.leftHanded, .up⟩]) :
    Tensor complexSpecies ![⟨ComplexKind.leftHanded, .down⟩] := t

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (t : Tensor complexSpecies ![⟨ComplexKind.vec, .up⟩]) :
    Tensor complexSpecies ![⟨ComplexKind.vec, .down⟩] := t

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (t : Tensor complexSpecies ![⟨ComplexKind.rightHanded, .up⟩]) :
    Tensor complexSpecies ![⟨ComplexKind.rightHanded, .down⟩] := t

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (t : Tensor complexSpecies ![⟨ComplexKind.leftHanded, .down⟩]) :
    Tensor complexSpecies ![⟨ComplexKind.rightHanded, .up⟩] := t

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (ψ : LeftHandedWeyl) : RightHandedWeyl := ψ

-- `e_a` contracted with `φ` is `φ^a`.
example (a : Fin 2) (φ : DualLeftHandedWeyl) :
    complexSpecies.contr ⟨.leftHanded, .up⟩ (complexBases.basis ⟨.leftHanded, .up⟩ a ⊗ₜ φ) =
      φ.val a := by
  simp

-- The matrix of `M` on left-handed Weyl fermions.
example (M : SL(2,ℂ)) (a b : Fin 2) :
    LinearMap.toMatrix (complexBases.basis ⟨.leftHanded, .up⟩)
      (complexBases.basis ⟨.leftHanded, .up⟩) (complexSpecies.rep ⟨.leftHanded, .up⟩ M) a b =
        M.1 a b := by
  simp

-- The components of a tensor with a left-handed Weyl index and a vector index, `ψ_a w_μ`.
example (ψ : LeftHandedWeyl) (w : ComplexCoVector) (a : Fin 2) (μ : Fin 1 ⊕ Fin 3) :
    (complexBases.tensorBasis ![⟨ComplexKind.leftHanded, .up⟩, ⟨ComplexKind.vec, .down⟩]).repr
      (complexSpecies.pure (c := ![⟨ComplexKind.leftHanded, .up⟩, ⟨ComplexKind.vec, .down⟩])
        fun | 0 => ψ | 1 => w) (fun | 0 => a | 1 => μ) = ψ.val a * w.val μ := by
  simp +instances [Fin.prod_univ_two]

-- The components of `M • (ψ ⊗ w)`, `M_a^b ψ_b (Λ(M)⁻¹)^ν_μ w_ν`.
example (M : SL(2,ℂ)) (ψ : LeftHandedWeyl) (w : ComplexCoVector) (a : Fin 2)
    (μ : Fin 1 ⊕ Fin 3) :
    (complexBases.tensorBasis ![⟨ComplexKind.leftHanded, .up⟩, ⟨ComplexKind.vec, .down⟩]).repr
      (M • complexSpecies.pure (c := ![⟨ComplexKind.leftHanded, .up⟩, ⟨ComplexKind.vec, .down⟩])
        fun | 0 => ψ | 1 => w) (fun | 0 => a | 1 => μ) =
      (∑ b, M.1 a b * ψ.val b) *
        ∑ ν, (LorentzGroup.toComplex (SL2C.toLorentzGroup M))⁻¹ ν μ * w.val ν := by
  simp +instances [LeftHandedWeyl.rep_apply, ComplexCoVector.SL2CRep_val, Matrix.mulVec,
    dotProduct, Fin.prod_univ_two]

-- With other bases than `complexBases`, the lemmas of `Basis.lean` give the components at an upper
-- color before the contraction lemma of the species fires.
example (B : complexSpecies.DualBases ComplexKind.basisIdx) (ψ : LeftHandedWeyl)
    (ν : ComplexKind.basisIdx .leftHanded) :
    complexSpecies.contr ⟨.leftHanded, .up⟩ (ψ ⊗ₜ B.basis ⟨.leftHanded, .down⟩ ν) =
      (B.basis ⟨.leftHanded, .up⟩).repr ψ ν := by
  simp

-- Each `simp` lemma of the species fires under plain `simp` at a written-out color.
example (u : ComplexVector) (α : ComplexCoVector) :
    complexSpecies.contr ⟨.vec, .up⟩ (u ⊗ₜ α) = ComplexVector.contr (u ⊗ₜ α) := by simp
example (ψ : LeftHandedWeyl) (φ : DualLeftHandedWeyl) :
    complexSpecies.contr ⟨.leftHanded, .up⟩ (ψ ⊗ₜ φ) = LeftHandedWeyl.contr (ψ ⊗ₜ φ) := by simp
example (ψ : RightHandedWeyl) (φ : DualRightHandedWeyl) :
    complexSpecies.contr ⟨.rightHanded, .up⟩ (ψ ⊗ₜ φ) = RightHandedWeyl.contr (ψ ⊗ₜ φ) := by simp
example (α : ComplexCoVector) (u : ComplexVector) :
    complexSpecies.contr ⟨.vec, .down⟩ (α ⊗ₜ u) = ComplexCoVector.contr (α ⊗ₜ u) := by simp
example (φ : DualLeftHandedWeyl) (ψ : LeftHandedWeyl) :
    complexSpecies.contr ⟨.leftHanded, .down⟩ (φ ⊗ₜ ψ) = DualLeftHandedWeyl.contr (φ ⊗ₜ ψ) := by
  simp
example (φ : DualRightHandedWeyl) (ψ : RightHandedWeyl) :
    complexSpecies.contr ⟨.rightHanded, .down⟩ (φ ⊗ₜ ψ) = DualRightHandedWeyl.contr (φ ⊗ₜ ψ) := by
  simp

example (u : ComplexVector) (μ : ComplexKind.basisIdx .vec) :
    (complexBases.basis ⟨.vec, .up⟩).repr u μ = u.val μ := by simp
example (α : ComplexCoVector) (μ : ComplexKind.basisIdx .vec) :
    (complexBases.basis ⟨.vec, .down⟩).repr α μ = α.val μ := by simp
example (u : LeftHandedWeyl) (μ : ComplexKind.basisIdx .leftHanded) :
    (complexBases.basis ⟨.leftHanded, .up⟩).repr u μ = u.val μ := by simp
example (α : DualLeftHandedWeyl) (μ : ComplexKind.basisIdx .leftHanded) :
    (complexBases.basis ⟨.leftHanded, .down⟩).repr α μ = α.val μ := by simp
example (u : RightHandedWeyl) (μ : ComplexKind.basisIdx .rightHanded) :
    (complexBases.basis ⟨.rightHanded, .up⟩).repr u μ = u.val μ := by simp
example (α : DualRightHandedWeyl) (μ : ComplexKind.basisIdx .rightHanded) :
    (complexBases.basis ⟨.rightHanded, .down⟩).repr α μ = α.val μ := by simp

example (M : SL(2,ℂ)) : LinearMap.toMatrix (complexBases.basis ⟨.vec, .up⟩)
    (complexBases.basis ⟨.vec, .up⟩) (complexSpecies.rep ⟨.vec, .up⟩ M) =
      LorentzGroup.toComplex (SL2C.toLorentzGroup M) := by simp
example (M : SL(2,ℂ)) : LinearMap.toMatrix (complexBases.basis ⟨.vec, .down⟩)
    (complexBases.basis ⟨.vec, .down⟩) (complexSpecies.rep ⟨.vec, .down⟩ M) =
      (LorentzGroup.toComplex (SL2C.toLorentzGroup M))⁻¹.transpose := by simp
example (M : SL(2,ℂ)) : LinearMap.toMatrix (complexBases.basis ⟨.leftHanded, .up⟩)
    (complexBases.basis ⟨.leftHanded, .up⟩) (complexSpecies.rep ⟨.leftHanded, .up⟩ M) = M.1 := by
  simp
example (M : SL(2,ℂ)) : LinearMap.toMatrix (complexBases.basis ⟨.leftHanded, .down⟩)
    (complexBases.basis ⟨.leftHanded, .down⟩) (complexSpecies.rep ⟨.leftHanded, .down⟩ M) =
      (M.1⁻¹).transpose := by simp
example (M : SL(2,ℂ)) : LinearMap.toMatrix (complexBases.basis ⟨.rightHanded, .up⟩)
    (complexBases.basis ⟨.rightHanded, .up⟩) (complexSpecies.rep ⟨.rightHanded, .up⟩ M) =
      M.1.map star := by simp
example (M : SL(2,ℂ)) : LinearMap.toMatrix (complexBases.basis ⟨.rightHanded, .down⟩)
    (complexBases.basis ⟨.rightHanded, .down⟩) (complexSpecies.rep ⟨.rightHanded, .down⟩ M) =
      (M.1⁻¹).conjTranspose := by simp

end Lorentz
