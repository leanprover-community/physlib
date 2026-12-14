/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Physlib.Mathematics.Tensors.Tensor
/-!

# Dual bases of a tensor species

Dual bases of the vector spaces of a species, the components of vectors and tensors, and how the
components transform.

## i. Overview

A `Species.DualBases` for a species `S` chooses a basis `e_μ` of each upper space and its dual
basis `e^ν` of each lower space, labelled by `basisIdx κ` at the kind `κ`. Dual means
`e^ν(e_μ) = δ_μ^ν`. For real Lorentz tensors `e_μ` is `Lorentz.Vector.basis` and `e^ν` is
`Lorentz.CoVector.basis`, labelled by `Fin 1 ⊕ Fin d`.

The components `u^μ` of a vector and `α_ν` of a covector are their coordinates
`(B.basis c).repr u μ` in dual bases `B`, at the color `c`. Their contraction is `∑ μ, u^μ α_μ`.

The components `T^μ_ν` of a tensor are its coordinates in the product basis `e_μ ⊗ e^ν ⊗ …`.
Under `Λ` an upper index transforms with `Λ` and a lower index with `(Λ⁻¹)ᵀ`.

Dual bases are an explicit argument, as a `Module.Basis` is in Mathlib, because one tensor can be
read in several bases.

A concrete species builds its dual bases with `DualBases.ofBases` from the bases of its existing
vector spaces, such as `Lorentz.Vector.basis`.

Implementation note. The goal is that the general lemmas about dual bases are stated once, in this
file, and that `simp` applies them first. The lemmas of the concrete species apply after them.

A concrete species defines its bases as an `abbrev` for `DualBases.ofBases S b b' h`. Here `b κ` and
`b' κ` are its existing bases of the upper and lower spaces, and `h` is its lemma that their pairing
is `δ_μ^ν`. There are three layers of `simp` lemmas. The general lemmas of sections A and B are
stated on the basis vectors `B.basis c μ`. They turn the contraction of two basis vectors into
`δ_μ^ν`, and the contraction of a vector `u` with a basis vector into its component in `B`,
`(B.basis c).repr u μ`. The lemmas of section C are stated on `ofBases S b b' h` and turn its
components and matrices into those in `b` and `b'`. The lemmas of a concrete species are stated on
its existing bases, such as `Lorentz.Vector.basis`, and give the concrete components, such as `u μ`.
`simp` opens the `abbrev` but not the `def` `ofBases`, so it keeps the basis vectors for the general
lemmas.

## ii. Key results

- `Species.DualBases` : dual bases of a species.
- `Species.dualBases_of_contr` : bases with `e^ν(e_μ) = δ_μ^ν` are dual bases.
- `DualBases.contr_basis` : the contraction of basis vectors is `δ_μ^ν`, at every color.
- `DualBases.contr_eq_sum_repr` : `S.contr c u α = ∑ μ, u^μ α_μ`.
- `DualBases.toMatrix_dual` : at a lower index `Λ` acts by `(Λ⁻¹)ᵀ`.
- `DualBases.ofBases` : dual bases from a basis of each upper space and its dual basis of each
  lower space.
- `DualBases.repr_ofBases_up`, `DualBases.repr_ofBases_down`, `DualBases.toMatrix_ofBases_up` and
  `DualBases.toMatrix_ofBases_down` : components and matrices in `ofBases` are those of the given
  bases.
- `DualBases.tensorBasis` : the basis `e_μ ⊗ e^ν ⊗ …` of tensors.
- `DualBases.tensorBasis_repr_smul_eq_ite` : `(Λ • T)^μ_ν = Λ^μ_σ (Λ⁻¹)^τ_ν T^σ_τ`.

## iii. Table of contents

- A. Dual bases
- B. Components and matrices
- C. Dual bases from existing bases
- D. The basis of tensors

## iv. References

None.

-/

@[expose] public section

open TensorProduct

namespace Tensor.Species

variable {k : Type} [RCLike k] {G : Type} [Group G] {K : Type} {V : Color K → Type}
  [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)] {S : Species k G K V}

/-!

## A. Dual bases

`DualBases` is a basis `e_μ` of each upper space and its dual basis `e^ν` of each lower space.
`dualBases_of_contr` proves that two bases which contract to `δ_μ^ν` are dual. `contr_basis` proves
that the basis vectors of `DualBases` contract to `δ_μ^ν`, at every color.

-/

variable (S) in
/-- Dual bases of the vector spaces of `S`. At each kind `κ` there is a basis `e_μ` of the upper
space and its dual basis `e^ν` of the lower space, both labelled by `basisIdx κ`. -/
structure DualBases (basisIdx : K → Type) where
  /-- The basis of `V c`, `e_μ` at `⟨κ, up⟩` and `e^ν` at `⟨κ, down⟩`. -/
  basis (c : Color K) : Module.Basis (basisIdx c.kind) k (V c)
  /-- `e^ν` and `e_μ` are dual bases, Mathlib's `Module.DualBases`, with `e_μ` read as a linear form
  through `S.contr ⟨κ, up⟩`. -/
  dual (κ : K) : Module.DualBases (basis ⟨κ, .down⟩)
    fun μ => (S.contr ⟨κ, .up⟩).toPerfPair (basis ⟨κ, .up⟩ μ)

variable (S) in
/-- If `S.contr ⟨κ, up⟩ (b μ) (b' ν) = δ_μ^ν`, then `b'` and `b` are dual bases, Mathlib's
`Module.DualBases`. -/
lemma dualBases_of_contr (κ : K) {ι : Type} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι k (V ⟨κ, .up⟩)) (b' : Module.Basis ι k (V ⟨κ, .down⟩))
    (h : ∀ μ ν, S.contr ⟨κ, .up⟩ (b μ) (b' ν) = if μ = ν then 1 else 0) :
    Module.DualBases b' fun μ => (S.contr ⟨κ, .up⟩).toPerfPair (b μ) where
  eval_same μ := (h μ μ).trans (ite_eq_left rfl)
  eval_of_ne μ ν hne := (h μ ν).trans (ite_eq_right hne)
  total {m₁ m₂} hm := (S.toDual ⟨κ, .down⟩).toLinearEquiv.injective <| b.ext hm

namespace DualBases

variable {basisIdx : K → Type} (B : S.DualBases basisIdx)

section

variable [∀ κ, DecidableEq (basisIdx κ)]

/-- The field `dual` in the form `e^ν(e_μ) = if μ = ν then 1 else 0`, as the contraction at the
upper color. -/
lemma contr_basis_up (κ : K) (μ ν : basisIdx κ) :
    S.contr ⟨κ, .up⟩ (B.basis ⟨κ, .up⟩ μ) (B.basis ⟨κ, .down⟩ ν) = if μ = ν then 1 else 0 := by
  split_ifs with h
  · exact h ▸ (B.dual κ).eval_same μ
  · exact (B.dual κ).eval_of_ne h

/-- The contraction of basis vectors is `δ_μ^ν`, at every color. -/
-- `high`, so that two basis vectors give `δ_μ^ν` before `contr_basis_right` and
-- `contr_basis_left` apply
@[simp high]
lemma contr_basis : ∀ (c : Color K) (μ ν : basisIdx c.kind),
    -- `no_index`, as `simp` does not match `c.dual` with a written color such as `.down`
    S.contr c (B.basis c μ) (no_index (B.basis c.dual ν)) = if μ = ν then 1 else 0
  | ⟨κ, .up⟩, μ, ν => B.contr_basis_up κ μ ν
  | ⟨κ, .down⟩, μ, ν => (B.contr_basis_up κ ν μ).trans (if_congr eq_comm rfl rfl)

section

variable [∀ κ, Finite (basisIdx κ)]

/-- The basis vectors `e_μ` of `c`, as linear forms `α ↦ S.contr c e_μ α`, are Mathlib's dual basis
`Module.Basis.dualBasis` of the basis of `c.dual`. -/
lemma basis_map_toDual (c : Color K) :
    (B.basis c).map (S.toDual c).toLinearEquiv = (B.basis c.dual).dualBasis :=
  Module.Basis.eq_of_apply_eq fun μ =>
    (S.contr c).flip.flip_apply_eq_dualBasis (B.basis c.dual) (B.basis c)
      (fun ν μ => (B.contr_basis c μ ν).trans (if_congr eq_comm rfl rfl)) μ

end

end

/-!

## B. Components and matrices

The components `u^μ` of a vector `u` are its coordinates `(B.basis c).repr u μ`. The contraction of
`u` with the basis covector `e^ν` is `u^ν`. The contraction of a vector and a covector is
`∑ μ, u^μ α_μ`. An element `Λ` of the group `G` acts at a lower index by `(Λ⁻¹)ᵀ`, the transpose of
the inverse of its matrix at an upper index.

-/

section

variable [∀ κ, DecidableEq (basisIdx κ)]

section

variable [∀ κ, Finite (basisIdx κ)]

/-- The contraction of `u` with the basis vector `ν` of `c.dual` is its component `ν`, such as `u^ν`
for a vector. -/
@[simp]
lemma contr_basis_right (c : Color K) (u : V c) (ν : basisIdx c.kind) :
    -- `no_index`, as `simp` does not match `c.dual` with a written color such as `.down`
    S.contr c u (no_index (B.basis c.dual ν)) = (B.basis c).repr u ν :=
  (S.contr_symm c _ _).trans <|
    (congrArg (fun b => b ν u) (B.basis_map_toDual c.dual)).trans ((B.basis c).dualBasis_apply ν u)

/-- The contraction of the basis vector `μ` of `c` with `α` is the component `μ` of `α`, such as
`α_μ` for a covector. -/
@[simp]
lemma contr_basis_left (c : Color K) (μ : basisIdx c.kind) (α : V c.dual) :
    S.contr c (B.basis c μ) α = (B.basis c.dual).repr α μ :=
  (S.contr_symm c _ _).trans (B.contr_basis_right c.dual α μ)

end

section Components

variable [∀ κ, Fintype (basisIdx κ)]

/-- The contraction in components, `S.contr c u α = ∑ μ, u^μ α_μ`. -/
lemma contr_eq_sum_repr (c : Color K) (u : V c) (α : V c.dual) :
    S.contr c u α = ∑ μ, (B.basis c).repr u μ * (B.basis c.dual).repr α μ := by
  conv_lhs => rw [← (B.basis c.dual).sum_repr α]
  simp only [map_sum, map_smul, B.contr_basis_right, smul_eq_mul, mul_comm]

/-- A lower index transforms with `(Λ⁻¹)ᵀ`. The matrix of `Λ` on `c.dual` is the transpose of the
matrix of `Λ⁻¹` on `c`. -/
lemma toMatrix_dual (c : Color K) (Λ : G) :
    LinearMap.toMatrix (B.basis c.dual) (B.basis c.dual) (S.rep c.dual Λ) =
      (LinearMap.toMatrix (B.basis c) (B.basis c) (S.rep c Λ⁻¹)).transpose := by
  ext μ ν
  rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    ← B.contr_basis_left c μ, S.contr_rep, B.contr_basis_right]

/-- At an upper color the matrix of `Λ` is the vector matrix `Λ^μ_ν`. At a lower color it is
`(Λ⁻¹)^ν_μ`, the vector matrix of `Λ⁻¹` with its indices swapped. This gives the transformation law
of tensors in index notation. -/
lemma toMatrix_rep_eq_ite (c : Color K) (Λ : G) (μ ν : basisIdx c.kind) :
    LinearMap.toMatrix (B.basis c) (B.basis c) (S.rep c Λ) μ ν =
      if c.variance = .up then
        LinearMap.toMatrix (B.basis ⟨c.kind, .up⟩) (B.basis ⟨c.kind, .up⟩)
          (S.rep ⟨c.kind, .up⟩ Λ) μ ν
      else
        LinearMap.toMatrix (B.basis ⟨c.kind, .up⟩) (B.basis ⟨c.kind, .up⟩)
          (S.rep ⟨c.kind, .up⟩ Λ⁻¹) ν μ := by
  obtain ⟨κ, v⟩ := c
  cases v
  · rfl
  · exact congrFun (congrFun (B.toMatrix_dual ⟨κ, .up⟩ Λ) μ) ν

end Components

end

/-!

## C. Dual bases from existing bases

`ofBases S b b' h` builds dual bases from the existing bases `b κ` of the upper spaces and `b' κ` of
the lower spaces of a concrete species. Its bases are `b` and `b'` by `rfl`, so no new bases have to
be proved equal to the existing ones, such as `Lorentz.Vector.basis`. The general lemmas of sections
A and B end with components and matrices in any dual bases `B`. The lemmas of this section turn
these, for `B = ofBases S b b' h`, into components and matrices in `b` and `b'`. They are `simp`
lemmas. `basis_ofBases_up` and `basis_ofBases_down` state the equality of the basis vectors. They
are not `simp` lemmas, because `simp` would then rewrite the basis vectors before the general lemmas
apply.

-/

variable (S) in
/-- Dual bases from bases `b κ` of the upper spaces and `b' κ` of the lower spaces, where `h` says
their pairing is `δ_μ^ν`. -/
def ofBases [∀ κ, Finite (basisIdx κ)] [∀ κ, DecidableEq (basisIdx κ)]
    (b : ∀ κ, Module.Basis (basisIdx κ) k (V ⟨κ, .up⟩))
    (b' : ∀ κ, Module.Basis (basisIdx κ) k (V ⟨κ, .down⟩))
    (h : ∀ κ μ ν, S.pairing κ (b κ μ ⊗ₜ b' κ ν) = if μ = ν then 1 else 0) :
    S.DualBases basisIdx where
  basis
    | ⟨κ, .up⟩ => b κ
    | ⟨κ, .down⟩ => b' κ
  dual κ := S.dualBases_of_contr κ (b κ) (b' κ) (h κ)

section ofBases

variable [∀ κ, DecidableEq (basisIdx κ)] {b : ∀ κ, Module.Basis (basisIdx κ) k (V ⟨κ, .up⟩)}
  {b' : ∀ κ, Module.Basis (basisIdx κ) k (V ⟨κ, .down⟩)}
  {h : ∀ κ μ ν, S.pairing κ (b κ μ ⊗ₜ b' κ ν) = if μ = ν then 1 else 0}

section

variable [∀ κ, Finite (basisIdx κ)]

/-- The basis vector `μ` at `⟨κ, up⟩` in `ofBases S b b' h` is `b κ μ`. -/
lemma basis_ofBases_up (κ : K) (μ : basisIdx κ) :
    (ofBases S b b' h).basis ⟨κ, .up⟩ μ = b κ μ := rfl

/-- The basis vector `μ` at `⟨κ, down⟩` in `ofBases S b b' h` is `b' κ μ`. -/
lemma basis_ofBases_down (κ : K) (μ : basisIdx κ) :
    (ofBases S b b' h).basis ⟨κ, .down⟩ μ = b' κ μ := rfl

/-- The components at `⟨κ, up⟩` in `ofBases S b b' h` are the components in `b κ`. -/
@[simp]
lemma repr_ofBases_up (κ : K) (u : V ⟨κ, .up⟩) (μ : basisIdx κ) :
    ((ofBases S b b' h).basis ⟨κ, .up⟩).repr u μ = (b κ).repr u μ := rfl

/-- The components at `⟨κ, down⟩` in `ofBases S b b' h` are the components in `b' κ`. -/
@[simp]
lemma repr_ofBases_down (κ : K) (α : V ⟨κ, .down⟩) (μ : basisIdx κ) :
    ((ofBases S b b' h).basis ⟨κ, .down⟩).repr α μ = (b' κ).repr α μ := rfl

end

/-- The matrix of a linear map `f` of `V ⟨κ, up⟩` in `ofBases S b b' h` is its matrix in `b κ`. -/
@[simp]
lemma toMatrix_ofBases_up [∀ κ, Fintype (basisIdx κ)] (κ : K) (f : V ⟨κ, .up⟩ →ₗ[k] V ⟨κ, .up⟩) :
    LinearMap.toMatrix ((ofBases S b b' h).basis ⟨κ, .up⟩) ((ofBases S b b' h).basis ⟨κ, .up⟩) f =
      LinearMap.toMatrix (b κ) (b κ) f := rfl

/-- The matrix of a linear map `f` of `V ⟨κ, down⟩` in `ofBases S b b' h` is its matrix in
`b' κ`. -/
@[simp]
lemma toMatrix_ofBases_down [∀ κ, Fintype (basisIdx κ)] (κ : K)
    (f : V ⟨κ, .down⟩ →ₗ[k] V ⟨κ, .down⟩) :
    LinearMap.toMatrix ((ofBases S b b' h).basis ⟨κ, .down⟩)
      ((ofBases S b b' h).basis ⟨κ, .down⟩) f = LinearMap.toMatrix (b' κ) (b' κ) f := rfl

end ofBases

/-!

## D. The basis of tensors

`tensorBasis` is the basis of `Tensor S c` whose vectors are the pure tensors `e_μ ⊗ e^ν ⊗ …`. The
components `T^μ_ν` of a tensor `T` are its coordinates in this basis. The components of a pure
tensor are products, `(u ⊗ α)^μ_ν = u^μ α_ν`. Under `Λ` the components transform as
`(Λ • T)^μ_ν = Λ^μ_σ (Λ⁻¹)^τ_ν T^σ_τ`.

-/

variable {ι : Type} {c : ι → Color K}

/-- The basis of `Tensor S c` whose vectors are the pure tensors `e_μ ⊗ e^ν ⊗ …`. A basis tensor is
labelled by one index value at each position. The indices may be of different kinds, such as the
Lorentz index `μ` and the Weyl indices `α` and `β̇` of the Pauli matrices `σ^μ_{α β̇}`, labelled by
`(μ, α, β̇)`. It is Mathlib's `Basis.piTensorProduct` of the bases `B.basis (c i)`. -/
noncomputable def tensorBasis [Finite ι] (c : ι → Color K) :
    Module.Basis (Π i, basisIdx (c i).kind) k (Tensor S c) :=
  (Basis.piTensorProduct fun i => B.basis (c i)).map (Tensor.linearEquiv S c).symm

/-- A basis tensor is the pure tensor of basis vectors, `e_μ ⊗ e^ν ⊗ …`. -/
@[simp]
lemma tensorBasis_apply [Finite ι] (x : Π i, basisIdx (c i).kind) :
    B.tensorBasis c x = S.pure fun i => B.basis (c i) (x i) := by
  rw [tensorBasis, Module.Basis.map_apply, Basis.piTensorProduct_apply]
  rfl

/-- The components of a pure tensor are products, `(u ⊗ α)^μ_ν = u^μ α_ν`. -/
@[simp]
lemma tensorBasis_repr_pure [Fintype ι] (f : Π i, V (c i))
    (x : Π i, basisIdx (c i).kind) :
    (B.tensorBasis c).repr (S.pure f) x = ∏ i, (B.basis (c i)).repr (f i) (x i) := by
  rw [tensorBasis, Module.Basis.map_repr]
  exact Basis.piTensorProduct_repr_tprod_apply _ _ _

/-- Each index of a tensor transforms with the matrix of `Λ` on its own space. In components,
`(Λ • T)^φ = ∑ ψ, (∏ i, M_i (φ i) (ψ i)) T^ψ`, where `M_i` is the matrix of `Λ` at the color `c i`.
`tensorBasis_repr_smul_eq_ite` writes each `M_i` with the vector matrix, as in index notation. -/
lemma tensorBasis_repr_smul [∀ κ, Fintype (basisIdx κ)] [∀ κ, DecidableEq (basisIdx κ)]
    [Fintype ι] [DecidableEq ι] (Λ : G) (T : Tensor S c) (φ : Π i, basisIdx (c i).kind) :
    (B.tensorBasis c).repr (Λ • T) φ =
      ∑ ψ, (∏ i, LinearMap.toMatrix (B.basis (c i)) (B.basis (c i)) (S.rep (c i) Λ) (φ i) (ψ i)) *
        (B.tensorBasis c).repr T ψ := by
  rw [tensorBasis, Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, Tensor.linearEquiv_apply]
  rw [Tensor.ofTensor_smul_eq_piTprod, Representation.piTprod_apply,
    ← LinearMap.toMatrix_mulVec_repr (Basis.piTensorProduct fun i => B.basis (c i))
      (Basis.piTensorProduct fun i => B.basis (c i))]
  simp [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply]

/-- The components transform as `(Λ • T)^μ_ν = Λ^μ_σ (Λ⁻¹)^τ_ν T^σ_τ`. An upper index transforms
with the vector matrix `Λ^μ_σ`, and a lower index with `(Λ⁻¹)^τ_ν`. This is `tensorBasis_repr_smul`
in index notation. -/
lemma tensorBasis_repr_smul_eq_ite [∀ κ, Fintype (basisIdx κ)] [∀ κ, DecidableEq (basisIdx κ)]
    [Fintype ι] [DecidableEq ι] (Λ : G) (T : Tensor S c) (φ : Π i, basisIdx (c i).kind) :
    (B.tensorBasis c).repr (Λ • T) φ =
      ∑ ψ, (∏ i, if (c i).variance = .up then
          LinearMap.toMatrix (B.basis ⟨(c i).kind, .up⟩) (B.basis ⟨(c i).kind, .up⟩)
            (S.rep ⟨(c i).kind, .up⟩ Λ) (φ i) (ψ i)
        else
          LinearMap.toMatrix (B.basis ⟨(c i).kind, .up⟩) (B.basis ⟨(c i).kind, .up⟩)
            (S.rep ⟨(c i).kind, .up⟩ Λ⁻¹) (ψ i) (φ i)) * (B.tensorBasis c).repr T ψ := by
  rw [B.tensorBasis_repr_smul]
  exact Finset.sum_congr rfl fun ψ _ => congrArg (· * _) <|
    Finset.prod_congr rfl fun i _ => B.toMatrix_rep_eq_ite (c i) Λ (φ i) (ψ i)

end DualBases

end Tensor.Species
