/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Physlib.Mathematics.Tensors.Tensor
public import Physlib.Mathematics.ForMathlib.PiTensorProduct
/-!

# Bases of a tensor species

A basis of the vector space of every color of a species, dual under the contraction, and the basis
of tensors that it gives.

## i. Overview

A basis gives components. It is data on top of a species `S`, `B : S.DualBases basisIdx`, and
lemmas take it as an argument, as Mathlib's lemmas take a `Module.Basis`. Models define their
standard bases, such as `Lorentz.realBases d`. Every species has dual bases: Mathlib's dual basis
of any basis of the upper vector space, carried to the lower one by `S.toDual` (`dualBasesOf`). The
file defines
- `S.DualBases basisIdx`, a basis `B.basis c` of the vector space of every color, labelled by
  `basisIdx` of its kind, with the bases of `c` and `c.dual` dual through `S.toDual` (A);
- the contraction in components (B);
- `B.tensorBasis c`, the basis `e_μ ⊗ e^ν ⊗ …` of tensors, and the components of `Λ • T` for
  `Λ : G` (C).

For real Lorentz tensors `e_μ` is `Lorentz.Vector.basis` and `e^ν` is `Lorentz.CoVector.basis`,
labelled by `Fin 1 ⊕ Fin d`. The components of `T^μ_ν` are its coordinates in `e_μ ⊗ e^ν`, and
`(Λ • T)^μ_ν = Λ^μ_σ (Λ⁻¹)^τ_ν T^σ_τ`.

## ii. Key results

- `Species.DualBases` : a basis at every color, the bases of `c` and `c.dual` dual.
- `DualBases.contr_basis` : `e_μ` contracted with `e^ν` is `δ_μ^ν` at every color.
- `DualBases.basis_map_toDual` : the bases of `c` and `c.dual` are dual at every color.
- `Species.map_toDual_eq_dualBasis`, `Species.map_toDual_dual_eq_dualBasis` : bases with `e_μ`
  contracted with `e^ν` equal to `δ_μ^ν` are dual at both colors.
- `Species.dualBasesOf` : the dual bases of any upper bases.
- `DualBases.contr_tmul_eq_sum_basis` : the contraction in components.
- `DualBases.tensorBasis` : the basis of tensors, and `DualBases.tensorBasis_repr_smul` : the
  components of `Λ • T`.

## iii. Table of contents

- A. Bases of a species
- B. Components
- C. The basis of tensors

## iv. References

None.

-/

@[expose] public section

open TensorProduct

namespace Tensor.Species

variable {k : Type} [RCLike k] {G : Type} [Group G] {K : Type} {V : Color K → Type}
  [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)] {S : Species k G K V}

/-!

## A. Bases of a species

`B : S.DualBases basisIdx` gives a basis `B.basis c` of `V c` at every color `c`, labelled by
`basisIdx c.kind`, such as `Fin 1 ⊕ Fin d` for a Lorentz index. We write `e_μ` for the basis at
`⟨κ, up⟩` and `e^ν` for that at `⟨κ, down⟩`. As a species stores its action at every color and its
pairing for each kind, `B` stores its bases at every color and their duality for each kind. Read
through `S.toDual`, `e^ν` is Mathlib's `Module.Basis.dualBasis` of `e_μ` (`down_map_toDual`), and
the duality at every color follows (`basis_map_toDual`). A model gives its bases by cases on the
color and proves the duality from `e_μ` contracted with `e^ν` being `δ_μ^ν`
(`map_toDual_dual_eq_dualBasis`). Every species has dual bases: for a basis `b` of each
`V ⟨κ, up⟩`, `S.dualBasesOf b` takes `b.dualBasis` carried to `V ⟨κ, down⟩` by `S.toDual`.

Contracting with a basis vector gives a component (`contr_tmul_basis`, `contr_basis_tmul`), and
`e_μ` with `e^ν` gives `δ_μ^ν` (`contr_basis`).

Implementation note. These `simp` lemmas are stated at `B.basis c` for any `B`, so they compute at
every basis, a model's standard bases included. `contr_basis` has priority, so `simp` gives `δ_μ^ν`
as `if μ = ν then 1 else 0`, the form of Mathlib's `Module.Basis.dualBasis_apply_self`. They mark
their types `no_index`, as in `Species.lean` (A).

-/

variable (S) in
/-- A basis of the vector space of every color `c`, labelled by `basisIdx c.kind`, with the bases
of each kind dual: read through `S.toDual`, the basis `e^ν` of `⟨κ, down⟩` is Mathlib's dual basis
of the basis `e_μ` of `⟨κ, up⟩`. -/
structure DualBases (basisIdx : K → Type) [∀ κ, Finite (basisIdx κ)]
    [∀ κ, DecidableEq (basisIdx κ)] where
  /-- The basis of `V c`. -/
  basis (c : Color K) : Module.Basis (basisIdx c.kind) k (V c)
  /-- The bases of `⟨κ, up⟩` and `⟨κ, down⟩` are dual. -/
  down_map_toDual (κ : K) :
    (basis ⟨κ, .down⟩).map (S.toDual ⟨κ, .down⟩).toLinearEquiv = (basis ⟨κ, .up⟩).dualBasis

variable (S) in
/-- Bases `b` of `V c` and `b'` of `V c.dual` with `S.contr c (b μ ⊗ b' ν) = δ_μ^ν` are dual, read
through `S.toDual c`. -/
lemma map_toDual_eq_dualBasis {ι : Type} [Finite ι] [DecidableEq ι] (c : Color K)
    (b : Module.Basis ι k (V c)) (b' : Module.Basis ι k (V c.dual))
    (h : ∀ μ ν, S.contr c (b μ ⊗ₜ b' ν) = if μ = ν then 1 else 0) :
    b.map (S.toDual c).toLinearEquiv = b'.dualBasis :=
  Module.Basis.eq_of_apply_eq fun μ =>
    (curry (S.contr c).toLinearMap).flip.flip_apply_eq_dualBasis b' b
      (fun ν μ => (h μ ν).trans (if_congr eq_comm rfl rfl)) μ

variable (S) in
/-- Bases `b` of `V c` and `b'` of `V c.dual` with `S.contr c (b μ ⊗ b' ν) = δ_μ^ν` are dual, read
through `S.toDual c.dual`. -/
lemma map_toDual_dual_eq_dualBasis {ι : Type} [Finite ι] [DecidableEq ι] (c : Color K)
    (b : Module.Basis ι k (V c)) (b' : Module.Basis ι k (V c.dual))
    (h : ∀ μ ν, S.contr c (b μ ⊗ₜ b' ν) = if μ = ν then 1 else 0) :
    b'.map (S.toDual c.dual).toLinearEquiv = b.dualBasis :=
  S.map_toDual_eq_dualBasis c.dual b' b fun μ ν =>
    (S.contr_tmul_symm c.dual _ _).trans ((h ν μ).trans (if_congr eq_comm rfl rfl))

variable (S) in
/-- The dual bases of upper bases `b`: `b κ` at `⟨κ, up⟩`, and at `⟨κ, down⟩` Mathlib's dual basis
of `b κ`, carried to `V ⟨κ, down⟩` by `S.toDual`. -/
noncomputable def dualBasesOf {basisIdx : K → Type} [∀ κ, Finite (basisIdx κ)]
    [∀ κ, DecidableEq (basisIdx κ)] (b : (κ : K) → Module.Basis (basisIdx κ) k (V ⟨κ, .up⟩)) :
    S.DualBases basisIdx where
  basis
    | ⟨κ, .up⟩ => b κ
    | ⟨κ, .down⟩ => (b κ).dualBasis.map (S.toDual ⟨κ, .down⟩).toLinearEquiv.symm
  down_map_toDual κ := Module.Basis.eq_of_apply_eq fun _ =>
    (S.toDual ⟨κ, .down⟩).toLinearEquiv.apply_symm_apply _

namespace DualBases

variable {basisIdx : K → Type} [∀ κ, Finite (basisIdx κ)] [∀ κ, DecidableEq (basisIdx κ)]
  (B : S.DualBases basisIdx)

/-- The bases of `c` and `c.dual` are dual at every color, read through `S.toDual c`. -/
lemma basis_map_toDual : ∀ c : Color K,
    (B.basis c).map (S.toDual c).toLinearEquiv = (B.basis c.dual).dualBasis
  | ⟨κ, .down⟩ => B.down_map_toDual κ
  | ⟨κ, .up⟩ => S.map_toDual_eq_dualBasis ⟨κ, .up⟩ _ _ fun μ ν =>
    (congrArg (fun b => b ν (B.basis ⟨κ, .up⟩ μ)) (B.down_map_toDual κ)).trans
      ((B.basis ⟨κ, .up⟩).dualBasis_apply_self ν μ)

/-- Contracting `u` with the basis vector `ν` of `c.dual` gives the component `ν` of `u`, `u^ν` at
an upper color. -/
@[simp]
lemma contr_tmul_basis (c : Color K) (u : V c) (ν : basisIdx c.kind) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (S.contr c) (no_index (u ⊗ₜ B.basis c.dual ν)) =
      (B.basis c).repr u ν :=
  (S.contr_tmul_symm c _ _).trans <|
    (congrArg (fun b => b ν u) (B.basis_map_toDual c.dual)).trans ((B.basis c).dualBasis_apply ν u)

/-- Contracting the basis vector `μ` of `c` with `α` gives the component `μ` of `α`, `α_μ` at an
upper color. -/
@[simp]
lemma contr_basis_tmul (c : Color K) (μ : basisIdx c.kind) (α : V c.dual) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (S.contr c) (no_index (B.basis c μ ⊗ₜ α)) =
      (B.basis c.dual).repr α μ :=
  (S.contr_tmul_symm c _ _).trans (B.contr_tmul_basis c.dual α μ)

/-- The bases of `c` and `c.dual` are dual,
`S.contr c (B.basis c μ ⊗ B.basis c.dual ν) = if μ = ν then 1 else 0`. It has priority over
`contr_tmul_basis` and `contr_basis_tmul`, which give `δ_μ^ν` with the labels in either order. -/
@[simp high]
lemma contr_basis (c : Color K) (μ ν : basisIdx c.kind) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (S.contr c)
      (no_index (B.basis c μ ⊗ₜ B.basis c.dual ν)) = if μ = ν then 1 else 0 :=
  (B.contr_tmul_basis c _ ν).trans (by simp [Finsupp.single_apply])

/-!

## B. Components

The contraction is the sum `∑ μ, u^μ α_μ` (`contr_tmul_eq_sum_basis`).

-/

section Components

variable [∀ κ, Fintype (basisIdx κ)]

/-- The contraction in components, `S.contr c (u ⊗ α) = ∑ μ, u^μ α_μ`. -/
lemma contr_tmul_eq_sum_basis (c : Color K) (u : V c) (α : V c.dual) :
    S.contr c (u ⊗ₜ α) = ∑ μ, (B.basis c).repr u μ * (B.basis c.dual).repr α μ := by
  conv_lhs => rw [← (B.basis c.dual).sum_repr α]
  simp only [tmul_sum, tmul_smul, map_sum, map_smul, B.contr_tmul_basis, smul_eq_mul, mul_comm]

end Components

/-!

## C. The basis of tensors

`B.tensorBasis c` is Mathlib's `Basis.piTensorProduct` of the bases of the colors. Its vectors are
`e_μ ⊗ e^ν ⊗ …` (`tensorBasis_apply`) and the coordinates of a tensor `T` are its components
`T^μ_ν`. A pure tensor has product components (`tensorBasis_repr_pure`), and `Λ • T` takes one
matrix of `Λ` per index (`tensorBasis_repr_smul`).

-/

variable {ι : Type} {c : ι → Color K}

/-- The basis `e_μ ⊗ e^ν ⊗ …` of tensors, from Mathlib's `Basis.piTensorProduct`. -/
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

/-- `(Λ • T)^φ = ∑ ψ, (∏ i, M_i (φ i) (ψ i)) T^ψ`, where `φ` and `ψ` give one basis label per
index and `M_i` is the matrix of `Λ` at the index `i`. For `T^μ_ν` this is
`(Λ • T)^μ_ν = Λ^μ_σ (Λ⁻¹)^τ_ν T^σ_τ`. -/
lemma tensorBasis_repr_smul [∀ κ, Fintype (basisIdx κ)]
    [Fintype ι] [DecidableEq ι] (Λ : G) (T : Tensor S c) (φ : Π i, basisIdx (c i).kind) :
    (B.tensorBasis c).repr (Λ • T) φ = ∑ ψ, (∏ i, LinearMap.toMatrix (B.basis (c i))
      (B.basis (c i)) (S.rep (c i) Λ) (φ i) (ψ i)) *
        (B.tensorBasis c).repr T ψ := by
  rw [tensorBasis, Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, Tensor.linearEquiv_apply]
  rw [Tensor.ofTensor_smul_eq_piTprod, Representation.piTprod_apply]
  simp_rw [← PiTensorProduct.toMatrix_map_apply]
  exact congrFun (LinearMap.toMatrix_mulVec_repr _ _ (PiTensorProduct.map fun i => S.rep (c i) Λ)
    T.ofTensor).symm φ

end DualBases

end Tensor.Species
