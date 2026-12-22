/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Physlib.Mathematics.Tensors.Species
public import Mathlib.Tactic.Linter.Style
/-!

# Tensors of a species

The tensors `Tensor S c` of a species `S` with colors `c : ι → Color K`, and the group action on
them index by index.

## i. Overview

`Tensor S c` is the vector space of tensors of a species `S` with one index for each `i : ι`, of
color `c i`. It is built on Mathlib's tensor product `⨂[k] i, V (c i)` of the vector spaces of the
colors, for any index type `ι` (A). The file defines
- `Tensor S c`, a structure around `⨂[k] i, V (c i)`, with its vector space structure (A);
- `Tensor.rep S c`, the action of `G` that transforms each index by the representation of its
  color, and the action `Λ • T` (B);
- `S.pure`, the pure tensors `⨂ₜ i, f i`, a multilinear map from Mathlib's
  `PiTensorProduct.tprod`, with the action of `G` on them (C).

For a real Lorentz tensor `T^μ_ν`, the index type has the two elements `μ` and `ν`, with
`c μ = .up` and `c ν = .down`, and `Tensor S c` is the tensor product of `Lorentz.Vector d` and
`Lorentz.CoVector d`. A vector `u` and a covector `α` give the pure tensor `u ⊗ α`, and
`Λ • (u ⊗ α) = Λu ⊗ Λα`. The basis of tensors and the components `T^μ_ν` are in `Basis.lean`.

## ii. Key results

- `Tensor` : the vector space of tensors, with `Tensor.linearEquiv` to `⨂[k] i, V (c i)`.
- `Tensor.rep` : the group action on tensors.
- `Species.pure` : a pure tensor, with `Tensor.ext_pure` : linear maps out of tensors that agree on
  pure tensors are equal, and `Tensor.smul_pure` : the action on a pure tensor.

## iii. Table of contents

- A. Tensors
- B. The group action
- C. Pure tensors

## iv. References

None.

-/

@[expose] public section

open TensorProduct PiTensorProduct

variable {k : Type} [RCLike k] {G : Type} [Group G] {K : Type} {V : Tensor.Color K → Type}
  [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]

/-!

## A. Tensors

A tensor holds only its element of `⨂[k] i, V (c i)`. The species is a parameter of the type,
since all tensors of `S` share its representations and pairings, through which `G` acts (B).
`Tensor S c` is a structure, so that its type records the species: tensors of two species on the
same vector spaces have different types. A `def` would unfold to `⨂[k] i, V (c i)`, which does not
mention `S`, and Lean would accept one as the other. `Tensor.linearEquiv S c` identifies
`Tensor S c` with `⨂[k] i, V (c i)` for Mathlib's lemmas on the tensor product, and `ext`,
`ofTensor_add`, `ofTensor_smul` and `toTensor_tprod` relate the two.

-/

/-- A tensor of a species with colors `c : ι → Color K`, a structure around an element of
`⨂[k] i, V (c i)`. -/
@[ext]
structure Tensor (S : Tensor.Species k G K V) {ι : Type} (c : ι → Tensor.Color K) : Type where
  /-- The tensor of an element of `⨂[k] i, V (c i)`. -/
  toTensor (S) ::
  /-- The element of `⨂[k] i, V (c i)` of a tensor. -/
  ofTensor : ⨂[k] i, V (c i)

namespace Tensor

variable {ι : Type} {S : Species k G K V} {c : ι → Color K}

variable (S c) in
/-- Tensors as elements of `⨂[k] i, V (c i)`. -/
protected def equiv : Tensor S c ≃ ⨂[k] i, V (c i) where
  toFun := ofTensor
  invFun := toTensor S
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensors add as elements of `⨂[k] i, V (c i)`. -/
instance instAddCommGroup : AddCommGroup (Tensor S c) := (Tensor.equiv S c).addCommGroup

variable (S c) in
/-- Tensors as elements of `⨂[k] i, V (c i)`, an additive equivalence. -/
protected def addEquiv : Tensor S c ≃+ ⨂[k] i, V (c i) where
  __ := Tensor.equiv S c
  map_add' _ _ := rfl

/-- Tensors are a vector space over `k`, as `⨂[k] i, V (c i)` is. -/
noncomputable instance instModule : Module k (Tensor S c) := (Tensor.addEquiv S c).module k

variable (S c) in
/-- Tensors as elements of `⨂[k] i, V (c i)`, a linear equivalence. -/
noncomputable def linearEquiv : Tensor S c ≃ₗ[k] ⨂[k] i, V (c i) where
  __ := Tensor.addEquiv S c
  map_smul' _ _ := rfl

/-- `Tensor.linearEquiv S c t` is the element `t.ofTensor` of `⨂[k] i, V (c i)`. -/
@[simp]
lemma linearEquiv_apply (t : Tensor S c) : linearEquiv S c t = t.ofTensor := rfl

/-- `(Tensor.linearEquiv S c).symm x` is the tensor `toTensor S x`. -/
@[simp]
lemma linearEquiv_symm_apply (x : ⨂[k] i, V (c i)) :
    (linearEquiv S c).symm x = toTensor S x := rfl

/-- Tensors add as their elements of `⨂[k] i, V (c i)`. -/
@[simp]
lemma ofTensor_add (t s : Tensor S c) : (t + s).ofTensor = t.ofTensor + s.ofTensor := rfl

/-- Scalars multiply tensors as their elements of `⨂[k] i, V (c i)`. -/
@[simp]
lemma ofTensor_smul (r : k) (t : Tensor S c) : (r • t).ofTensor = r • t.ofTensor := rfl

/-- A tensor is the tensor of its element of `⨂[k] i, V (c i)`. -/
@[simp]
lemma toTensor_ofTensor (t : Tensor S c) : toTensor S t.ofTensor = t := rfl

/-- Tensors on finitely many indices are finite-dimensional. -/
instance instFinite [Finite ι] : Module.Finite k (Tensor S c) :=
  have := S.finite
  Module.Finite.equiv (linearEquiv S c).symm

/-!

## B. The group action

`Tensor.rep S c` transforms each index by the representation of its color. It is
`Representation.piTprod` carried to tensors by `Tensor.linearEquiv` (`ofTensor_smul_eq_piTprod`).
For a vector `u` and a covector `α`, `Λ • (u ⊗ α) = Λu ⊗ Λα` (`smul_pure`), in components
`u^μ α_ν ↦ Λ^μ_ρ u^ρ (Λ⁻¹)^σ_ν α_σ`.

-/

variable (S) in
/-- The action of the group on tensors, `Representation.piTprod` of the representations of the
colors carried to tensors. -/
noncomputable def rep (c : ι → Color K) : Representation k G (Tensor S c) :=
  ((linearEquiv S c).symm.conjRingEquiv : Module.End k (⨂[k] i, V (c i)) ≃+* _).toMonoidHom.comp
    (Representation.piTprod fun i => S.rep (c i))

/-- The action `Λ • T` of the group on tensors, `Tensor.rep S c Λ T`. For a group that Mathlib lets
act on every complex vector space, such as `Circle`, `unitary ℂ` or `ℂˣ`, `z • T` is Mathlib's
multiplication instead, so a species over such a group takes a one-field structure around the
group. -/
noncomputable instance instDistribMulAction :
    DistribMulAction G (Tensor S c) :=
  DistribMulAction.compHom (M := Module.End k (Tensor S c)) _ (Tensor.rep S c)

/-- The element of `Λ • t` is `Representation.piTprod` applied to `t.ofTensor`. -/
@[simp]
lemma ofTensor_smul_eq_piTprod (g : G) (t : Tensor S c) :
    (g • t).ofTensor = Representation.piTprod (fun i => S.rep (c i)) g t.ofTensor := rfl

-- The law is the instance `SMulCommClass G k`. `SMulCommClass k G` is not an instance, because
-- with it Mathlib's `TensorProduct.leftHasSMul` would let `Λ` act on `T ⊗ₜ U` through `T` alone,
-- as `(Λ • T) ⊗ₜ U`. A local `SMulCommClass.symm` restores that action where wanted.
/-- The action of the group commutes with the scalars, `Λ • (r • T) = r • (Λ • T)`. -/
instance instSMulCommClass : SMulCommClass G k (Tensor S c) where
  smul_comm g r t := map_smul (Tensor.rep S c g) r t

/-!

## C. Pure tensors

Every tensor is a sum of scalar multiples of pure tensors `S.pure f`, such as `u ⊗ α`. So linear
maps out of tensors are equal if they agree on pure tensors (`ext_pure`), and `induction t` reduces
to pure tensors (`inductionOn_pure`). `S.pure` is a multilinear map, so Mathlib's lemmas on
multilinear maps apply to it. The group acts on a pure tensor vector by vector (`smul_pure`).

-/

variable (S) in
/-- The pure tensor `⨂ₜ i, f i` of vectors `f i` in `V (c i)`, such as `u ⊗ α`, as a multilinear
map of the vectors. -/
noncomputable def Species.pure : (Π i, V (c i)) →ₘₗ[k] Tensor S c :=
  (linearEquiv S c).symm.toLinearMap.compMultilinearMap (PiTensorProduct.tprod k)

/-- A pure tensor is Mathlib's `⨂ₜ i, f i` in `⨂[k] i, V (c i)`. -/
@[simp]
lemma ofTensor_pure (f : Π i, V (c i)) : (S.pure f).ofTensor = ⨂ₜ[k] i, f i := rfl

/-- The tensor of Mathlib's `⨂ₜ i, f i` is the pure tensor `S.pure f`. -/
@[simp]
lemma toTensor_tprod (f : Π i, V (c i)) : toTensor S (⨂ₜ[k] i, f i) = S.pure f := rfl

/-- Induction on tensors through pure tensors, the default for `induction t`. -/
@[elab_as_elim, induction_eliminator]
lemma inductionOn_pure {motive : Tensor S c → Prop} (t : Tensor S c)
    (pure : ∀ f : Π i, V (c i), motive (S.pure f))
    (smul : ∀ (r : k) t, motive t → motive (r • t))
    (add : ∀ t₁ t₂, motive t₁ → motive t₂ → motive (t₁ + t₂)) : motive t := by
  obtain ⟨x⟩ := t
  exact PiTensorProduct.induction_on (motive := fun x => motive (toTensor S x)) x
    (fun r f => smul r _ (pure f)) fun _ _ => add _ _

/-- Two linear maps out of tensors are equal when they agree on pure tensors. -/
@[ext]
lemma ext_pure {E : Type*} [AddCommMonoid E] [Module k E] {f g : Tensor S c →ₗ[k] E}
    (h : ∀ p : Π i, V (c i), f (S.pure p) = g (S.pure p)) : f = g := by
  have : f ∘ₗ (linearEquiv S c).symm.toLinearMap = g ∘ₗ (linearEquiv S c).symm.toLinearMap :=
    PiTensorProduct.ext (MultilinearMap.ext h)
  exact LinearMap.ext fun t => by simpa using LinearMap.congr_fun this (linearEquiv S c t)

/-- On a pure tensor the group acts on each vector by the representation of its color. -/
@[simp]
lemma smul_pure (g : G) (f : Π i, V (c i)) :
    g • S.pure f = S.pure fun i => S.rep (c i) g (f i) := by
  show toTensor S (Representation.piTprod (fun i => S.rep (c i)) g (PiTensorProduct.tprod k f)) =
    toTensor S (c := c) (PiTensorProduct.tprod k fun i => S.rep (c i) g (f i))
  rw [Representation.piTprod_tprod]

end Tensor
