/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Physlib.Mathematics.ForMathlib.PerfectPairing
public import Physlib.Mathematics.ForMathlib.Representation
public import Physlib.Mathematics.Tensors.Color
/-!

# Tensor species

A species gives each color a vector space with a group action, and pairs each color with its dual.

## i. Overview

A species turns each color of index (`Color.lean`) into a vector space with an action of the group
`G`, and pairs the upper and lower vector spaces of each kind (A). Its vector spaces are a family
`V : Color K → Type`, and a species `S` stores
- `S.rep c`, the action of `G` on `V c`, for each color `c`;
- `S.pairing κ`, an invariant pairing `u ⊗ α ↦ u^μ α_μ` of `V ⟨κ, up⟩` with `V ⟨κ, down⟩`, for each
  kind `κ`;
- `S.isPerfPair κ`, the fact that this pairing is perfect.

A model gives `V` as `PairedSpaces W W'`, which is `W κ` at `⟨κ, up⟩` and `W' κ` at `⟨κ, down⟩`,
and writes its species as a structure. Real Lorentz tensors have one kind, with `Lorentz.Vector d`
up and `Lorentz.CoVector d` down, the actions `Lorentz.Vector.rep` and `Lorentz.CoVector.rep`, and
the pairing `Lorentz.Vector.contract`.

From the pairings the file derives
- `S.contr c : V c ⊗ V c.dual → k`, the contraction of every color with its dual, which is the
  pairing at `up` and the pairing with its factors swapped at `down`. A tensor contracts an index
  of any color with an index of the dual color (A.1).
- `S.toDual c : V c ≃ Module.Dual k (V c.dual)`, which reads a vector `u` as the linear form
  `α ↦ u^μ α_μ`, so that Mathlib's linear algebra of dual spaces applies (B).

`S.cast` moves a vector between the vector spaces of two colors that are equal by a proof (C).
Bases, needed only for components, are in `Basis.lean`.

## ii. Key results

- `Species` : the representations of the colors and the pairing of each kind of a species.
- `Species.PairedSpaces` : the vector spaces `W κ` up and `W' κ` down.
- `Species.contr` : the contraction `u^μ α_μ`, a perfect pairing, with
  `Species.contr_invariant` : it is invariant, and `Species.contr_tmul_symm` : it is symmetric.
- `Species.isReflexive`, `Species.finite` : the vector space of each color is reflexive and
  finite-dimensional, by the perfect contraction.
- `Species.toDual` : a vector as a linear form on the dual color, Mathlib's `Module.Dual`.
- `Species.cast` : the cast of a vector along an equality of colors.

## iii. Table of contents

- A. Species
  - A.1. The contraction of a color with its dual
- B. The dual space
- C. Casts

## iv. References

There are no known references for the material in this module.

-/

@[expose] public section

open TensorProduct

namespace Tensor

/-!

## A. Species

The vector spaces are a parameter `V` of the structure, as the factors are for Mathlib's
`PiTensorProduct`, so lemmas on the vector spaces of a model apply to its species unchanged. For
`realSpecies d`, a vector of `V .up` is a `Lorentz.Vector d`.

A species stores only the independent data, the pairing of each kind. The contraction at every
color, its symmetry and its perfectness at `down` are derived (A.1).

`PairedSpaces W W'` is defined by cases on the color and is reducible, so
`PairedSpaces W W' ⟨κ, up⟩` is `W κ` and adds no type. Its instances are given by cases on the
color. A vector and a covector have different types only when `V` gives their colors different
types. When `W κ` and `W' κ` are different types, a vector is rejected where a covector is expected,
and `T^{μν}` where `T^μ_ν` is expected.

Implementation note. A model is an `abbrev`, so that its operations are the model's own: the action
of real Lorentz tensors at `.up` is `Lorentz.Vector.rep`. `simp` sees through the `abbrev`, so a
general `simp` lemma marks the types it matches `no_index`, as `toDual_apply` does. Without it,
`simp` skips the lemma at a model with no error. A model's own lemmas, such as its contraction, are
fully applied, `no_index` and `simp low`: the general lemmas apply first, and the model's lemmas
give the result in the model's names. Through the unification hints of `Color.lean`, a lemma about
`c` and `c.dual` applies at either color. A lemma whose conclusion does not mention `S`, such as
`finite`, takes `S` explicitly.

-/

/-- A tensor species on the vector spaces `V c` of the colors `c` gives a representation `rep c`
of `G` on each, and for each kind `κ` the pairing `pairing κ` of `V ⟨κ, up⟩` with `V ⟨κ, down⟩`, an
invariant perfect pairing. -/
structure Species (k : Type) [RCLike k] (G : Type) [Group G] (K : Type) (V : Color K → Type)
    [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)] where
  /-- The representation at an index of the color `c`. -/
  rep : (c : Color K) → Representation k G (V c)
  /-- The pairing `u ⊗ α ↦ u^μ α_μ` of the upper and lower spaces of the kind `κ`, invariant. -/
  pairing (κ : K) :
    ((rep ⟨κ, .up⟩).tprod (rep ⟨κ, .down⟩)).IntertwiningMap (Representation.trivial k G k)
  /-- The pairing is perfect. -/
  [isPerfPair : ∀ κ, (TensorProduct.curry (pairing κ).toLinearMap).IsPerfPair]

attribute [instance] Species.isPerfPair

namespace Species

variable {k : Type} [RCLike k] {G : Type} [Group G] {K : Type}

/-- The vector spaces `W κ` at `⟨κ, up⟩` and `W' κ` at `⟨κ, down⟩`. -/
@[reducible] def PairedSpaces (W W' : K → Type) : Color K → Type
  | ⟨κ, .up⟩ => W κ
  | ⟨κ, .down⟩ => W' κ

variable {W W' : K → Type}

/-- The vector spaces of `PairedSpaces` are additive groups. -/
instance [∀ κ, AddCommGroup (W κ)] [∀ κ, AddCommGroup (W' κ)] :
    ∀ c, AddCommGroup (PairedSpaces W W' c)
  | ⟨κ, .up⟩ => inferInstanceAs (AddCommGroup (W κ))
  | ⟨κ, .down⟩ => inferInstanceAs (AddCommGroup (W' κ))

/-- The vector spaces of `PairedSpaces` are modules over `k`. -/
instance [∀ κ, AddCommGroup (W κ)] [∀ κ, AddCommGroup (W' κ)] [∀ κ, Module k (W κ)]
    [∀ κ, Module k (W' κ)] : ∀ c, Module k (PairedSpaces W W' c)
  | ⟨κ, .up⟩ => inferInstanceAs (Module k (W κ))
  | ⟨κ, .down⟩ => inferInstanceAs (Module k (W' κ))

/-- The vector spaces of `PairedSpaces` are finite-dimensional. -/
instance [∀ κ, AddCommGroup (W κ)] [∀ κ, AddCommGroup (W' κ)] [∀ κ, Module k (W κ)]
    [∀ κ, Module k (W' κ)] [∀ κ, Module.Finite k (W κ)] [∀ κ, Module.Finite k (W' κ)] :
    ∀ c, Module.Finite k (PairedSpaces W W' c)
  | ⟨κ, .up⟩ => inferInstanceAs (Module.Finite k (W κ))
  | ⟨κ, .down⟩ => inferInstanceAs (Module.Finite k (W' κ))

variable {V : Color K → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
  (S : Species k G K V)

/-!

### A.1. The contraction of a color with its dual

`S.contr ⟨κ, up⟩ (u ⊗ₜ α) = S.pairing κ (u ⊗ₜ α)` and
`S.contr ⟨κ, down⟩ (α ⊗ₜ u) = S.pairing κ (u ⊗ₜ α)`. So the contraction is symmetric by definition,
and perfect at `down` as the flip of the pairing.

-/

/-- The contraction `u ⊗ α ↦ u^μ α_μ` of `V c` with `V c.dual`: the pairing at `⟨κ, up⟩`, and the
pairing after `α ⊗ u ↦ u ⊗ α` at `⟨κ, down⟩`. -/
noncomputable def contr :
    (c : Color K) → ((S.rep c).tprod (S.rep c.dual)).IntertwiningMap (Representation.trivial k G k)
  | ⟨κ, .up⟩ => S.pairing κ
  | ⟨κ, .down⟩ => (S.pairing κ).flip

/-- The contraction at an upper color is the pairing. It is not a `simp` lemma, so that the `simp`
lemmas on `S.contr` apply at written-out colors. -/
lemma contr_up (κ : K) : S.contr ⟨κ, .up⟩ = S.pairing κ := rfl

/-- The contraction at a lower color is the pairing with its factors swapped. -/
lemma contr_down_tmul (κ : K) (α : V ⟨κ, .down⟩) (u : V ⟨κ, .up⟩) :
    S.contr ⟨κ, .down⟩ (α ⊗ₜ u) = S.pairing κ (u ⊗ₜ α) := rfl

/-- The contraction is symmetric, `u^μ α_μ = α_μ u^μ`. -/
lemma contr_tmul_symm : ∀ (c : Color K) (u : V c) (α : V c.dual),
    S.contr c (u ⊗ₜ α) = S.contr c.dual (α ⊗ₜ u)
  | ⟨_, .up⟩, _, _ => rfl
  | ⟨_, .down⟩, _, _ => rfl

/-- The contraction of every color is a perfect pairing. -/
instance contr_isPerfPair : ∀ c, (curry (S.contr c).toLinearMap).IsPerfPair
  | ⟨κ, .up⟩ => S.isPerfPair κ
  | ⟨κ, .down⟩ => (S.pairing κ).curry_flip ▸ (S.isPerfPair κ).flip

/-!

## B. The dual space

`S.toDual c : V c ≃ Module.Dual k (V c.dual)` reads a vector `u` as the linear form `α ↦ u^μ α_μ`
on the dual color. It is an equivalence because the contraction is perfect, and it commutes with
the action of `G`. A Lorentz vector, for example, is the same as a linear form on covectors. So
`u^μ α_μ` can be written `S.contr c (u ⊗ₜ α)` or `S.toDual c u α`. Lemmas use the first, which is
what contracting two indices of a tensor produces (`toDual_apply`). The perfect contraction also
makes each vector space reflexive and finite-dimensional.

-/

/-- A vector of the color `c` as a linear form on `c.dual`, `u ↦ (α ↦ u^μ α_μ)`. -/
noncomputable def toDual (c : Color K) : (S.rep c).Equiv (S.rep c.dual).dual :=
  (S.contr c).toDualEquiv

/-- `S.toDual c u α` is the contraction `u^μ α_μ`. -/
@[simp]
lemma toDual_apply (c : Color K) (u : V c) (α : V c.dual) :
    @DFunLike.coe _ _ _ _ (@DFunLike.coe (no_index _) _ _ _ (S.toDual c) u) α =
      S.contr c (u ⊗ₜ α) :=
  rfl

/-- Contracting the vector of a linear form `f` on `c.dual` with `α` gives `f α`. -/
@[simp]
lemma contr_toDual_symm_tmul (c : Color K) (f : Module.Dual k (V c.dual)) (α : V c.dual) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (S.contr c)
      (no_index ((S.toDual c).symm f ⊗ₜ α)) = f α := by
  conv_rhs => rw [← (S.toDual c).apply_symm_apply f]
  rfl

/-- Contracting `u` with the vector of a linear form `f` on `c` gives `f u`. -/
@[simp]
lemma contr_tmul_toDual_symm (c : Color K) (u : V c) (f : Module.Dual k (V c)) :
    @DFunLike.coe (no_index _) (no_index _) _ _ (S.contr c)
      (no_index (u ⊗ₜ (S.toDual c.dual).symm f)) = f u :=
  (S.contr_tmul_symm c _ _).trans (S.contr_toDual_symm_tmul c.dual f u)

/-- The contraction is invariant, `(Λu)^μ (Λα)_μ = u^μ α_μ` for every `Λ : G`. -/
lemma contr_invariant (c : Color K) (g : G) (x : V c) (y : V c.dual) :
    S.contr c (S.rep c g x ⊗ₜ[k] S.rep c.dual g y) = S.contr c (x ⊗ₜ[k] y) :=
  Representation.IntertwiningMap.isIntertwining _ _ (S.contr c) g (x ⊗ₜ y)

/-- Contracting `u` with `Λα` is contracting `Λ⁻¹u` with `α`. -/
lemma contr_tmul_rep (c : Color K) (g : G) (u : V c) (α : V c.dual) :
    S.contr c (u ⊗ₜ S.rep c.dual g α) = S.contr c (S.rep c g⁻¹ u ⊗ₜ α) := by
  simpa using S.contr_invariant c g (S.rep c g⁻¹ u) α

include S in
/-- The vector space of a color is reflexive, by the perfect contraction with its dual. -/
lemma isReflexive (c : Color K) : Module.IsReflexive k (V c) :=
  .of_isPerfPair (curry (S.contr c).toLinearMap)

include S in
/-- The vector space of a color is finite-dimensional, as it is reflexive. -/
lemma finite (c : Color K) : Module.Finite k (V c) :=
  have := S.isReflexive c
  inferInstance

variable {S}

/-!

## C. Casts

`S.cast p` moves a vector from `V a` to `V a'` along a proof `p : a = a'`, for colors equal only
by a hypothesis, such as `c i = .up` for an index `i` of a tensor. Colors equal by computation, such
as `c.dual.dual` and `c`, need no cast.

-/

variable (S) in
/-- Moving a vector along `a = a'`, `Representation.Equiv.cast` of the representations. -/
protected noncomputable abbrev cast {a a' : Color K} (p : a = a') : (S.rep a).Equiv (S.rep a') :=
  Representation.Equiv.cast S.rep p

/-- Moving a vector along `a = a'` and then `a' = a''` is moving it along `a = a''`. -/
protected lemma cast_cast {a a' a'' : Color K} (p : a = a') (p' : a' = a'') (v : V a) :
    S.cast p' (S.cast p v) = S.cast (p.trans p') v := by
  subst p p'
  rfl

end Species

end Tensor
