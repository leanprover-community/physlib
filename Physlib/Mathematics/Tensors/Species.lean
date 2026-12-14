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

A species is a kind of tensor, such as the real Lorentz tensors or the complex Lorentz tensors with
Weyl spinor indices. It assigns a vector space to each index, says how the group acts on it, and
says how an upper index contracts with a lower one.

## i. Overview

Each index of a tensor has a color (`Color.lean`). A species assigns to each color a vector space
with an action of the group `G`. For real Lorentz tensors in `1 + d` dimensions, `G` is the Lorentz
group, the vector space of an upper index `v^μ` is `Lorentz.Vector d` and that of a lower index
`α_μ` is `Lorentz.CoVector d`, and the two contract by `u^μ α_μ` (`Lorentz.Vector.contract`). A
tensor `T^μ_ν` of this species is an element of `Lorentz.Vector d ⊗ Lorentz.CoVector d`.

The vector spaces of a species are a family `V : Color K → Type`, and a species `S` stores
- `S.rep c`, the action of `G` on `V c`, for each color `c`;
- `S.pairing κ`, an invariant pairing `u ⊗ α ↦ u^μ α_μ` of `V ⟨κ, up⟩` with `V ⟨κ, down⟩`, for each
  kind `κ`;
- `S.isPerfPair κ`, the fact that this pairing is perfect.

From the pairings the file derives
- `S.contr c : V c →ₗ[k] V c.dual →ₗ[k] k`, the contraction of every color with its dual,
  `S.contr c u α = u^μ α_μ`. It is the pairing with its two arguments separated, a bilinear map.
  At `down` the two arguments are swapped (A.1).
- `S.toDual c : V c ≃ Module.Dual k (V c.dual)`, which reads a vector `u` as the linear form
  `α ↦ u^μ α_μ`, so that Mathlib's linear algebra of dual spaces applies (B).

`S.cast` moves a vector between the vector spaces of two colors that are equal by a proof (C).

## ii. Key results

- `Species` : the representations of the colors and the pairing of each kind of a species.
- `Species.contr` : the contraction `u^μ α_μ` of every color with its dual, a bilinear map.
- `Species.contr_isPerfPair` : the contraction is a perfect pairing.
- `Species.contr_invariant` : the contraction is invariant under the action of `G`.
- `Species.contr_symm` : the contraction is symmetric, `u^μ α_μ = α_μ u^μ`.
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
`PiTensorProduct`, so lemmas on `Lorentz.Vector d` apply unchanged to the vectors of the real
Lorentz tensors.

A species stores only the independent data, the pairing of each kind. The contraction at every
color, its symmetry and its perfectness at `down` are derived (A.1).

The pairing is an intertwining map to the trivial representation, as the existing contractions
such as `Lorentz.Vector.contract` are. So a concrete species stores them unchanged. Perfectness
is a property of the bilinear map. So `isPerfPair` is stated on the curried pairing.

A vector and a covector have different types only when `V` gives their colors different types,
as `Lorentz.Vector d` and `Lorentz.CoVector d` are. Then a vector is rejected where a covector is
expected, and `T^{μν}` where `T^μ_ν` is expected.

Implementation note. A concrete species, such as the real Lorentz tensors, is an `abbrev`. So its
action at `.up` is `Lorentz.Vector.rep`, and `simp` unfolds the species in a goal. The type of the
contraction `S.contr c` is `V c →ₗ[k] V c.dual →ₗ[k] k`. It names only the vector spaces, not the
action. So unfolding the species does not change it, and the general lemmas about `S.contr` apply
at every species.

A contraction stays `S.contr c u α` under `simp`, at every species. `contr_up` and `contr_down`
turn it into the pairing at a written color. They are not `simp` lemmas and are used by name. For a
concrete species the pairing is the contraction of its vector spaces, such as
`Lorentz.Vector.contract`. If `simp` rewrote to the pairing, the general lemmas would no longer
apply, and the existing vector spaces do not have a lemma for every case.

Some `simp` lemmas of section B mark a term `no_index`, such as `S.toDual c` in `toDual_apply`.
The type of the term contains `S.rep c`, which `simp` unfolds at a concrete species. Then the term
no longer matches the lemma. With `no_index` the lemma still applies.

The unification hints of `Color.lean` let Lean find `c` from `c.dual`. So a lemma about `c` and
`c.dual` applies where only the dual color is written.

`finite` and `isReflexive` take `S` explicitly, as their conclusions do not mention it.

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

variable {V : Color K → Type} [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
  (S : Species k G K V)

/-!

### A.1. The contraction of a color with its dual

`S.contr ⟨κ, up⟩ u α = S.pairing κ (u ⊗ₜ α)` and `S.contr ⟨κ, down⟩ α u = S.pairing κ (u ⊗ₜ α)`.
So the contraction is symmetric by definition, and perfect at `down` as the flip of the pairing.
It is invariant because the pairing is.

-/

/-- The contraction `u^μ α_μ` of `u : V c` with `α : V c.dual`, a bilinear map. It is the pairing
at `⟨κ, up⟩`, and the pairing with its arguments swapped at `⟨κ, down⟩`. -/
noncomputable def contr : (c : Color K) → V c →ₗ[k] V c.dual →ₗ[k] k
  | ⟨κ, .up⟩ => curry (S.pairing κ).toLinearMap
  | ⟨κ, .down⟩ => (curry (S.pairing κ).toLinearMap).flip

/-- The contraction at an upper color is the pairing. For a concrete species, it is the pairing
of its existing vector spaces. -/
lemma contr_up (κ : K) (u : V ⟨κ, .up⟩) (α : V ⟨κ, .down⟩) :
    S.contr ⟨κ, .up⟩ u α = S.pairing κ (u ⊗ₜ α) := rfl

/-- The contraction at a lower color is the pairing with its arguments swapped. -/
lemma contr_down (κ : K) (α : V ⟨κ, .down⟩) (u : V ⟨κ, .up⟩) :
    S.contr ⟨κ, .down⟩ α u = S.pairing κ (u ⊗ₜ α) := rfl

/-- The contraction is symmetric, `u^μ α_μ = α_μ u^μ`. -/
lemma contr_symm : ∀ (c : Color K) (u : V c) (α : V c.dual),
    S.contr c u α = S.contr c.dual α u
  | ⟨_, .up⟩, _, _ => rfl
  | ⟨_, .down⟩, _, _ => rfl

/-- The contraction of every color is a perfect pairing. -/
instance contr_isPerfPair : ∀ c, (S.contr c).IsPerfPair
  | ⟨κ, .up⟩ => S.isPerfPair κ
  | ⟨κ, .down⟩ => (S.isPerfPair κ).flip

/-- The contraction is invariant, `(Λu)^μ (Λα)_μ = u^μ α_μ` for every `Λ : G`. -/
lemma contr_invariant : ∀ (c : Color K) (g : G) (u : V c) (α : V c.dual),
    S.contr c (S.rep c g u) (S.rep c.dual g α) = S.contr c u α
  | ⟨κ, .up⟩, g, u, α =>
    Representation.IntertwiningMap.isIntertwining _ _ (S.pairing κ) g (u ⊗ₜ α)
  | ⟨κ, .down⟩, g, α, u =>
    Representation.IntertwiningMap.isIntertwining _ _ (S.pairing κ) g (u ⊗ₜ α)

/-!

## B. The dual space

`S.toDual c : V c ≃ Module.Dual k (V c.dual)` reads a vector `u` as the linear form `α ↦ u^μ α_μ`
on the dual color. It is an equivalence because the contraction is perfect, and it commutes with
the action of `G`. A Lorentz vector, for example, is the same as a linear form on covectors. So
`u^μ α_μ` can be written `S.contr c u α` or `S.toDual c u α`. Lemmas use the first, and `simp`
rewrites the second to it (`toDual_apply`). The perfect contraction also makes each vector space
reflexive and finite-dimensional.

-/

/-- A vector of the color `c` as a linear form on `c.dual`, `u ↦ (α ↦ u^μ α_μ)`. -/
noncomputable def toDual (c : Color K) : (S.rep c).Equiv (S.rep c.dual).dual :=
  .ofPerfPair (S.contr c) (S.contr_invariant c)

/-- `S.toDual c u α` is the contraction `u^μ α_μ`. -/
@[simp]
lemma toDual_apply (c : Color K) (u : V c) (α : V c.dual) :
    @DFunLike.coe _ _ _ _ (@DFunLike.coe (no_index _) _ _ _ (S.toDual c) u) α =
      S.contr c u α :=
  rfl

/-- Contracting the vector of a linear form `f` on `c.dual` with `α` gives `f α`. -/
@[simp]
lemma contr_toDual_symm_left (c : Color K) (f : Module.Dual k (V c.dual)) (α : V c.dual) :
    S.contr c (no_index ((S.toDual c).symm f)) α = f α := by
  conv_rhs => rw [← (S.toDual c).apply_symm_apply f]
  rfl

/-- Contracting `u` with the vector of a linear form `f` on `c` gives `f u`. -/
@[simp]
lemma contr_toDual_symm_right (c : Color K) (u : V c) (f : Module.Dual k (V c)) :
    S.contr c u (no_index ((S.toDual c.dual).symm f)) = f u :=
  (S.contr_symm c _ _).trans (S.contr_toDual_symm_left c.dual f u)

/-- Contracting `u` with `Λα` is contracting `Λ⁻¹u` with `α`. -/
lemma contr_rep (c : Color K) (g : G) (u : V c) (α : V c.dual) :
    S.contr c u (S.rep c.dual g α) = S.contr c (S.rep c g⁻¹ u) α := by
  simpa using S.contr_invariant c g (S.rep c g⁻¹ u) α

include S in
/-- The vector space of a color is reflexive, by the perfect contraction with its dual. -/
lemma isReflexive (c : Color K) : Module.IsReflexive k (V c) :=
  .of_isPerfPair (S.contr c)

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
