/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RepresentationTheory.Intertwining

/-!

# Constructions on representations

The tensor product of a family of representations, invariant pairings, and the cast along an
equality of indices.

## i. Overview

`piTprod ρ` is the representation of a monoid `G` on the tensor product `⨂[k] i, M i` of a family
of representations `ρ i` on the `k`-modules `M i`. An element `g` of `G` acts by `ρ i g` on every
factor at once. Mathlib has this for two factors, `Representation.tprod`.

For a Lorentz tensor `T^μ_ν` the two factors are the vectors, where a Lorentz transformation `Λ`
acts by `v^μ ↦ Λ^μ_σ v^σ`, and the covectors, where it acts by `α_ν ↦ α_τ (Λ⁻¹)^τ_ν`. Then
`piTprod ρ Λ` sends the pure tensor `v ⊗ α` to `Λv ⊗ Λα` (`piTprod_tprod`), so
`(ΛT)^μ_ν = Λ^μ_σ (Λ⁻¹)^τ_ν T^σ_τ`.

An invariant perfect pairing of `ρ` with `σ` gives an equivalence of `ρ` with the dual of `σ`,
`IntertwiningMap.toDualEquiv` (B). For Lorentz vectors and covectors it reads `u^μ` as the linear
form `α_μ ↦ u^μ α_μ`.

For a family of representations `ρ i`, an equality `i = j` moves a vector of `M i` to `M j` without
changing it, `Representation.Equiv.cast` (C).

## ii. Key results

- `Representation.piTprod` : the representation on `⨂[k] i, M i` of a family of representations.
- `Representation.IntertwiningMap.flip` : an intertwining map on `ρ ⊗ σ` as one on `σ ⊗ ρ`.
- `Representation.IntertwiningMap.toDualEquiv` : an invariant perfect pairing as an equivalence
  with a dual representation.
- `Representation.Equiv.cast` : Mathlib's `LinearEquiv.cast` as an equivalence of representations.

## iii. Table of contents

- A. The representation on a tensor product of a family
- B. Invariant pairings
- C. Moving a vector along an equality of indices

## iv. References

None.

-/

@[expose] public section

open TensorProduct

/-!

## A. The representation on a tensor product of a family

`piTprod ρ` transforms each factor by its own representation.

-/

namespace Representation

variable {k G ι : Type*} [CommSemiring k] [Monoid G] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module k (M i)]

/-- `piTprod ρ` is the representation `g ↦ ⨂ i, ρ i g` on `⨂[k] i, M i`. Each `g` acts on every
factor at once. -/
def piTprod (ρ : Π i, Representation k G (M i)) : Representation k G (⨂[k] i, M i) :=
  PiTensorProduct.mapMonoidHom.comp (MonoidHom.pi ρ)

/-- `piTprod ρ g` is Mathlib's `PiTensorProduct.map` of the `ρ i g`. -/
lemma piTprod_apply (ρ : Π i, Representation k G (M i)) (g : G) :
    piTprod ρ g = PiTensorProduct.map fun i => ρ i g :=
  rfl

/-- On a pure tensor, `piTprod ρ g` acts by `ρ i g` on the vector at each index `i`. -/
@[simp]
lemma piTprod_tprod (ρ : Π i, Representation k G (M i)) (g : G) (m : Π i, M i) :
    piTprod ρ g (⨂ₜ[k] i, m i) = ⨂ₜ[k] i, ρ i g (m i) :=
  PiTensorProduct.map_tprod _ _

end Representation

/-!

## B. Invariant pairings

`B.flip` swaps the two factors of an invariant map `B` on `ρ ⊗ σ`. An invariant perfect pairing `B`
of `ρ` with `σ` reads a vector of `ρ` as a linear form on `σ`, `B.toDualEquiv`. For the pairing
`u^μ α_μ` of Lorentz vectors with covectors, it sends `u^μ` to the linear form `α_μ ↦ u^μ α_μ`.

-/

namespace Representation

variable {k G V W U : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid U] [Module k U] {ρ : Representation k G V}
  {σ : Representation k G W} {τ : Representation k G U}

/-- The intertwining map `B` with the two factors of its tensor product swapped,
`w ⊗ v ↦ B (v ⊗ w)`. -/
noncomputable def IntertwiningMap.flip (B : (ρ.tprod σ).IntertwiningMap τ) :
    (σ.tprod ρ).IntertwiningMap τ :=
  B.comp (Representation.TensorProduct.comm σ ρ).toIntertwiningMap

/-- `B.flip (w ⊗ v)` is `B (v ⊗ w)`. -/
@[simp]
lemma IntertwiningMap.flip_tmul (B : (ρ.tprod σ).IntertwiningMap τ) (w : W) (v : V) :
    B.flip (w ⊗ₜ v) = B (v ⊗ₜ w) :=
  rfl

/-- Currying `B.flip` gives the flip of the curried `B`. -/
lemma IntertwiningMap.curry_flip (B : (ρ.tprod σ).IntertwiningMap (trivial k G k)) :
    TensorProduct.curry B.flip.toLinearMap = (TensorProduct.curry B.toLinearMap).flip :=
  LinearMap.ext₂ fun _ _ => rfl

/-- A perfect pairing `B` of `ρ` with `σ`, invariant under `G`, as the equivalence
`v ↦ (w ↦ B (v ⊗ w))` of `ρ` with the dual of `σ`. -/
noncomputable def IntertwiningMap.toDualEquiv (B : (ρ.tprod σ).IntertwiningMap (trivial k G k))
    [(TensorProduct.curry B.toLinearMap).IsPerfPair] : ρ.Equiv σ.dual :=
  .mk (TensorProduct.curry B.toLinearMap).toPerfPair fun g => LinearMap.ext fun v =>
    LinearMap.ext fun w => by
      have h := IntertwiningMap.isIntertwining _ _ B g (v ⊗ₜ σ g⁻¹ w)
      simp only [tprod_apply, TensorProduct.map_tmul, trivial_apply] at h
      simpa [Module.Dual.transpose_apply, ← mul_apply_eq_comp, ← map_mul] using h

end Representation

/-!

## C. Moving a vector along an equality of indices

For a family of representations `ρ i`, an equality `i = j` gives an equivalence of `ρ i` with
`ρ j`, Mathlib's `LinearEquiv.cast` with the actions kept.

-/

namespace Representation

variable {k G ι : Type*} [CommSemiring k] [Monoid G] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module k (M i)]

/-- `Representation.Equiv.cast ρ h` is Mathlib's `LinearEquiv.cast h` as an equivalence of the
representations `ρ i` and `ρ j` of a family, for `h : i = j`. -/
protected def Equiv.cast (ρ : Π i, Representation k G (M i)) {i j : ι} (h : i = j) :
    (ρ i).Equiv (ρ j) :=
  .mk (LinearEquiv.cast h) fun _ => by subst h; rfl

/-- `Representation.Equiv.cast ρ h` is Mathlib's `cast` of the vector. -/
@[simp]
lemma Equiv.cast_apply (ρ : Π i, Representation k G (M i)) {i j : ι} (h : i = j) (x : M i) :
    Representation.Equiv.cast ρ h x = cast (congrArg M h) x :=
  rfl

end Representation
