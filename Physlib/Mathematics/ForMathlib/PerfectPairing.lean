/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!

# Pairings with dual bases

A pairing for which two bases are dual identifies one basis with Mathlib's dual basis of the
other, and is perfect.

## i. Overview

A pairing `p : M →ₗ[R] N →ₗ[R] R` pairs a vector of `M` with a vector of `N`, as the contraction
`u^μ α_μ` pairs a Lorentz vector with a covector. Bases `b` of `M` and `b'` of `N` are dual under
`p` when `p (b μ) (b' ν) = δ_μν`, as the basis `e_μ` of vectors and the basis `e^ν` of covectors
are dual under the contraction.

Read as a linear form on `M`, `b' ν` is then Mathlib's dual basis `b.dualBasis ν`
(`LinearMap.flip_apply_eq_dualBasis`). So `p` is perfect: it identifies `M` with the linear forms on
`N` and `N` with the linear forms on `M` (`LinearMap.IsPerfPair.of_basis`).

Mathlib proves a pairing perfect from the maps it induces: bijective into the dual of a reflexive
module (`LinearMap.IsPerfPair.of_bijective`), or injective both ways over a field in finite
dimension (`LinearMap.IsPerfPair.of_injective`). It does not prove it from a pair of dual bases,
which is how a pairing such as the contraction of `e_μ` with `e^ν` is usually given. This file gives
that step, over any commutative ring.

## ii. Key results

- `LinearMap.flip_apply_eq_dualBasis` : for bases dual under `p`, `p.flip (b' ν)` is
  `b.dualBasis ν`.
- `LinearMap.IsPerfPair.of_basis` : a pairing for which two bases are dual is perfect.

## iii. Table of contents

- A. Pairings with dual bases

## iv. References

None.

-/

@[expose] public section

/-!

## A. Pairings with dual bases

-/

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Finite ι] [DecidableEq ι]

/-- For bases `b` and `b'` dual under `p`, `p (b μ) (b' ν) = δ_μν`, the linear form `p.flip (b' ν)`
is Mathlib's dual basis `b.dualBasis ν`. -/
lemma flip_apply_eq_dualBasis (p : M →ₗ[R] N →ₗ[R] R) (b : Module.Basis ι R M)
    (b' : Module.Basis ι R N) (h : ∀ μ ν, p (b μ) (b' ν) = if μ = ν then 1 else 0) (ν : ι) :
    p.flip (b' ν) = b.dualBasis ν :=
  b.ext fun μ => (h μ ν).trans (b.dualBasis_apply_self ν μ).symm

/-- A pairing `p` for which bases `b` and `b'` are dual, `p (b μ) (b' ν) = δ_μν`, is perfect. -/
lemma IsPerfPair.of_basis (p : M →ₗ[R] N →ₗ[R] R) (b : Module.Basis ι R M)
    (b' : Module.Basis ι R N) (h : ∀ μ ν, p (b μ) (b' ν) = if μ = ν then 1 else 0) :
    p.IsPerfPair := by
  have hp : p.flip = (b'.equiv b.dualBasis (Equiv.refl ι)).toLinearMap :=
    b'.ext fun ν => by simp [p.flip_apply_eq_dualBasis b b' h, Module.Basis.equiv_apply]
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  exact (IsPerfPair.of_bijective p.flip (hp ▸ LinearEquiv.bijective _)).flip

end LinearMap
