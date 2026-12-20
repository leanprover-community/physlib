/-
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li
-/
module

public import Physlib.Mathematics.ForMathlib.CompactGroupHom
public import Physlib.Relativity.SL2C.Cover
/-!

# Finite-dimensional unitary representations of the restricted Lorentz group

The restricted Lorentz group has no finite-dimensional unitary representation other than the
trivial one.

## i. Overview

Boosts can have arbitrarily large rapidity, so the restricted Lorentz group `SO⁺(1, 3)` is not
compact. A consequence is the following no-go theorem: the only representation of the restricted
Lorentz group by unitary matrices is the trivial one, in which every Lorentz transformation acts
as the identity. This is why the finite-dimensional representations carried by fields, such as
Lorentz vectors, Weyl and Dirac spinors and tensors, are not unitary, and why the unitary
representations carried by the states of a relativistic quantum theory are infinite-dimensional.

The theorem is proved in a general form: every group homomorphism from the restricted Lorentz
group to a compact Hausdorff group is trivial (A). The unitary matrices `U(n)` form such a group,
which gives the no-go theorem (B). The homomorphism is not assumed to be continuous, so not even
a discontinuous finite-dimensional unitary representation exists.

The proof uses that `SL(2, ℂ)` covers the restricted Lorentz group,
`Lorentz.SL2C.toRestrictedLorentzGroup_surjective`. The element `!![1, b; 0, 1]` of `SL(2, ℂ)`,
which covers a null rotation, is conjugate to each of its powers. In a compact group the powers
of an element return arbitrarily close to the identity, which forces the element to be
represented by the identity. Such elements generate `SL(2, ℂ)`, `Matrix.SL2.monoidHom_eq_one`.

A homomorphism from the full Lorentz group need not be trivial, since parity and time reversal
can be represented by signs, but it is trivial on the restricted Lorentz group.

## ii. Key results

- `restricted_monoidHom_eq_one` : every homomorphism from the restricted Lorentz group to a
  compact Hausdorff group is trivial.
- `restricted_le_ker` : a homomorphism from the Lorentz group to a compact Hausdorff group is
  trivial on the restricted Lorentz group.
- `restricted_monoidHom_unitaryGroup_eq_one` : the restricted Lorentz group has no non-trivial
  finite-dimensional unitary representation.

## iii. Table of contents

- A. Homomorphisms to compact groups
- B. Unitary representations

## iv. References

* J. von Neumann and E. P. Wigner, *Minimally almost periodic groups*, Annals of Mathematics 41
  (1940), 746–750. [ref: von_neumann_wigner_1940]

-/

@[expose] public section

namespace LorentzGroup

open Matrix

/-!

## A. Homomorphisms to compact groups

-/

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K]

/-- Every group homomorphism from the restricted Lorentz group to a compact Hausdorff group is
trivial. The homomorphism need not be continuous. -/
lemma restricted_monoidHom_eq_one (φ : restricted 3 →* K) : φ = 1 := by
  ext Λ
  obtain ⟨M, rfl⟩ := Lorentz.SL2C.toRestrictedLorentzGroup_surjective Λ
  exact DFunLike.congr_fun (SL2.monoidHom_eq_one (fun _ => IsAlgClosed.isSquare _)
    (φ.comp Lorentz.SL2C.toRestrictedLorentzGroup)) M

/-- A group homomorphism from the Lorentz group to a compact Hausdorff group sends every
element of the restricted Lorentz group to the identity. -/
lemma restricted_le_ker (φ : LorentzGroup 3 →* K) : restricted 3 ≤ φ.ker := fun Λ hΛ =>
  MonoidHom.mem_ker.mpr <|
    DFunLike.congr_fun (restricted_monoidHom_eq_one (φ.comp (restricted 3).subtype)) ⟨Λ, hΛ⟩

/-!

## B. Unitary representations

-/

/-- The no-go theorem for unitary representations of the restricted Lorentz group: a
finite-dimensional unitary representation, given here as a group homomorphism to the unitary
matrices, is trivial. Over the real numbers the unitary matrices are the orthogonal matrices,
so the same holds for orthogonal representations. -/
theorem restricted_monoidHom_unitaryGroup_eq_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (ρ : restricted 3 →* unitaryGroup n 𝕜) : ρ = 1 :=
  restricted_monoidHom_eq_one ρ

end LorentzGroup
