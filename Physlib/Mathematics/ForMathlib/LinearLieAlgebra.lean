/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Andrea Palessandro, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.Mathematics.ForMathlib.Exponential
public import Mathlib.Algebra.Lie.OfAssociative
/-!
# The Lie algebra of a closed subgroup of the units of a Banach algebra

The Lie algebra of a closed group of matrices or bounded operators, defined through the exponential.

## i. Overview

The Lie algebra of a closed group `G` of invertible matrices consists of the `X` whose
one-parameter subgroups `exp (t • X)` lie in `G`. The definition uses only the exponential, so it
is made here for a closed subgroup of the units of any real Banach algebra. Sums and commutators of
such `X` are limits of products of exponentials, which stay in `G` because it is closed.

## ii. Key results

- `ClosedSubgroup.linearLieAlgebra` : the Lie algebra of a closed subgroup of the units.
- `ClosedSubgroup.mem_linearLieAlgebra_of_hasDerivAt` : the derivative at the identity of a curve
  in the subgroup lies in the Lie algebra.
- `ClosedSubgroup.isClosed_linearLieAlgebra` : the Lie algebra is a closed set.
- `ClosedSubgroup.conj_mem_linearLieAlgebra` : conjugation by the subgroup preserves the Lie
  algebra.

## iii. Table of contents

- A. The Lie algebra

## iv. References

* B. C. Hall, An Elementary Introduction to Groups and Representations, p. 40 (the Lie algebra of
  a matrix Lie group is closed under addition,
  https://arxiv.org/pdf/math-ph/0005032#page=46). [ref: hall2000elementary]

-/

@[expose] public section

open Filter Topology NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClosedSubgroup

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {G : ClosedSubgroup 𝔸ˣ}

/-!

## A. The Lie algebra

Mathlib's `GroupLieAlgebra` is the tangent space at the identity of a Lie group. Here `G` is only
a closed group inside an algebra, hence the name `linearLieAlgebra`.

-/

variable (G) in
/-- The Lie algebra of a closed subgroup `G` of the units, the `X` with `expUnit (t • X) ∈ G`
  for every real `t`. -/
def linearLieAlgebra : LieSubalgebra ℝ 𝔸 where
  carrier := {X | ∀ t : ℝ, expUnit (t • X) ∈ G}
  zero_mem' t := by simp
  smul_mem' r X hX t := by
    rw [smul_smul]
    exact hX (t * r)
  add_mem' hX hY := expUnit_smul_add_mem hX hY
  lie_mem' hX hY := expUnit_smul_commutator_mem hX hY

/-- `X` lies in the Lie algebra of a closed subgroup `G` exactly when `expUnit (t • X) ∈ G` for
  every real `t`. -/
lemma mem_linearLieAlgebra_iff {X : 𝔸} :
    X ∈ G.linearLieAlgebra ↔ ∀ t : ℝ, expUnit (t • X) ∈ G := Iff.rfl

variable (G) in
/-- The Lie algebra of a closed subgroup is a closed set. -/
lemma isClosed_linearLieAlgebra : IsClosed (G.linearLieAlgebra : Set 𝔸) :=
  G.isClosed_setOfPred_expUnit_smul_mem

/-- Conjugation by an element of a closed subgroup preserves its Lie algebra. -/
lemma conj_mem_linearLieAlgebra {g : 𝔸ˣ} (hg : g ∈ G) {X : 𝔸} (hX : X ∈ G.linearLieAlgebra) :
    (g : 𝔸) * X * (↑g⁻¹ : 𝔸) ∈ G.linearLieAlgebra :=
  expUnit_smul_conj_mem hg hX

/-- The derivative at the identity of a curve in a closed subgroup lies in its Lie algebra. -/
lemma mem_linearLieAlgebra_of_hasDerivAt {γ : ℝ → 𝔸ˣ} {X : 𝔸} (hγG : ∀ᶠ s in 𝓝 0, γ s ∈ G)
    (h1 : γ 0 = 1) (hγ : HasDerivAt (fun s => (γ s : 𝔸)) X 0) : X ∈ G.linearLieAlgebra :=
  G.expUnit_smul_mem_of_hasDerivAt hγG h1 hγ

end ClosedSubgroup
