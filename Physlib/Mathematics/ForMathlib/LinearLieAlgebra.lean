/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Andrea Palessandro, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.Mathematics.ForMathlib.LieProductFormula
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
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

- A. Limits in a closed subgroup
- B. Exponentials in a closed subgroup
- C. The Lie algebra

## iv. References

* B. C. Hall, An Elementary Introduction to Groups and Representations, p. 40 (the Lie algebra of
  a matrix Lie group is closed under addition,
  https://arxiv.org/pdf/math-ph/0005032#page=46). [ref: hall2000elementary]

-/

@[expose] public section

open Filter Topology NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClosedSubgroup

/-!

## A. Limits in a closed subgroup

-/

/-- A closed subgroup of the units contains every unit that is a limit of its elements in the
  ring. -/
lemma mem_of_tendsto_val {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    (G : ClosedSubgroup Rˣ) {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Rˣ} {a : Rˣ}
    (hu : ∀ᶠ i in l, u i ∈ G) (h : Tendsto (fun i => (u i : R)) l (𝓝 (a : R))) : a ∈ G :=
  G.isClosed'.mem_of_tendsto (Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff.2 h) hu

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  (G : ClosedSubgroup 𝔸ˣ)

/-!

## B. Exponentials in a closed subgroup

The key step is that a curve in `G` leaving the identity with derivative `X` already forces the
one-parameter subgroup of `X` into `G`.

-/

/-- A closed subgroup containing a curve through the identity with derivative `X` contains each
  `expUnit (t • X)`. -/
lemma expUnit_smul_mem_of_hasDerivAt {γ : ℝ → 𝔸ˣ} {X : 𝔸} (hγG : ∀ᶠ s in 𝓝 0, γ s ∈ G)
    (h1 : γ 0 = 1) (hγ : HasDerivAt (fun s => (γ s : 𝔸)) X 0) (t : ℝ) :
    expUnit (t • X) ∈ G := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * t) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const t
  refine G.mem_of_tendsto_val (u := fun n : ℕ => γ ((n : ℝ)⁻¹ * t) ^ n)
    ((hs.eventually hγG).mono fun n hn => pow_mem hn n) ?_
  simpa using tendsto_pow_of_hasDerivAt (by simp [h1]) hγ t

/-- The `X` whose one-parameter subgroups lie in a closed subgroup form a closed set. -/
lemma isClosed_setOfPred_expUnit_smul_mem : IsClosed {X : 𝔸 | ∀ t : ℝ, expUnit (t • X) ∈ G} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t =>
    G.isClosed'.preimage (continuous_expUnit.comp (continuous_const_smul t))

variable {G}

/-- If the one-parameter subgroups of `X` and `Y` lie in a closed subgroup, so does that of
  `X + Y`. -/
lemma expUnit_smul_add_mem {X Y : 𝔸} (hX : ∀ t : ℝ, expUnit (t • X) ∈ G)
    (hY : ∀ t : ℝ, expUnit (t • Y) ∈ G) (t : ℝ) : expUnit (t • (X + Y)) ∈ G :=
  G.expUnit_smul_mem_of_hasDerivAt (γ := fun s => expUnit (s • X) * expUnit (s • Y))
    (.of_forall fun s => mul_mem (hX s) (hY s)) (by simp)
    (hasDerivAt_exp_smul_mul_exp_smul_zero X Y) t

/-- If the one-parameter subgroup of `X` lies in a closed subgroup, so does that of
  `g * X * g⁻¹` for `g` in the subgroup. -/
lemma expUnit_smul_conj_mem {g : 𝔸ˣ} (hg : g ∈ G) {X : 𝔸} (hX : ∀ t : ℝ, expUnit (t • X) ∈ G)
    (t : ℝ) : expUnit (t • ((g : 𝔸) * X * (↑g⁻¹ : 𝔸))) ∈ G := by
  rw [← smul_mul_assoc, ← mul_smul_comm, expUnit_conj]
  exact mul_mem (mul_mem hg (hX t)) (inv_mem hg)

/-- If the one-parameter subgroups of `X` and `Y` lie in a closed subgroup, so does that of
  `X * Y - Y * X`. -/
lemma expUnit_smul_commutator_mem {X Y : 𝔸} (hX : ∀ t : ℝ, expUnit (t • X) ∈ G)
    (hY : ∀ t : ℝ, expUnit (t • Y) ∈ G) (t : ℝ) : expUnit (t • (X * Y - Y * X)) ∈ G := by
  have hconj (s b : ℝ) : expUnit (b • (exp (s • X) * Y * exp (-(s • X)))) ∈ G :=
    expUnit_smul_conj_mem (hX s) hY b
  have hneg (b : ℝ) : expUnit (b • -Y) ∈ G := by simpa using hY (-b)
  refine G.isClosed_setOfPred_expUnit_smul_mem.mem_of_tendsto
    (hasDerivAt_exp_smul_mul_mul_exp_neg_smul_zero (𝕂 := ℝ) X Y).tendsto_slope_zero
    (.of_forall fun s b => ?_) t
  simpa [smul_smul, sub_eq_add_neg] using expUnit_smul_add_mem (hconj s) hneg (b * s⁻¹)

/-!

## C. The Lie algebra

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
