/-
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
/-!

# Homomorphisms into compact groups

A group homomorphism into a compact Hausdorff group sends every element conjugate to its own
powers to `1`, which makes every such homomorphism out of `SL(2, ℝ)` or `SL(2, ℂ)` trivial.

## i. Overview

In a compact group the powers `x ^ n` of an element return arbitrarily close to `1`, and in a
compact Hausdorff group the conjugacy class of `x` is closed. So if `x` is conjugate to `x ^ n`
for all large `n`, then `x` is conjugate to `1`, that is `x = 1` (A). A group homomorphism
preserves conjugacy, so it sends an element conjugate to its large powers to `1`, whether or not
it is continuous.

In `SL(ι, F)` the transvection `1 + b • E i j` has `n`-th power `1 + (n * b) • E i j`, and the
diagonal matrix with entries `a` and `a⁻¹` in positions `i` and `j` conjugates it to
`1 + (a * a * b) • E i j`. A transvection is therefore conjugate to its `n`-th power whenever `n`
is a non-zero square in `F` (B).

When `F` has characteristic zero and every natural number is a square in `F`, as for `ℝ` and `ℂ`,
a homomorphism from `SL(ι, F)` to a compact Hausdorff group sends every transvection to `1`. The
transvections generate `SL(2, F)`, so every such homomorphism out of `SL(2, F)` is trivial (C).

The unitary group `U(n)` is a compact Hausdorff group (D), so `SL(2, ℝ)` and `SL(2, ℂ)` have no
non-trivial homomorphism to `U(n)`: they have no non-trivial finite-dimensional unitary
representation, continuous or not. Groups with no non-trivial continuous homomorphism to a
compact group were named *minimally almost periodic* by von Neumann.

## ii. Key results

- `eq_one_of_eventually_isConj_pow` : in a compact Hausdorff group, an element conjugate to all
  its large powers is `1`.
- `MonoidHom.map_eq_one_of_eventually_isConj_pow` : a homomorphism to a compact Hausdorff group
  sends an element conjugate to all its large powers to `1`.
- `Matrix.SpecialLinearGroup.isConj_transvection_pow` : a transvection is conjugate to its `n`-th
  power when `n` is a non-zero square.
- `Matrix.SL2.monoidHom_eq_one` : every homomorphism from `SL(2, F)` to a compact Hausdorff group
  is trivial.
- `Matrix.isCompact_unitaryGroup` : the unitary group is compact.

## iii. Table of contents

- A. Elements conjugate to their powers
- B. Transvections are conjugate to their powers
- C. Homomorphisms from the special linear group
- D. The unitary group is compact

## iv. References

* J. von Neumann and E. P. Wigner, *Minimally almost periodic groups*, Annals of Mathematics 41
  (1940), 746–750. [ref: von_neumann_wigner_1940]

-/

@[expose] public section

open Filter Topology

/-!

## A. Elements conjugate to their powers

-/

section ConjPow

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]

/-- A conjugacy class of a compact Hausdorff group is closed. -/
lemma isClosed_conjugatesOf (x : K) : IsClosed (conjugatesOf x) := by
  have h : conjugatesOf x = Set.range fun g : K => g * x * g⁻¹ := by
    ext y
    simp [conjugatesOf, isConj_iff]
  rw [h]
  exact (isCompact_range (by fun_prop)).isClosed

/-- In a compact Hausdorff group, an element which is conjugate to all its large powers is `1`.
The powers of the element accumulate at `1` and its conjugacy class is closed, so `1` is one of
its conjugates. -/
lemma eq_one_of_eventually_isConj_pow {x : K} (h : ∀ᶠ n : ℕ in atTop, IsConj x (x ^ n)) :
    x = 1 :=
  isConj_one_left.mp <| isClosed_iff_clusterPt.mp (isClosed_conjugatesOf x) 1 <|
    (mapClusterPt_one_atTop_pow x).clusterPt.mono (le_principal_iff.mpr h)

/-- A group homomorphism to a compact Hausdorff group sends an element which is conjugate to all
its large powers to `1`. The homomorphism need not be continuous. -/
lemma MonoidHom.map_eq_one_of_eventually_isConj_pow (φ : G →* K) {g : G}
    (h : ∀ᶠ n : ℕ in atTop, IsConj g (g ^ n)) : φ g = 1 :=
  eq_one_of_eventually_isConj_pow <| h.mono fun n hn => by simpa using φ.map_isConj hn

end ConjPow

namespace Matrix

/-!

## B. Transvections are conjugate to their powers

-/

namespace SpecialLinearGroup

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- The `n`-th power of the transvection `1 + b • E i j` is the transvection
`1 + (n * b) • E i j`. -/
lemma transvection_pow {i j : ι} (hij : i ≠ j) (b : F) (n : ℕ) :
    transvection hij b ^ n = transvection hij (n * b) := by
  induction n with
  | zero => simp [transvection_coeff_zero]
  | succ n ih => rw [pow_succ, ih, ← transvection_add, Nat.cast_succ, add_one_mul]

/-- Conjugating the transvection `1 + b • E i j` by the diagonal matrix with entries `a` and
`a⁻¹` in positions `i` and `j` gives the transvection `1 + (a * a * b) • E i j`. -/
lemma diag2n_mul_transvection_mul_inv {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) (b : F) :
    diag2n hij a ha * transvection hij b * (diag2n hij a ha)⁻¹ =
      transvection hij (a * a * b) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext k l
  simp only [coe_mul, diag2n_coe, transvection_coe, diagonal_mul, mul_diagonal]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    simp [hij, hij.symm, mul_assoc, mul_left_comm a b, ha]
  · rcases eq_or_ne k l with rfl | hkl
    · simp [h, mul_comm]
    · simp [h, hkl]

/-- A transvection is conjugate to its `n`-th power when `n` is a non-zero square of the
field. -/
lemma isConj_transvection_pow {i j : ι} (hij : i ≠ j) (b : F) {n : ℕ} (hn : (n : F) ≠ 0)
    (h : IsSquare (n : F)) : IsConj (transvection hij b) (transvection hij b ^ n) := by
  obtain ⟨a, ha⟩ := h
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hn (by simpa using ha)
  rw [isConj_iff, transvection_pow, ha]
  exact ⟨diag2n hij a ha0, diag2n_mul_transvection_mul_inv hij a ha0 b⟩

/-!

## C. Homomorphisms from the special linear group

-/

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [CharZero F]

/-- Over a field of characteristic zero in which every natural number is a square, such as `ℝ`
or `ℂ`, a group homomorphism from the special linear group to a compact Hausdorff group sends
every transvection to `1`. -/
lemma map_transvection_eq_one (hF : ∀ n : ℕ, IsSquare (n : F)) (φ : SpecialLinearGroup ι F →* K)
    {i j : ι} (hij : i ≠ j) (b : F) : φ (transvection hij b) = 1 :=
  φ.map_eq_one_of_eventually_isConj_pow <| (eventually_ne_atTop 0).mono fun n hn =>
    isConj_transvection_pow hij b (Nat.cast_ne_zero.mpr hn) (hF n)

end SpecialLinearGroup

open MatrixGroups in
/-- Over a field `F` of characteristic zero in which every natural number is a square, such as
`ℝ` or `ℂ`, every group homomorphism from `SL(2, F)` to a compact Hausdorff group is trivial.
The homomorphism need not be continuous. -/
lemma SL2.monoidHom_eq_one {F K : Type*} [Field F] [CharZero F] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (hF : ∀ n : ℕ, IsSquare (n : F))
    (φ : SL(2, F) →* K) : φ = 1 := by
  ext A
  exact SL2.transvection_induction (fun A => φ A = 1)
    (fun _ _ hij b => SpecialLinearGroup.map_transvection_eq_one hF φ hij b)
    (fun A B hA hB => by rw [map_mul, hA, hB, mul_one]) A

/-!

## D. The unitary group is compact

-/

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The unitary matrices form a compact set, being closed with entries of modulus at most one. -/
lemma isCompact_unitaryGroup : IsCompact (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have hK : IsCompact ((Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : 𝕜) 1) : Set (Matrix n n 𝕜)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix n n 𝕜)) fun U hU i _ j _ => ?_
  simpa using entry_norm_bound_of_unitary hU i j

instance : CompactSpace (unitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

end Matrix
