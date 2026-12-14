/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!

# Classical XY spins on a graph

The zero-field XY model couples planar unit spins along the edges of a simple graph.

## i. Overview

The direction at a site is specified by a real angle in radians. Only cosines of angle
differences enter the energy, so each angle can be changed by a whole number of turns.
The exchange convention agrees with the classical Ising model in PhyslibAlpha. Positive
coupling favors parallel spins, negative coupling favors antiparallel spins.

On a complete graph, the squared length of the total spin determines the entire energy.
This makes it possible to find a ground state even when the bonds cannot all be satisfied.

## ii. Key results

- `energy_rotate` gives invariance under a common rotation of all spins.
- `energy_complete` expresses the energy in terms of the squared total magnetization.

## iii. Table of contents

- A. Exchange energy
- B. Total magnetization and all-to-all coupling

## iv. References

* S. Bekhechi, B. W. Southern, A. Peles and D. Mouhanna, Short-time dynamics of a family of
  XY noncollinear magnets, p. 1, Eq. (1). [ref: bekhechi_xy]
  https://arxiv.org/pdf/cond-mat/0511640#page=1

-/

@[expose] public section

namespace CondensedMatter

/-- A classical XY model with uniform exchange and no external field. -/
structure XYModel {X : Type*} (graph : SimpleGraph X) where
  /-- Exchange energy per bond, positive for ferromagnetic exchange. -/
  J : ℝ

namespace XYModel

open Real
open scoped Classical

variable {X : Type*} {g : SimpleGraph X}

/-! ## A. Exchange energy -/

/-- Spin directions in radians, with an arbitrary choice of lift at each site. -/
abbrev Configuration (_M : XYModel g) := X → ℝ

/-- Energy of the bonds internal to a finite region with free boundary conditions.
The ordered sum counts each undirected bond twice. -/
noncomputable def energy (M : XYModel g) (Λ : Finset X) (θ : M.Configuration) : ℝ :=
  -(M.J / 2) * ∑ i ∈ Λ, ∑ j ∈ Λ, if g.Adj i j then cos (θ i - θ j) else 0

/-- A ground state minimizes the energy among all spin configurations on the region. -/
def IsGroundState (M : XYModel g) (Λ : Finset X) (θ : M.Configuration) : Prop :=
  ∀ φ, M.energy Λ θ ≤ M.energy Λ φ

/-- A simultaneous rotation of all spins preserves the exchange energy. -/
lemma energy_rotate (M : XYModel g) (Λ : Finset X) (θ : M.Configuration) (α : ℝ) :
    M.energy Λ (fun i => θ i + α) = M.energy Λ θ := by
  simp only [energy, add_sub_add_right_eq_sub]

/-- The energy is independent of the lift chosen for each spin direction. -/
lemma energy_add_turns (M : XYModel g) (Λ : Finset X) (θ : M.Configuration) (n : X → ℤ) :
    M.energy Λ (fun i => θ i + n i * (2 * π)) = M.energy Λ θ := by
  simp only [energy, add_sub_add_comm, ← sub_mul, ← Int.cast_sub, cos_add_int_mul_two_pi]

/-! ## B. Total magnetization and all-to-all coupling -/

/-- Squared magnitude of the sum of the planar unit spins, without dividing by volume. -/
noncomputable def magnetizationSq (Λ : Finset X) (θ : X → ℝ) : ℝ :=
  (∑ i ∈ Λ, cos (θ i)) ^ 2 + (∑ i ∈ Λ, sin (θ i)) ^ 2

/-- The total magnetization vanishes precisely when both spin components sum to zero. -/
lemma magnetizationSq_eq_zero_iff (Λ : Finset X) (θ : X → ℝ) :
    magnetizationSq Λ θ = 0 ↔
      (∑ i ∈ Λ, cos (θ i)) = 0 ∧ (∑ i ∈ Λ, sin (θ i)) = 0 := by
  rw [magnetizationSq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp

/-- Including self-pairs in the spin correlation sum gives the squared magnetization. -/
lemma magnetizationSq_eq_sum (Λ : Finset X) (θ : X → ℝ) :
    magnetizationSq Λ θ = ∑ i ∈ Λ, ∑ j ∈ Λ, cos (θ i - θ j) := by
  simp only [magnetizationSq, cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sq]

/-- For all-to-all coupling, removing the self-pairs subtracts one per spin. -/
lemma energy_complete (M : XYModel (⊤ : SimpleGraph X)) (Λ : Finset X) (θ : M.Configuration) :
    M.energy Λ θ = -(M.J / 2) * (magnetizationSq Λ θ - Λ.card) := by
  rw [energy, magnetizationSq_eq_sum]
  congr 1
  have h (i j : X) : (if (⊤ : SimpleGraph X).Adj i j then cos (θ i - θ j) else 0) =
      cos (θ i - θ j) - if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [hij]
  simp only [SimpleGraph.top_adj] at h ⊢
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

end XYModel

end CondensedMatter
