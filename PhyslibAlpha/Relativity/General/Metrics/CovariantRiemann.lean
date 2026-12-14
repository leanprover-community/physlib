/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.CovariantRiemann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The index algebra of the covariant Riemann components

The orientations of the covariant Riemann components of a coordinate metric, and the vanishing of a
component whose first or second pair repeats an index, stated for the metric alone.

## i. Overview

The Kretschmann scalar of a chart is the sum over the four covariant indices of a diagonal weight
times the square of a covariant Riemann component. The nonvanishing components of a static diagonal
chart are stated in a few orientations, but each of them enters that sum in all the orientations of
its indices: the algebraic symmetries of the curvature move the indices around and at most change
the sign, so the square of an oriented component agrees with the square of the stated one.

Those orientations are pure index algebra on `covariantRiemannComp`, independent of the chart, and
this module records them once for every chart that needs them. The chart folders keep only what is
genuinely theirs: the closed forms of the components, the vanishing of the components their chart
specific Christoffel symbols force, and the Kretschmann sum itself.

The four directions of the spacetime are written `idxT`, `idxR`, `idxH` and `idxP` below.

## ii. Key results

- `Metrics.sq_trrt` and its siblings : the square of a covariant component in an orientation related
  to the stated one by the algebraic symmetries of the curvature, for the 123 orientations that the
  static diagonal charts use.
- `Metrics.self_first`, `Metrics.self_last` : a covariant component whose first or second pair
  repeats an index vanishes.

## iii. Table of contents

- A. Orientations of the covariant components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics

local notation "idxT" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "idxR" => (Sum.inr 0 : Fin 1 ⊕ Fin 3)
local notation "idxH" => (Sum.inr 1 : Fin 1 ⊕ Fin 3)
local notation "idxP" => (Sum.inr 2 : Fin 1 ⊕ Fin 3)

/-!

## A. Orientations of the covariant components

Each square is the square of a component in another orientation: the symmetries move the indices and
change at most the sign, which the square forgets.

Every lemma of this section names its two orientations by the four directions in the order of their
indices, so `sq_trrt` relates `(t, r, r, t)` to `(t, r, t, r)`, and each proof is one or two
applications of the symmetries: antisymmetry within a pair, or symmetry between the two pairs. The
docstring of each lemma repeats this for the orientations it uses, so the names can be read as a
table.

-/

lemma self_first (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (ρ μ ν : Fin 1 ⊕ Fin 3) : C.covariantRiemannComp x ρ ρ μ ν = 0 := by
  have h := C.covariantRiemannComp_skew_first hdom hgC2 ρ ρ μ ν
  linarith

/-- A covariant component whose second pair repeats an index vanishes: antisymmetry of the pair. -/
lemma self_last (C : CoordinateMetric 3) (x : SpaceTime 3) (ρ σ μ : Fin 1 ⊕ Fin 3) :
    C.covariantRiemannComp x ρ σ μ μ = 0 := by
  have h := C.covariantRiemannComp_skew_last x ρ σ μ μ
  linarith

/-- `(t, r, r, t)` and `(t, r, t, r)` have equal squares: antisymmetry in the last pair. -/
lemma sq_trrt (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxR idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxR ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxR idxR idxT]
  ring

/-- `(t, r, h, t)` and `(t, r, t, h)` have equal squares: antisymmetry in the last pair. -/
lemma sq_trht (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxR idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxR idxH idxT]
  ring

/-- `(t, r, h, r)` and `(t, r, r, h)` have equal squares: antisymmetry in the last pair. -/
lemma sq_trhr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxR idxH idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxR idxH idxR]
  ring

/-- `(t, r, p, t)` and `(t, r, t, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_trpt (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxR idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxR idxP idxT]
  ring

/-- `(t, r, p, r)` and `(t, r, r, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_trpr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxR idxP idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxR idxP idxR]
  ring

/-- `(t, r, p, h)` and `(t, r, h, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_trph (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxR idxP idxH ^ 2 =
      C.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxR idxP idxH]
  ring

/-- `(t, h, t, r)` and `(t, r, t, h)` have equal squares: symmetry between the two pairs. -/
lemma sq_thtr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxT idxH idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxH idxT idxR]

/-- `(t, h, r, t)` and `(t, r, t, h)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_thrt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxT idxH idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxH idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxH idxT idxR]
  ring

/-- `(t, h, h, t)` and `(t, h, t, h)` have equal squares: antisymmetry in the last pair. -/
lemma sq_thht (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxH idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxH idxH idxT]
  ring

/-- `(t, h, h, r)` and `(t, h, r, h)` have equal squares: antisymmetry in the last pair. -/
lemma sq_thhr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxH idxH idxR ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxH idxH idxR]
  ring

/-- `(t, h, p, t)` and `(t, h, t, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_thpt (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxH idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxH idxP idxT]
  ring

/-- `(t, h, p, r)` and `(t, h, r, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_thpr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxH idxP idxR ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxH idxP idxR]
  ring

/-- `(t, h, p, h)` and `(t, h, h, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_thph (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxH idxP idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxH idxP idxH]
  ring

/-- `(t, p, t, r)` and `(t, r, t, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_tptr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxT idxP idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxR]

/-- `(t, p, t, h)` and `(t, h, t, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_tpth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxT idxP idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxH]

/-- `(t, p, r, t)` and `(t, r, t, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_tprt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxT idxP idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxP idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxR]
  ring

/-- `(t, p, h, t)` and `(t, h, t, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_tpht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxT idxP idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxP idxH idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxH]
  ring

/-- `(t, p, h, r)` and `(t, p, r, h)` have equal squares: antisymmetry in the last pair. -/
lemma sq_tphr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxP idxH idxR ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxP idxH idxR]
  ring

/-- `(t, p, p, t)` and `(t, p, t, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_tppt (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxP idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxP idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxP idxP idxT]
  ring

/-- `(t, p, p, r)` and `(t, p, r, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_tppr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxP idxP idxR ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxP idxP idxR]
  ring

/-- `(t, p, p, h)` and `(t, p, h, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_tpph (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxT idxP idxP idxH ^ 2 =
      C.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxT idxP idxP idxH]
  ring

/-- `(r, t, t, r)` and `(t, r, t, r)` have equal squares: antisymmetry in the first pair. -/
lemma sq_rttr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxR ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxT idxR]
  ring

/-- `(r, t, t, h)` and `(t, r, t, h)` have equal squares: antisymmetry in the first pair. -/
lemma sq_rtth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxT idxH]
  ring

/-- `(r, t, t, p)` and `(t, r, t, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_rttp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxT idxP]
  ring

/-- `(r, t, r, t)` and `(t, r, t, r)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_rtrt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxR ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxR idxT,
    C.covariantRiemannComp_skew_last x idxT idxR idxR idxT]
  ring

/-- `(r, t, r, h)` and `(t, r, r, h)` have equal squares: antisymmetry in the first pair. -/
lemma sq_rtrh (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxR idxH ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxR idxH]
  ring

/-- `(r, t, r, p)` and `(t, r, r, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_rtrp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxR idxP ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxR idxP]
  ring

/-- `(r, t, h, t)` and `(t, r, t, h)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_rtht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxH idxT,
    C.covariantRiemannComp_skew_last x idxT idxR idxH idxT]
  ring

/-- `(r, t, h, r)` and `(t, r, r, h)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_rthr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxH idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxH idxR,
    C.covariantRiemannComp_skew_last x idxT idxR idxH idxR]
  ring

/-- `(r, t, h, p)` and `(t, r, h, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_rthp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxH idxP ^ 2 =
      C.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxH idxP]
  ring

/-- `(r, t, p, t)` and `(t, r, t, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_rtpt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxP idxT,
    C.covariantRiemannComp_skew_last x idxT idxR idxP idxT]
  ring

/-- `(r, t, p, r)` and `(t, r, r, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_rtpr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxP idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxP idxR,
    C.covariantRiemannComp_skew_last x idxT idxR idxP idxR]
  ring

/-- `(r, t, p, h)` and `(t, r, h, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_rtph (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxT idxP idxH ^ 2 =
      C.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxR idxT idxP idxH,
    C.covariantRiemannComp_skew_last x idxT idxR idxP idxH]
  ring

/-- `(r, h, t, r)` and `(t, r, r, h)` have equal squares: symmetry between the two pairs. -/
lemma sq_rhtr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxH idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxR]

/-- `(r, h, t, h)` and `(t, h, r, h)` have equal squares: symmetry between the two pairs. -/
lemma sq_rhth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxH idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxH]

/-- `(r, h, t, p)` and `(t, p, r, h)` have equal squares: symmetry between the two pairs. -/
lemma sq_rhtp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxH idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxP]

/-- `(r, h, r, t)` and `(t, r, r, h)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_rhrt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxH idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxH idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxR]
  ring

/-- `(r, h, h, t)` and `(t, h, r, h)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_rhht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxH idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxH idxH idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxH]
  ring

/-- `(r, h, h, r)` and `(r, h, r, h)` have equal squares: antisymmetry in the last pair. -/
lemma sq_rhhr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxR idxH idxH idxR ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxH idxH idxR]
  ring

/-- `(r, h, p, t)` and `(t, p, r, h)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_rhpt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxH idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxH idxP idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxP]
  ring

/-- `(r, h, p, r)` and `(r, h, r, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_rhpr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxR idxH idxP idxR ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxH idxP idxR]
  ring

/-- `(r, h, p, h)` and `(r, h, h, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_rhph (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxR idxH idxP idxH ^ 2 =
      C.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxH idxP idxH]
  ring

/-- `(r, p, t, r)` and `(t, r, r, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_rptr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxP idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxR]

/-- `(r, p, t, h)` and `(t, h, r, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_rpth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxP idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxH]

/-- `(r, p, t, p)` and `(t, p, r, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_rptp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxP idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxP]

/-- `(r, p, r, t)` and `(t, r, r, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_rprt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxP idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxP idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxR]
  ring

/-- `(r, p, r, h)` and `(r, h, r, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_rprh (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxP idxR idxH ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxR idxH]

/-- `(r, p, h, t)` and `(t, h, r, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_rpht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxP idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxP idxH idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxH]
  ring

/-- `(r, p, h, r)` and `(r, h, r, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_rphr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxP idxH idxR ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxP idxH idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxR idxH]
  ring

/-- `(r, p, p, t)` and `(t, p, r, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_rppt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxR idxP idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxP idxP idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxP]
  ring

/-- `(r, p, p, r)` and `(r, p, r, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_rppr (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxR idxP idxP idxR ^ 2 =
      C.covariantRiemannComp x idxR idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxP idxP idxR]
  ring

/-- `(r, p, p, h)` and `(r, p, h, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_rpph (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxR idxP idxP idxH ^ 2 =
      C.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxR idxP idxP idxH]
  ring

/-- `(h, t, t, r)` and `(t, r, t, h)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_httr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxT idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxH idxT idxR]
  ring

/-- `(h, t, t, h)` and `(t, h, t, h)` have equal squares: antisymmetry in the first pair. -/
lemma sq_htth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxT idxH]
  ring

/-- `(h, t, t, p)` and `(t, h, t, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_http (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxT idxP]
  ring

/-- `(h, t, r, t)` and `(t, r, t, h)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_htrt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxR idxT,
    C.covariantRiemannComp_skew_last x idxT idxH idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxH idxT idxR]
  ring

/-- `(h, t, r, h)` and `(t, h, r, h)` have equal squares: antisymmetry in the first pair. -/
lemma sq_htrh (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxR idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxR idxH]
  ring

/-- `(h, t, r, p)` and `(t, h, r, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_htrp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxR idxP ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxR idxP]
  ring

/-- `(h, t, h, t)` and `(t, h, t, h)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_htht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxH idxT,
    C.covariantRiemannComp_skew_last x idxT idxH idxH idxT]
  ring

/-- `(h, t, h, r)` and `(t, h, r, h)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_hthr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxH idxR ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxH idxR,
    C.covariantRiemannComp_skew_last x idxT idxH idxH idxR]
  ring

/-- `(h, t, h, p)` and `(t, h, h, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_hthp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxH idxP ^ 2 =
      C.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxH idxP]
  ring

/-- `(h, t, p, t)` and `(t, h, t, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_htpt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxP idxT,
    C.covariantRiemannComp_skew_last x idxT idxH idxP idxT]
  ring

/-- `(h, t, p, r)` and `(t, h, r, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_htpr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxP idxR ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxP idxR,
    C.covariantRiemannComp_skew_last x idxT idxH idxP idxR]
  ring

/-- `(h, t, p, h)` and `(t, h, h, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_htph (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxT idxP idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxT idxP idxH,
    C.covariantRiemannComp_skew_last x idxT idxH idxP idxH]
  ring

/-- `(h, r, t, r)` and `(t, r, r, h)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_hrtr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxT idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxR]
  ring

/-- `(h, r, t, h)` and `(t, h, r, h)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_hrth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxT idxH,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxH]
  ring

/-- `(h, r, t, p)` and `(t, p, r, h)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_hrtp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxT idxP,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxP]
  ring

/-- `(h, r, r, t)` and `(t, r, r, h)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_hrrt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxR idxT,
    C.covariantRiemannComp_skew_last x idxR idxH idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxR]
  ring

/-- `(h, r, r, h)` and `(r, h, r, h)` have equal squares: antisymmetry in the first pair. -/
lemma sq_hrrh (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxR idxH ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxR idxH]
  ring

/-- `(h, r, r, p)` and `(r, h, r, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_hrrp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxR idxP ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxR idxP]
  ring

/-- `(h, r, h, t)` and `(t, h, r, h)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_hrht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxH idxT,
    C.covariantRiemannComp_skew_last x idxR idxH idxH idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxH]
  ring

/-- `(h, r, h, r)` and `(r, h, r, h)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_hrhr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxH idxR ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxH idxR,
    C.covariantRiemannComp_skew_last x idxR idxH idxH idxR]
  ring

/-- `(h, r, h, p)` and `(r, h, h, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_hrhp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxH idxP ^ 2 =
      C.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxH idxP]
  ring

/-- `(h, r, p, t)` and `(t, p, r, h)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_hrpt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxP idxT,
    C.covariantRiemannComp_skew_last x idxR idxH idxP idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxH idxT idxP]
  ring

/-- `(h, r, p, r)` and `(r, h, r, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_hrpr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxP idxR ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxP idxR,
    C.covariantRiemannComp_skew_last x idxR idxH idxP idxR]
  ring

/-- `(h, r, p, h)` and `(r, h, h, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_hrph (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxR idxP idxH ^ 2 =
      C.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxH idxR idxP idxH,
    C.covariantRiemannComp_skew_last x idxR idxH idxP idxH]
  ring

/-- `(h, p, t, r)` and `(t, r, h, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_hptr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxR]

/-- `(h, p, t, h)` and `(t, h, h, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_hpth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxH]

/-- `(h, p, t, p)` and `(t, p, h, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_hptp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxP]

/-- `(h, p, r, t)` and `(t, r, h, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_hprt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxH idxP idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxR]
  ring

/-- `(h, p, r, h)` and `(r, h, h, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_hprh (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxR idxH ^ 2 =
      C.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxH]

/-- `(h, p, r, p)` and `(r, p, h, p)` have equal squares: symmetry between the two pairs. -/
lemma sq_hprp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxR idxP ^ 2 =
      C.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxP]

/-- `(h, p, h, t)` and `(t, h, h, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_hpht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxH idxP idxH idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxH]
  ring

/-- `(h, p, h, r)` and `(r, h, h, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_hphr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxH idxR ^ 2 =
      C.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxH idxP idxH idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxH]
  ring

/-- `(h, p, p, t)` and `(t, p, h, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_hppt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxH idxP idxP idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxP]
  ring

/-- `(h, p, p, r)` and `(r, p, h, p)` have equal squares:
antisymmetry in the last pair, then symmetry between the two pairs. -/
lemma sq_hppr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxH idxP idxP idxR ^ 2 =
      C.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxH idxP idxP idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxP]
  ring

/-- `(h, p, p, h)` and `(h, p, h, p)` have equal squares: antisymmetry in the last pair. -/
lemma sq_hpph (C : CoordinateMetric 3) (x : SpaceTime 3) :
    C.covariantRiemannComp x idxH idxP idxP idxH ^ 2 =
      C.covariantRiemannComp x idxH idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_last x idxH idxP idxP idxH]
  ring

/-- `(p, t, t, r)` and `(t, r, t, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_pttr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxT idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxR]
  ring

/-- `(p, t, t, h)` and `(t, h, t, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_ptth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxT idxH,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxH]
  ring

/-- `(p, t, t, p)` and `(t, p, t, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_pttp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxT idxP]
  ring

/-- `(p, t, r, t)` and `(t, r, t, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_ptrt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxR idxT,
    C.covariantRiemannComp_skew_last x idxT idxP idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxR]
  ring

/-- `(p, t, r, h)` and `(t, p, r, h)` have equal squares: antisymmetry in the first pair. -/
lemma sq_ptrh (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxR idxH ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxR idxH]
  ring

/-- `(p, t, r, p)` and `(t, p, r, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_ptrp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxR idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxR idxP]
  ring

/-- `(p, t, h, t)` and `(t, h, t, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_ptht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxH idxT,
    C.covariantRiemannComp_skew_last x idxT idxP idxH idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxT idxP idxT idxH]
  ring

/-- `(p, t, h, r)` and `(t, p, r, h)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_pthr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxH idxR ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxH ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxH idxR,
    C.covariantRiemannComp_skew_last x idxT idxP idxH idxR]
  ring

/-- `(p, t, h, p)` and `(t, p, h, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_pthp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxH idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxH idxP]
  ring

/-- `(p, t, p, t)` and `(t, p, t, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_ptpt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxP idxT idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxP idxT,
    C.covariantRiemannComp_skew_last x idxT idxP idxP idxT]
  ring

/-- `(p, t, p, r)` and `(t, p, r, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_ptpr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxP idxR ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxP idxR,
    C.covariantRiemannComp_skew_last x idxT idxP idxP idxR]
  ring

/-- `(p, t, p, h)` and `(t, p, h, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_ptph (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxT idxP idxH ^ 2 =
      C.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxT idxP idxH,
    C.covariantRiemannComp_skew_last x idxT idxP idxP idxH]
  ring

/-- `(p, r, t, r)` and `(t, r, r, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_prtr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxT idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxR]
  ring

/-- `(p, r, t, h)` and `(t, h, r, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_prth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxT idxH,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxH]
  ring

/-- `(p, r, t, p)` and `(t, p, r, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_prtp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxT idxP,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxP]
  ring

/-- `(p, r, r, t)` and `(t, r, r, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_prrt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxR idxT,
    C.covariantRiemannComp_skew_last x idxR idxP idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxR]
  ring

/-- `(p, r, r, h)` and `(r, h, r, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_prrh (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxR idxH ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxR idxH,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxR idxH]
  ring

/-- `(p, r, r, p)` and `(r, p, r, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_prrp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxR idxP ^ 2 =
      C.covariantRiemannComp x idxR idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxR idxP]
  ring

/-- `(p, r, h, t)` and `(t, h, r, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_prht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxH idxT,
    C.covariantRiemannComp_skew_last x idxR idxP idxH idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxH]
  ring

/-- `(p, r, h, r)` and `(r, h, r, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_prhr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxH idxR ^ 2 =
      C.covariantRiemannComp x idxR idxH idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxH idxR,
    C.covariantRiemannComp_skew_last x idxR idxP idxH idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxR idxH]
  ring

/-- `(p, r, h, p)` and `(r, p, h, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_prhp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxH idxP ^ 2 =
      C.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxH idxP]
  ring

/-- `(p, r, p, t)` and `(t, p, r, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_prpt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxP idxT,
    C.covariantRiemannComp_skew_last x idxR idxP idxP idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxR idxP idxT idxP]
  ring

/-- `(p, r, p, r)` and `(r, p, r, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_prpr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxP idxR ^ 2 =
      C.covariantRiemannComp x idxR idxP idxR idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxP idxR,
    C.covariantRiemannComp_skew_last x idxR idxP idxP idxR]
  ring

/-- `(p, r, p, h)` and `(r, p, h, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_prph (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxR idxP idxH ^ 2 =
      C.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxR idxP idxH,
    C.covariantRiemannComp_skew_last x idxR idxP idxP idxH]
  ring

/-- `(p, h, t, r)` and `(t, r, h, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_phtr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxT idxR ^ 2 =
      C.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxT idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxR]
  ring

/-- `(p, h, t, h)` and `(t, h, h, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_phth (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxT idxH ^ 2 =
      C.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxT idxH,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxH]
  ring

/-- `(p, h, t, p)` and `(t, p, h, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_phtp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxT idxP ^ 2 =
      C.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxT idxP,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxP]
  ring

/-- `(p, h, r, t)` and `(t, r, h, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_phrt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxR idxT ^ 2 =
      C.covariantRiemannComp x idxT idxR idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxR idxT,
    C.covariantRiemannComp_skew_last x idxH idxP idxR idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxR]
  ring

/-- `(p, h, r, h)` and `(r, h, h, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_phrh (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxR idxH ^ 2 =
      C.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxR idxH,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxH]
  ring

/-- `(p, h, r, p)` and `(r, p, h, p)` have equal squares:
antisymmetry in the first pair, then symmetry between the two pairs. -/
lemma sq_phrp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxR idxP ^ 2 =
      C.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxR idxP,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxP]
  ring

/-- `(p, h, h, t)` and `(t, h, h, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_phht (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxH idxT ^ 2 =
      C.covariantRiemannComp x idxT idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxH idxT,
    C.covariantRiemannComp_skew_last x idxH idxP idxH idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxH]
  ring

/-- `(p, h, h, r)` and `(r, h, h, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_phhr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxH idxR ^ 2 =
      C.covariantRiemannComp x idxR idxH idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxH idxR,
    C.covariantRiemannComp_skew_last x idxH idxP idxH idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxH]
  ring

/-- `(p, h, h, p)` and `(h, p, h, p)` have equal squares: antisymmetry in the first pair. -/
lemma sq_phhp (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxH idxP ^ 2 =
      C.covariantRiemannComp x idxH idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxH idxP]
  ring

/-- `(p, h, p, t)` and `(t, p, h, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_phpt (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxP idxT ^ 2 =
      C.covariantRiemannComp x idxT idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxP idxT,
    C.covariantRiemannComp_skew_last x idxH idxP idxP idxT,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxT idxP]
  ring

/-- `(p, h, p, r)` and `(r, p, h, p)` have equal squares:
antisymmetry in the first pair, then in the last pair, then
symmetry between the two pairs. -/
lemma sq_phpr (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxP idxR ^ 2 =
      C.covariantRiemannComp x idxR idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxP idxR,
    C.covariantRiemannComp_skew_last x idxH idxP idxP idxR,
    C.covariantRiemannComp_pair_symm hdom hgC2 idxH idxP idxR idxP]
  ring

/-- `(p, h, p, h)` and `(h, p, h, p)` have equal squares:
antisymmetry in the first pair, then antisymmetry in the last pair. -/
lemma sq_phph (C : CoordinateMetric 3) (x : SpaceTime 3)
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.covariantRiemannComp x idxP idxH idxP idxH ^ 2 =
      C.covariantRiemannComp x idxH idxP idxH idxP ^ 2 := by
  rw [C.covariantRiemannComp_skew_first hdom hgC2 idxP idxH idxP idxH,
    C.covariantRiemannComp_skew_last x idxH idxP idxP idxH]
  ring

end Metrics

end GeneralRelativity
