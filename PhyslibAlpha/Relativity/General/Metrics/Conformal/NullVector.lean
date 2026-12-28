/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Conformal.Basic
public import Mathlib.Tactic.Ring

/-!

# Null vectors and conformal invariance

The quadratic null-cone condition `g_{μν} v^μ v^ν = 0` and its invariance under nonzero conformal
rescalings of the metric

## i. Overview

Light rays propagate along null tangent vectors `v` satisfying `g_{μν} v^μ v^ν = 0`. Because a
conformal rescaling `g ↦ φ g` multiplies the quadratic form by `φ`, it preserves the null cone
identically, explaining why conformally flat metrics cannot bend light rays.

## ii. Key results

- `IsNullVector` : the null-cone predicate `g_{μν} v^μ v^ν = 0`
- `isNullVector_iff` : the null-cone predicate written as the vanishing metric quadratic form
- `isNullVector_conformal_iff` : invariance of the null cone under nonzero conformal rescalings

## iii. Table of contents

- A. Null cones
  - A.1. The null-cone predicate
  - A.2. Conformal invariance of the null cone

## iv. References

* R. M. Wald, *General Relativity* (1984), App. D. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=84). [ref: Carroll1997]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.Conformal

open CoordinateMetric

/-!

## A. Null cones

The light cone is the zero set of the metric quadratic form. A conformal rescaling multiplies that
quadratic form by the conformal factor, so the cone itself is unchanged.

-/

/-!

### A.1. The null-cone predicate

A vector is null when the metric quadratic form vanishes on it.

-/

/-- The null-cone predicate `g_{μν} v^μ v^ν = 0`: the tangent vector `v` is lightlike for the metric
`C` at the point `x`. -/
def IsNullVector {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (v : Fin 1 ⊕ Fin d → ℝ) : Prop :=
  (∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d, C.gComp x μ ν * v μ * v ν) = 0

/-- Characterization of a null vector: the metric quadratic form vanishes. -/
lemma isNullVector_iff {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (v : Fin 1 ⊕ Fin d → ℝ) :
    IsNullVector C x v ↔
      (∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d, C.gComp x μ ν * v μ * v ν) = 0 := Iff.rfl

/-!

### A.2. Conformal invariance of the null cone

Multiplying the quadratic form by a nonzero factor does not change its zero set, so light rays are
conformal invariants: conformally flat spacetimes cannot bend light.

-/

/-- The metric quadratic form of a conformal rescaling is the original one multiplied by the
conformal factor. -/
lemma sum_conformal_gComp {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (v : Fin 1 ⊕ Fin d → ℝ) :
    (∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        (conformal C φ).gComp x μ ν * v μ * v ν) =
      φ x * ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d, C.gComp x μ ν * v μ * v ν := by
  simp only [conformal_gComp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- The null cone is invariant under a conformal rescaling at every point where the conformal
factor does not vanish: `g̃_{μν} v^μ v^ν = 0 ↔ g_{μν} v^μ v^ν = 0`. -/
lemma isNullVector_conformal_iff {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hφ : φ x ≠ 0) (v : Fin 1 ⊕ Fin d → ℝ) :
    IsNullVector (conformal C φ) x v ↔ IsNullVector C x v := by
  simp only [IsNullVector, sum_conformal_gComp, mul_eq_zero, hφ, false_or]

end Metrics.Conformal

end GeneralRelativity
