/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Hessian
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# The Minkowski d'Alembertian of a scalar field

The wave operator `□φ = η^{μν} ∂_μ ∂_ν φ` of flat spacetime, the kinetic operator of a massless
scalar

## i. Overview

In flat spacetime the wave operator is the contraction of the inverse Minkowski metric with the
matrix of second partial derivatives of the field, `□φ = η^{μν} ∂_μ ∂_ν φ`. It is the operator that
appears in the massless Klein-Gordon equation and, in Nordström's scalar theory of gravity, on the
right-hand side of the field equation `R = -6 □φ / φ³` obtained from the conformal metric `φ² η`.

## ii. Key results

- `minkowskiDalembertian` : the wave operator `η^{μν} ∂_μ ∂_ν φ` of flat spacetime
- `minkowskiDalembertian_eq_covariantDalembertian` : the flat wave operator is the invariant
  contraction `g^{μν} ∇_μ∇_ν φ` of a constant metric, so a formula stated with the covariant
  contraction specializes to the flat one

## iii. Table of contents

- A. The wave operator
  - A.1. Definition
  - A.2. Component form

## iv. References

* R. M. Wald, *General Relativity* (1984), App. D. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]

-/

@[expose] public section

namespace GeneralRelativity

namespace CoordinateMetric

open CoordinateMetric SpaceTime

/-!

## A. The wave operator

The d'Alembertian contracts the inverse Minkowski metric against the second partial derivatives of
the field.

-/

/-!

### A.1. Definition

The contraction is taken with the inverse metric of `CoordinateMetric.minkowski`, so the operator
is the flat-spacetime Laplacian with the signature `(-, +, …, +)`.

-/

/-- The Minkowski d'Alembertian `□φ = η^{μν} ∂_μ ∂_ν φ` of a scalar field: the inverse Minkowski
metric contracted against the second partial derivatives of `φ`. -/
noncomputable def minkowskiDalembertian {d : ℕ} (φ : SpaceTime d → ℝ) (x : SpaceTime d) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
    (CoordinateMetric.minkowski d).ginvComp x μ ν * ∂_ μ (fun y => ∂_ ν φ y) x

/-!

### A.2. Component form

The definition is already in components, so the evaluation lemma is the definition itself.

-/

/-- Component form of the Minkowski d'Alembertian: `□φ = ∑ μ ν, η^{μν} ∂_μ ∂_ν φ`. -/
lemma minkowskiDalembertian_def {d : ℕ} (φ : SpaceTime d → ℝ) (x : SpaceTime d) :
    minkowskiDalembertian φ x =
      ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        (CoordinateMetric.minkowski d).ginvComp x μ ν * ∂_ μ (fun y => ∂_ ν φ y) x :=
  rfl

/-- The flat d'Alembertian is the covariant one of the Minkowski metric: the flat metric is
constant, so its connection vanishes and the covariant Hessian is the matrix of second partial
derivatives. -/
lemma minkowskiDalembertian_eq_covariantDalembertian {d : ℕ} (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    minkowskiDalembertian φ x = (CoordinateMetric.minkowski d).covariantDalembertian φ x := by
  rw [minkowskiDalembertian_def,
    CoordinateMetric.covariantDalembertian_const _ φ x (Filter.Eventually.of_forall fun _ => rfl)]

end CoordinateMetric

end GeneralRelativity
