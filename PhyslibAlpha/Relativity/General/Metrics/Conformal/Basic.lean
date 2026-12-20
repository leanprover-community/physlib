/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import Mathlib.Tactic.Ring

/-!

# Conformal rescalings of a coordinate metric

Conformal transformations `g̃ = φ g` of a spacetime metric and their inverse `φ⁻¹ g⁻¹`

## i. Overview

A conformal rescaling multiplies a spacetime metric `g_{μν}` by a nowhere-vanishing scalar factor
`φ`, and the inverse metric by `φ⁻¹`. On a coordinate chart the rescaled metric is again a
`CoordinateMetric`, so the rescaling is packaged as `conformal` with the domain restricted to the
points where `φ` does not vanish. This is the Jordan-to-Einstein frame transformation of
scalar-tensor theories, and the setting for conformally flat spacetimes such as Nordström's.

## ii. Key results

- `conformal` : the rescaled metric `φ g` with inverse `φ⁻¹ g⁻¹` as a `CoordinateMetric`
- `conformal_gComp`, `conformal_ginvComp` : its component functions
- `conformal_domain` : the chart on which the rescaled metric is regular

## iii. Table of contents

- A. Conformal rescaling of a coordinate metric
  - A.1. The rescaled metric
  - A.2. Component functions

## iv. References

* R. M. Wald, *General Relativity* (1984), App. D, the conformal transformation of the metric and
  of its inverse. [ref: wald_1984_general_relativity]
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

## A. Conformal rescaling of a coordinate metric

Rescaling a metric by a nowhere-vanishing scalar factor preserves symmetry and scales the inverse
metric by the reciprocal factor.

-/

/-!

### A.1. The rescaled metric

The rescaled covariant components are `φ x * g_{μν}` and the rescaled contravariant components are
`(φ x)⁻¹ * g^{μν}`, which contract to the Kronecker delta because the two factors cancel.

-/

/-- The conformal rescaling `g̃ = φ g` of a coordinate metric, with inverse `g̃⁻¹ = φ⁻¹ g⁻¹`, on the
chart where the original metric is regular and `φ` does not vanish. -/
noncomputable def conformal {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) :
    CoordinateMetric d :=
  CoordinateMetric.ofComponents (fun x μ ν => φ x * C.gComp x μ ν)
    (fun x μ ν => (φ x)⁻¹ * C.ginvComp x μ ν) {x | x ∈ C.domain ∧ φ x ≠ 0}
    (fun x μ ν => by rw [C.gComp_symm x μ ν])
    (fun x hx μ ν => by
      have hφ : φ x ≠ 0 := hx.2
      have hterm : ∀ ρ : Fin 1 ⊕ Fin d,
          (φ x * C.gComp x μ ρ) * ((φ x)⁻¹ * C.ginvComp x ρ ν) =
            C.gComp x μ ρ * C.ginvComp x ρ ν := by
        intro ρ
        calc (φ x * C.gComp x μ ρ) * ((φ x)⁻¹ * C.ginvComp x ρ ν)
            = (φ x * (φ x)⁻¹) * (C.gComp x μ ρ * C.ginvComp x ρ ν) := by ring
          _ = C.gComp x μ ρ * C.ginvComp x ρ ν := by rw [mul_inv_cancel₀ hφ, one_mul]
      rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ)]
      exact C.sum_g_mul_ginv hx.1 μ ν)

/-- The chart domain of a conformal rescaling is the chart domain of the original metric, cut down
to the points where the conformal factor does not vanish. -/
@[simp] lemma conformal_domain {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) :
    (conformal C φ).domain = {x | x ∈ C.domain ∧ φ x ≠ 0} := rfl

/-!

### A.2. Component functions

The covariant components are multiplied by `φ` and the contravariant ones by `φ⁻¹` at each point.

-/

/-- Covariant components of a conformally rescaled metric: `g̃_{μν} = φ g_{μν}`. -/
@[simp] lemma conformal_gComp {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (conformal C φ).gComp x μ ν = φ x * C.gComp x μ ν := by
  simp only [conformal, ofComponents_gComp]

/-- Contravariant components of a conformally rescaled metric: `g̃^{μν} = φ⁻¹ g^{μν}`. -/
@[simp] lemma conformal_ginvComp {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (conformal C φ).ginvComp x μ ν = (φ x)⁻¹ * C.ginvComp x μ ν := by
  simp only [conformal, ofComponents_ginvComp]

end Metrics.Conformal

end GeneralRelativity
