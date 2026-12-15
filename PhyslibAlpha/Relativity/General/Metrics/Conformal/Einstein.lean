/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Conformal.RicciScalar
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein

/-!
# The Einstein tensor of a conformal rescaling

The Einstein tensor of `φ² g` for an arbitrary base metric `g`.

## i. Overview

The Einstein tensor is the trace reversal `G_{σν} = Ric_{σν} - (1/2) R g_{σν}` of the Ricci tensor,
so once the Ricci tensor and the scalar curvature of `φ² g` are known, its first term is the closed
form already computed and the second is the closed scalar times the rescaled metric. Written in
terms of the base metric, the rescaled metric contributes its factor `φ²` and cancels the `φ⁻²` of
the scalar curvature, which leaves

`G_{σν}(φ² g) = Ric_{σν}(φ² g) - (1/2) (R - 2 d □φ / φ + d (3 - d) |∂φ|² / φ²) g_{σν}`

for `n = d + 1` spacetime dimensions, where `R`, `□φ` and `|∂φ|²` are taken with respect to `g`. In
four dimensions the gradient term drops out of the scalar, so the Einstein tensor of `φ² g` needs
only the d'Alembertian of the conformal factor beyond its Ricci tensor.

This module is the Einstein counterpart of `Metrics/Conformal/RicciScalar.lean`, and complements
`einsteinComp_conformal_sq_of_const`, which states the Hessian form of the same tensor for a base
metric that is constant near the point.

## ii. Key results

- `einsteinComp_conformal_sq` : the Einstein tensor of `φ² g` for an arbitrary base metric, as its
  Ricci tensor minus half the closed scalar curvature times `g_{σν}`.
- `einsteinComp_conformal_sq_closed` : the same with the closed form of the conformal Ricci tensor
  substituted, so that only the conformal factor, the metric and their derivatives appear.
- `einsteinComp_conformal_sq_three` : the four-dimensional case, in which the scalar curvature
  `R - 6 □φ / φ` carries no gradient term.

## iii. Table of contents

- A. The conformal Einstein tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), App. D, the conformal transformation of the Einstein
  tensor as half the trace reversal of the Ricci tensor. [ref: wald_1984_general_relativity]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.Conformal

open CoordinateMetric SpaceTime Filter

/-!

## A. The conformal Einstein tensor

The trace reversal of the conformal Ricci tensor, with the scalar curvature of `φ² g` replaced by
its closed form and the rescaled metric written as `φ² g_{σν}`.

-/

/-- The Einstein tensor of `φ² g` in `d + 1` dimensions for an arbitrary base metric: its Ricci
tensor minus half the closed scalar curvature `R - 2 d □φ / φ + d (3 - d) |∂φ|² / φ²` times the
base metric. The `φ⁻²` of the scalar curvature and the `φ²` of the rescaled metric cancel. -/
lemma einsteinComp_conformal_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).einsteinComp x σ ν =
      (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν
        - (1 / 2) * (C.ricciScalar x - 2 * (d : ℝ) * C.covariantDalembertian φ x / φ x
            + ((d : ℝ) * (3 - (d : ℝ))) *
                ((∑ μ, ∑ τ, C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2)) *
          C.gComp x σ ν := by
  rw [CoordinateMetric.einsteinComp_def,
    ricciScalar_conformal_sq C φ x hdom hgC2 hφ hc2, conformal_gComp]
  field_simp

/-- The Einstein tensor of `φ² g` in `d + 1` dimensions in closed form: the closed conformal Ricci
tensor minus half the closed scalar curvature times the base metric, so that only the conformal
factor, the metric, the connection and their derivatives appear. -/
lemma einsteinComp_conformal_sq_closed {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin d) :
    (conformal C (fun y => φ y ^ 2)).einsteinComp x σ ν =
      C.ricciComp x σ ν
        + (((∂_ σ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ σ φ x) / φ x ^ 2
              - (d : ℝ) * ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2))
            - (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.gComp y σ ν) x *
                (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.gComp y ρ σ) x *
                (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
            - C.gComp x σ ν *
                ((∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
                    ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))
                  + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.ginvComp x ρ l *
                      ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2)))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
                C.gComp x ρ σ * (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))))
        + (((d : ℝ) - 1) * (∑ l : Fin 1 ⊕ Fin d, (∂_ l φ x / φ x) * C.christoffel x l ν σ)
            - C.gComp x ν σ * (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d,
                C.christoffel x ρ ρ l * (∑ m : Fin 1 ⊕ Fin d,
                  C.ginvComp x l m * (∂_ m φ x / φ x)))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.christoffel x ρ ν l *
                C.gComp x ρ σ * (∑ m : Fin 1 ⊕ Fin d,
                  C.ginvComp x l m * (∂_ m φ x / φ x)))
            + (∑ ρ : Fin 1 ⊕ Fin d, ∑ l : Fin 1 ⊕ Fin d, C.gComp x ν l *
                (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
                C.christoffel x l ρ σ))
        + (((d : ℝ) - 1) * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)
            - ((d : ℝ) - 1) * C.gComp x σ ν * (∑ ρ : Fin 1 ⊕ Fin d, (∂_ ρ φ x / φ x) *
                (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))))
        - (1 / 2) * (C.ricciScalar x - 2 * (d : ℝ) * C.covariantDalembertian φ x / φ x
            + ((d : ℝ) * (3 - (d : ℝ))) *
                ((∑ μ, ∑ τ, C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2)) *
          C.gComp x σ ν := by
  rw [einsteinComp_conformal_sq C φ x hdom hgC2 hφ hc2,
    ricciComp_conformal_sq_closed C φ x hdom hgC2 hφ hc2]

/-- The Einstein tensor of `φ² g` in four dimensions: in the scalar curvature of a four-dimensional
conformal metric the gradient term `d (3 - d) |∂φ|² / φ²` vanishes, so the tensor is the Ricci
tensor minus half `R - 6 □φ / φ` times the base metric. -/
lemma einsteinComp_conformal_sq_three (C : CoordinateMetric 3) (φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin 3) :
    (conformal C (fun y => φ y ^ 2)).einsteinComp x σ ν =
      (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν
        - (1 / 2) * (C.ricciScalar x - 6 * C.covariantDalembertian φ x / φ x) *
          C.gComp x σ ν := by
  rw [einsteinComp_conformal_sq C φ x hdom hgC2 hφ hc2]
  field_simp
  ring

end Metrics.Conformal

end GeneralRelativity
