/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RicciCurv
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RiemannCurv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Kretschmann scalar of the static spherical chart

The fully contracted square of the Riemann tensor of a static spherical metric, prepared for
evaluation.

## i. Overview

Contracting the covariant Riemann components against their raised copy gives the Kretschmann scalar
`K = R_{ρσμν} R^{ρσμν}`, the curvature invariant used to tell genuine curvature from a coordinate
effect. `CoordinateMetric.kretschmann` writes it as an outer sum over the four covariant indices
and an inner sum over the four inverse-metric slots.

For a static spherical metric both divergences collapse. Section A lowers the mixed Riemann
components once, using that the metric is diagonal, so that the covariant component is
`g_{ρρ} R^ρ_{σμν}`. Section B collapses the inner sum: the inverse metric is diagonal, so it keeps
exactly one term and the scalar becomes a single sum over the four covariant indices whose summand
is a diagonal weight times the square of a component.

The value of the resulting sum for an arbitrary profile, `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`, is
in `Metrics.Spherical.KretschmannValue`.

## ii. Key results

- `Metrics.Spherical.kretschmann` : the Kretschmann scalar `K = R_{ρσμν} R^{ρσμν}` of the chart.
- `Metrics.Spherical.covariantRiemann_apply` : `R_{ρσμν} = g_{ρρ} R^ρ_{σμν}`, the lowering of the
  first index for a diagonal metric.
- `Metrics.Spherical.sum_ginvComp_mul_covariantRiemann` : the contraction against four
  inverse-metric slots keeps only the diagonal term.
- `Metrics.Spherical.kretschmann_eq` : the scalar as
  `∑ ρ σ μ ν, g^{ρρ} g^{σσ} g^{μμ} g^{νν} R_{ρσμν}²`.

## iii. Table of contents

- A. Lowering the first index
- B. The Kretschmann scalar in terms of the covariant components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13 (Sec. 13.5).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spherical

/-!

## A. Lowering the first index

The covariant component is a sum over the metric against the mixed components, and a diagonal
metric keeps the single slot whose index matches.

-/

/-- For a diagonal metric the covariant Riemann component is `g_{ρρ} R^ρ_{σμν}`: the lowering sum
keeps only the slot whose index matches the first index. -/
lemma covariantRiemann_apply (S : StaticSphericalMetric) (x : SpaceTime 3)
    (ρ σ μ ν : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).covariantRiemannComp x ρ σ μ ν =
      gComp S x ρ ρ * (toCoordinateMetric S).riemannComp x ρ σ μ ν := by
  rw [CoordinateMetric.covariantRiemannComp_formula]
  simp only [toCoordinateMetric_gComp]
  rw [Finset.sum_eq_single ρ]
  · intro b _ hb
    rw [gComp_off S x (Ne.symm hb)]
    simp
  · intro h
    exact absurd (Finset.mem_univ ρ) h

/-!

## B. The Kretschmann scalar in terms of the covariant components

Each of the four inverse-metric slots selects the index it is contracted with, one slot at a time,
so the raised copy collapses to the diagonal weight times the covariant component.

-/

/-- The Kretschmann scalar of the chart: the fully contracted square of the covariant Riemann
tensor, `K = R_{ρσμν} R^{ρσμν}`, where the raised copy is taken with the inverse metric. -/
noncomputable def kretschmann (S : StaticSphericalMetric) (x : SpaceTime 3) : ℝ :=
  CoordinateMetric.kretschmann (toCoordinateMetric S) x

/-- Contracting the covariant Riemann components against four inverse-metric slots keeps only the
diagonal: every slot is evaluated at its own index. -/
lemma sum_ginvComp_mul_covariantRiemann (S : StaticSphericalMetric) (x : SpaceTime 3)
    (a b c d : Fin 1 ⊕ Fin 3) :
    (∑ α : Fin 1 ⊕ Fin 3, ∑ β : Fin 1 ⊕ Fin 3, ∑ γ : Fin 1 ⊕ Fin 3,
        ∑ δ : Fin 1 ⊕ Fin 3,
          ginvComp S x a α * ginvComp S x b β * ginvComp S x c γ * ginvComp S x d δ *
            (toCoordinateMetric S).covariantRiemannComp x α β γ δ) =
      ginvComp S x a a * ginvComp S x b b * ginvComp S x c c * ginvComp S x d d *
        (toCoordinateMetric S).covariantRiemannComp x a b c d := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single d]
        · intro e _ he
          rw [ginvComp_off S x he.symm]
          simp
        · intro h
          exact absurd (Finset.mem_univ d) h
      · intro e _ he
        rw [ginvComp_off S x he.symm]
        simp
      · intro h
        exact absurd (Finset.mem_univ c) h
    · intro e _ he
      rw [ginvComp_off S x he.symm]
      simp
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro e _ he
    rw [ginvComp_off S x he.symm]
    simp
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The Kretschmann scalar of the chart as a single sum over the four covariant indices: the
diagonal inverse metric collapses the raised copy, so each covariant component appears squared and
weighted by the four diagonal entries of the inverse metric at its indices. -/
lemma kretschmann_eq (S : StaticSphericalMetric) (x : SpaceTime 3) :
    kretschmann S x =
      ∑ ρ : Fin 1 ⊕ Fin 3, ∑ σ : Fin 1 ⊕ Fin 3, ∑ μ : Fin 1 ⊕ Fin 3,
        ∑ ν : Fin 1 ⊕ Fin 3,
          ginvComp S x ρ ρ * ginvComp S x σ σ * ginvComp S x μ μ * ginvComp S x ν ν *
            (toCoordinateMetric S).covariantRiemannComp x ρ σ μ ν ^ 2 := by
  rw [kretschmann, CoordinateMetric.kretschmann_def]
  simp only [toCoordinateMetric_ginvComp]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [sum_ginvComp_mul_covariantRiemann]
  ring

end Metrics.Spherical

end GeneralRelativity
