/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.CovariantRiemann
public import PhyslibAlpha.Relativity.General.CoordinateMetric.ToRiemannTensor
public import PhyslibAlpha.Relativity.General.Riemann.Kretschmann

/-!

# Kretschmann scalar of a coordinate metric

The fully contracted square of the Riemann tensor of a spacetime coordinate metric field.

## i. Overview

Contracting the covariant Riemann components of a metric with their fully raised copy gives the
Kretschmann scalar `K = R_{ρσμν} R^{ρσμν}`, the curvature invariant that cannot be removed by a
change of coordinates and that is used to detect curvature singularities. In coordinates the
contraction is a sum over the inverse-metric components and the covariant curvature components, so
it needs no derivatives beyond those already used for the Christoffel symbols. A metric that is
constant in a neighbourhood of a point has vanishing Kretschmann scalar there. This file sits in
the `CoordinateMetric` hierarchy, alongside `CoordinateMetric/RicciScalar.lean`, and states the
invariant both through `covariantRiemannComp` and as the contraction of the packaged
`RiemannTensor`.

## ii. Key results

- `CoordinateMetric.kretschmann` : the Kretschmann scalar `K = ∑ ρ σ μ ν, R_{ρσμν} R^{ρσμν}` of a
  coordinate metric.
- `CoordinateMetric.kretschmann_def` : the scalar as the explicit contraction of
  `covariantRiemannComp` with the inverse metric.
- `CoordinateMetric.kretschmann_eq_kretschmannOfRiemann` : the scalar of the packaged
  `RiemannTensor`, `kretschmannOfRiemann g^{·} R`.
- `CoordinateMetric.kretschmann_const` : vanishing Kretschmann scalar for a locally constant metric.

## iii. Table of contents

- A. The Kretschmann scalar of a metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. The Kretschmann scalar of a metric

The contraction uses both `ginvComp` and `covariantRiemannComp` of the same coordinate metric.

-/

/-- The Kretschmann scalar of a metric on `SpaceTime d`:
`K = ∑ ρ σ μ ν, R_{ρσμν} R^{ρσμν}`, the fully contracted square of the covariant Riemann tensor
against the inverse metric. -/
noncomputable def kretschmann {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) : ℝ :=
  ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d, ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
    C.covariantRiemannComp x ρ σ μ ν *
      ∑ α : Fin 1 ⊕ Fin d, ∑ β : Fin 1 ⊕ Fin d, ∑ γ : Fin 1 ⊕ Fin d, ∑ δ : Fin 1 ⊕ Fin d,
        C.ginvComp x ρ α * C.ginvComp x σ β * C.ginvComp x μ γ * C.ginvComp x ν δ *
          C.covariantRiemannComp x α β γ δ

/-- The Kretschmann scalar as the explicit contraction of `covariantRiemannComp` with the inverse
metric. -/
lemma kretschmann_def {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    C.kretschmann x =
      ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d, ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.covariantRiemannComp x ρ σ μ ν *
          ∑ α : Fin 1 ⊕ Fin d, ∑ β : Fin 1 ⊕ Fin d, ∑ γ : Fin 1 ⊕ Fin d, ∑ δ : Fin 1 ⊕ Fin d,
            C.ginvComp x ρ α * C.ginvComp x σ β * C.ginvComp x μ γ * C.ginvComp x ν δ *
              C.covariantRiemannComp x α β γ δ := rfl

/-- The Kretschmann scalar of a coordinate metric is the Kretschmann scalar of its curvature read as
a `RiemannTensor`, with the same inverse metric:
`K = kretschmannOfRiemann g^{·} R`. -/
lemma kretschmann_eq_kretschmannOfRiemann {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.kretschmann x =
      kretschmannOfRiemann (C.ginvComp x) (C.toRiemannTensorOfC2 hdom hgC2) := by
  have hcomp : ∀ (ρ σ μ ν : Fin 1 ⊕ Fin d),
      C.covariantRiemannComp x ρ σ μ ν =
        (C.toRiemannTensorOfC2 hdom hgC2).component ρ σ μ ν := by
    intro ρ σ μ ν
    simp [RiemannTensor.component, C.covariantRiemann_basis_repr_apply]
  simp only [kretschmann_def, kretschmannOfRiemann_def, hcomp]

/-- If the metric is constant in a neighbourhood of a spacetime point, its Kretschmann scalar
vanishes there. -/
lemma kretschmann_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) : C.kretschmann x = 0 := by
  simp [kretschmann_def, C.covariantRiemannComp_const x hg]

end CoordinateMetric

end GeneralRelativity
