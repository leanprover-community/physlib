/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.CovariantRiemann
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import PhyslibAlpha.Relativity.General.CoordinateMetric.ToRiemannTensor
public import PhyslibAlpha.Relativity.General.Ricci.OfRiemann

/-!

# Ricci curvature of a coordinate metric

Components of the Ricci tensor of a spacetime coordinate metric field.

## i. Overview

Tracing the mixed-index Riemann tensor of a metric, `Ric_{σν} = R^ρ_{σρν}`, gives the Ricci tensor
of that metric. In coordinates the trace is a sum of mixed-index Riemann components over the
contracted index, so the components are expressed through the same Christoffel symbols and their
derivatives, and evaluating them never requires re-differentiating the metric. The trace form makes
the flat case immediate: a metric that is constant in a neighbourhood of a point has vanishing
Ricci components there. This file sits in the `CoordinateMetric` hierarchy, alongside
`CoordinateMetric/Riemann.lean`, and records the components as a `RicciTensor`, the symmetric
all-covariant form used across the library.

## ii. Key results

- `CoordinateMetric.ricciComp` : mixed-index Ricci components `Ric_{σν} = ∑ ρ, R^ρ_{σρν}` of a
  coordinate metric.
- `CoordinateMetric.ricciComp_formula` : the same components written out in Christoffel symbols.
- `CoordinateMetric.ricciComp_eq_sum_basis_repr` : the components as the trace of
  `CoordinateMetric.riemann`.
- `CoordinateMetric.ricciComp_eq_ricciOfRiemannComp` : the components as the contraction
  `∑ k l, g^{kl} R_{kσlν}` of the packaged `RiemannTensor`.
- `CoordinateMetric.ricciComp_symm` : symmetry `Ric_{σν} = Ric_{νσ}` of the Ricci components.
- `CoordinateMetric.ricciTensor` : the Ricci tensor packaged as a `RicciTensor`, with
  `CoordinateMetric.ricciTensor_comp` identifying its components with `ricciComp`.
- `CoordinateMetric.ricciTensor_def`, `CoordinateMetric.ricciTensor_tensor` and
  `CoordinateMetric.ricciTensor_comp_eq_ricciOfRiemannComp` : the packaged tensor read through
  `ricciTensorOfRiemann`, its underlying tensor, and its components in both directions.
- `CoordinateMetric.ricciComp_const` : vanishing Ricci components for a locally constant metric.

## iii. Table of contents

- A. Ricci curvature of a metric
  - A.1. Explicit Christoffel formula
  - A.2. Locally constant metrics

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=83). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. Ricci curvature of a metric

Every result below concerns this trace, so it needs no curvature data beyond
`CoordinateMetric.riemannComp`.

-/

/-- Mixed-index components of the Ricci curvature tensor of a metric on `SpaceTime d`:
`Ric_{σν} = ∑ ρ, R^ρ_{σρν}`. -/
noncomputable def ricciComp {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (σ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ ρ, C.riemannComp x ρ σ ρ ν

/-- The Ricci components as the trace `∑ ρ, R^ρ_{σρν}` of the mixed-index Riemann components. -/
lemma ricciComp_def {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν = ∑ ρ, C.riemannComp x ρ σ ρ ν := rfl

/-- The Ricci components are the contraction of the covariant curvature against the inverse metric:
`Ric_{σν} = ∑ k l, g^{kl} R_{kσlν}`. This is the metric-compatibility identity applied inside the
trace. -/
lemma ricciComp_eq_ricciOfRiemannComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν =
      ricciOfRiemannComp (C.ginvComp x) (C.toRiemannTensorOfC2 hdom hgC2) σ ν := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  simp only [ricciComp_def, ricciOfRiemannComp, RiemannTensor.component,
    C.toRiemannTensorOfC2_tensor, C.covariantRiemann_basis_repr_apply,
    C.riemannComp_eq_sum_ginvComp_covariantRiemannComp hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [C.ginvComp_symm hx]
  simp

/-- Symmetry of the Ricci components: `Ric_{σν} = Ric_{νσ}`. Pair symmetry of the covariant
curvature and symmetry of the inverse metric are the two inputs. -/
lemma ricciComp_symm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν = C.ricciComp x ν σ := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  rw [C.ricciComp_eq_ricciOfRiemannComp hdom hgC2,
    C.ricciComp_eq_ricciOfRiemannComp hdom hgC2]
  exact ricciOfRiemannComp_symm (C.ginvComp x) (C.ginvComp_symm hx) _ σ ν

/-- The Ricci tensor of a regular `C²` coordinate metric, packaged as a `RicciTensor` so that the
abstract Ricci API applies to it. -/
noncomputable def ricciTensor {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) : RicciTensor d :=
  ricciTensorOfRiemann (C.ginvComp x) (C.ginvComp_symm (mem_of_mem_nhds hdom))
    (C.toRiemannTensorOfC2 hdom hgC2)

/-- The packaged coordinate Ricci tensor is `ricciTensorOfRiemann` applied to the metric's inverse
and its packaged Riemann tensor. -/
lemma ricciTensor_def {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    C.ricciTensor hdom hgC2 =
      ricciTensorOfRiemann (C.ginvComp x) (C.ginvComp_symm (mem_of_mem_nhds hdom))
        (C.toRiemannTensorOfC2 hdom hgC2) := rfl

/-- The underlying tensor of the packaged coordinate Ricci tensor is the contraction of the inverse
metric with the packaged Riemann tensor. -/
lemma ricciTensor_tensor {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    (C.ricciTensor hdom hgC2).tensor =
      ricciTensorOfRiemannTensor (C.ginvComp x) (C.toRiemannTensorOfC2 hdom hgC2) := rfl

/-- The components of the packaged coordinate Ricci tensor are the contraction
`∑ k l, g^{kl} R_{kσlν}` of the inverse metric with the packaged Riemann tensor. -/
lemma ricciTensor_comp_eq_ricciOfRiemannComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (σ ν : Fin 1 ⊕ Fin d) :
    (C.ricciTensor hdom hgC2).comp σ ν =
      ricciOfRiemannComp (C.ginvComp x) (C.toRiemannTensorOfC2 hdom hgC2) σ ν :=
  ricciTensorOfRiemann_comp _ _ _ σ ν

/-- Conversely, the contraction `∑ k l, g^{kl} R_{kσlν}` of the metric data is the corresponding
component of the packaged coordinate Ricci tensor. -/
lemma ricciOfRiemannComp_eq_ricciTensor_comp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (σ ν : Fin 1 ⊕ Fin d) :
    ricciOfRiemannComp (C.ginvComp x) (C.toRiemannTensorOfC2 hdom hgC2) σ ν =
      (C.ricciTensor hdom hgC2).comp σ ν :=
  (C.ricciTensor_comp_eq_ricciOfRiemannComp hdom hgC2 σ ν).symm

/-- The components of the packaged coordinate Ricci tensor are `ricciComp`. -/
lemma ricciTensor_comp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (σ ν : Fin 1 ⊕ Fin d) :
    (C.ricciTensor hdom hgC2).comp σ ν = C.ricciComp x σ ν := by
  rw [C.ricciTensor_def, ricciTensorOfRiemann_comp,
    ← C.ricciComp_eq_ricciOfRiemannComp hdom hgC2]

/-- The Ricci components in the standard basis are the trace of the Riemann tensor over `ρ`. -/
lemma ricciComp_eq_sum_basis_repr {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν =
      ∑ ρ, (Tensor.basis _).repr (C.riemann x) ![ρ, σ, ρ, ν] := by
  simp [ricciComp_def]

/-!

### A.1. Explicit Christoffel formula

Writing out `riemannComp` in the trace turns the Ricci components into a sum of Christoffel symbols
and their coordinate derivatives.

-/

/-- Explicit Christoffel formula for the Ricci components:
`Ric_{σν} = ∑ ρ, (∂_ρ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{ρσ} + ∑ l, (Γ^ρ_{ρl} Γ^l_{νσ} - Γ^ρ_{νl} Γ^l_{ρσ}))`. -/
lemma ricciComp_formula {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν =
      ∑ ρ, (∂_ ρ (fun y => C.christoffel y ρ ν σ) x
        - ∂_ ν (fun y => C.christoffel y ρ ρ σ) x
        + ∑ l, (C.christoffel x ρ ρ l * C.christoffel x l ν σ
              - C.christoffel x ρ ν l * C.christoffel x l ρ σ)) := by
  simp [ricciComp_def, riemannComp]

/-!

### A.2. Locally constant metrics

A metric that is constant in a neighbourhood of a point has vanishing Riemann components there, so
its Ricci components vanish as well.

-/

/-- If the metric is constant in a neighborhood of a spacetime point, its Ricci components vanish
there. -/
lemma ricciComp_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν = 0 := by
  simp [ricciComp_def, C.riemannComp_const x hg]

end CoordinateMetric

end GeneralRelativity
