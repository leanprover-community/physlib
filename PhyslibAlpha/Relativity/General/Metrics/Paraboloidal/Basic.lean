/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Basic

/-!

# Static paraboloidal metrics

The static metric of a paraboloidal chart, `diag(-f(σ), f(σ)⁻¹, σ² + τ², σ²τ²)`, as a coordinate
metric.

## i. Overview

Paraboloidal coordinates `(t, σ, τ, φ)` are the rotational chart `x = στ cos φ`, `y = στ sin φ`,
`z = (σ² - τ²)/2`, in which flat space carries the line element
`(σ² + τ²)(dσ² + dτ²) + σ²τ² dφ²`. Reciprocating the time-time coefficient in the `dσ²` slot, as
for the spheroidal family, gives

`ds² = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²`.

The chart has no focal parameter: paraboloidal coordinates are the limit of spheroidal ones in which
the two foci coalesce, which is why `σ² + τ²` replaces `a²(sinh²ξ + sin²η)` and `σ²τ²` replaces
`a² sinh²ξ sin²η`. The metric is nondegenerate away from `f(σ) = 0`, from the axis `σ = 0` and
from `τ = 0`; that open chart is `S.regular`.

## ii. Key results

- `ParaboloidalMetric` : the static paraboloidal metric, parameterised by the profile.
- `ParaboloidalMetric.gComp`, `ParaboloidalMetric.ginvComp` : the covariant and contravariant
  components.
- `ParaboloidalMetric.regular` : the chart on which the metric is nondegenerate.
- `ParaboloidalMetric.gComp_symm`, `ParaboloidalMetric.sum_gComp_mul_ginvComp` : component symmetry
  and the Kronecker-delta contraction on the regular chart.
- `ParaboloidalMetric.toCoordinateMetric` : the family as a `CoordinateMetric 3` on `regular`.

## iii. Table of contents

- A. The metric and its inverse components
- B. The coordinate metric on the regular chart

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace Metrics.Paraboloidal

/-!

## A. The metric and its inverse components

The radial paraboloidal coordinate sits in slot `1` of `SpaceTime 3 = Fin 1 ⊕ Fin 3` and the second
paraboloidal coordinate in slot `2`, through `Sum.inr 0` and `Sum.inr 1`; time is `Sum.inl 0`.

-/

/-- A static metric on a paraboloidal chart, determined by a single metric function `f(σ)`: the
ansatz `g_tt = -f(σ)`, `g_σσ = f(σ)⁻¹`, `g_ττ = σ² + τ²`, `g_φφ = σ²τ²`. -/
structure ParaboloidalMetric where
  /-- The metric function `f(σ)` entering `g_tt = -f(σ)` and `g_σσ = f(σ)⁻¹`. -/
  metricFn : ℝ → ℝ

namespace ParaboloidalMetric

/-- The radial paraboloidal coordinate `σ` of a chart point. -/
noncomputable def radialCoord (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The second paraboloidal coordinate `τ` of a chart point. -/
noncomputable def polarAngle (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- The common scale `σ² + τ²` of the paraboloidal chart. -/
noncomputable def scale (_S : ParaboloidalMetric) (x : SpaceTime 3) : ℝ :=
  radialCoord x ^ 2 + polarAngle x ^ 2

/-- The axial scale `σ²τ²` of the paraboloidal chart. -/
noncomputable def axialScale (_S : ParaboloidalMetric) (x : SpaceTime 3) : ℝ :=
  radialCoord x ^ 2 * polarAngle x ^ 2

/-- The common scale written out in the chart coordinates. -/
lemma scale_eq (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.scale x = radialCoord x ^ 2 + polarAngle x ^ 2 :=
  rfl

/-- The axial scale written out in the chart coordinates. -/
lemma axialScale_eq (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.axialScale x = radialCoord x ^ 2 * polarAngle x ^ 2 :=
  rfl

/-- Spatial diagonal entries `(f(σ)⁻¹, σ² + τ², σ²τ²)` of the covariant metric. -/
noncomputable def spatialDiag (S : ParaboloidalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(S.metricFn (radialCoord x))⁻¹, S.scale x, S.axialScale x]

/-- Spatial diagonal entries `(f(σ), (σ² + τ²)⁻¹, (σ²τ²)⁻¹)` of the inverse metric. -/
noncomputable def spatialDiagInv (S : ParaboloidalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![S.metricFn (radialCoord x), (S.scale x)⁻¹, (S.axialScale x)⁻¹]

/-- The regular chart of a static paraboloidal metric: `f(σ) ≠ 0` and both paraboloidal scales
nonzero, where the metric and its inverse are defined and nondegenerate. -/
def regular (S : ParaboloidalMetric) : Set (SpaceTime 3) :=
  {x | S.metricFn (radialCoord x) ≠ 0 ∧ S.scale x ≠ 0 ∧ S.axialScale x ≠ 0}

/-- The components of the static paraboloidal metric as a static diagonal chart: the diagonal
entries `-f(σ)`, `f(σ)⁻¹`, `σ² + τ²` and `σ²τ²`, with their reciprocals on `regular S`. -/
noncomputable def components (S : ParaboloidalMetric) : Metrics.StaticDiagonal where
  diag x μ := Sum.elim (fun _ => -(S.metricFn (radialCoord x))) (fun i => spatialDiag S x i) μ
  diagInv x μ :=
    Sum.elim (fun _ => -(S.metricFn (radialCoord x))⁻¹) (fun i => spatialDiagInv S x i) μ
  regular := regular S
  mem_regular x := by
    constructor
    · rintro ⟨hf, hs, ha⟩ i
      rcases i with _ | i
      · simpa [spatialDiag] using neg_ne_zero.mpr hf
      · fin_cases i
        · simpa [spatialDiag, spatialDiagInv] using inv_ne_zero hf
        · simpa [spatialDiag, spatialDiagInv] using hs
        · simpa [spatialDiag, spatialDiagInv] using ha
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [spatialDiag] using neg_ne_zero.mp (h (Sum.inl 0))
      · simpa [spatialDiag] using h (Sum.inr 1)
      · simpa [spatialDiag] using h (Sum.inr 2)
  inv x hx i := by
    rcases i with j | i
    · fin_cases j
      simp [spatialDiag]
      field_simp [hx.1]
    · fin_cases i
      · simp [spatialDiag, spatialDiagInv]
        field_simp [hx.1]
      · simp [spatialDiag, spatialDiagInv]
        field_simp [hx.2.1]
      · simp [spatialDiag, spatialDiagInv]
        field_simp [hx.2.2]

/-- Covariant metric component `g_{μν}` of the static paraboloidal ansatz. -/
noncomputable def gComp (S : ParaboloidalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (components S).gComp x μ ν

/-- Contravariant metric component `g^{μν}` of the inverse static paraboloidal ansatz. -/
noncomputable def ginvComp (S : ParaboloidalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (components S).ginvComp x μ ν

@[simp]
lemma gComp_tt (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.gComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radialCoord x)) := by
  simp [gComp, StaticDiagonal.gComp, components]

@[simp]
lemma gComp_sigmasigma (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 0) (Sum.inr 0) = (S.metricFn (radialCoord x))⁻¹ := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma gComp_tautau (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 1) (Sum.inr 1) = S.scale x := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma gComp_phiphi (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 2) (Sum.inr 2) = S.axialScale x := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma ginvComp_tt (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.ginvComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radialCoord x))⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components]

@[simp]
lemma ginvComp_sigmasigma (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 0) (Sum.inr 0) = S.metricFn (radialCoord x) := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

@[simp]
lemma ginvComp_tautau (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 1) (Sum.inr 1) = (S.scale x)⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 2) (Sum.inr 2) = (S.axialScale x)⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

/-- Off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (S : ParaboloidalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : S.gComp x μ ν = 0 :=
  (components S).gComp_off x h

/-- Off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (S : ParaboloidalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : S.ginvComp x μ ν = 0 :=
  (components S).ginvComp_off x h

/-- The static paraboloidal components are symmetric, `g_{μν} = g_{νμ}`. -/
lemma gComp_symm (S : ParaboloidalMetric) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    S.gComp x μ ν = S.gComp x ν μ :=
  (components S).gComp_symm x μ ν

/-- On the regular chart the metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_gComp_mul_ginvComp (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, S.gComp x μ ρ * S.ginvComp x ρ ν) =
      if μ = ν then 1 else 0 :=
  (components S).sum_gComp_mul_ginvComp x hx μ ν

/-!

## B. The coordinate metric on the regular chart

Both component functions are fed to `CoordinateMetric.ofComponents`, which returns the metric
together with the certified chart and inverse on it.

-/

/-- The static paraboloidal metric as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric (S : ParaboloidalMetric) : CoordinateMetric 3 :=
  (components S).toCoordinateMetric

/-- The regular chart of the packaged coordinate metric is `S.regular`. -/
@[simp]
lemma toCoordinateMetric_domain (S : ParaboloidalMetric) :
    S.toCoordinateMetric.domain = S.regular := rfl

/-- The covariant components of the packaged coordinate metric are `S.gComp`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : ParaboloidalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.gComp x μ ν = S.gComp x μ ν :=
  (components S).toCoordinateMetric_gComp x μ ν

/-- The contravariant components of the packaged coordinate metric are `S.ginvComp`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : ParaboloidalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.ginvComp x μ ν = S.ginvComp x μ ν :=
  (components S).toCoordinateMetric_ginvComp x μ ν

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
