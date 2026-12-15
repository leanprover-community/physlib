/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Basic
import Mathlib.Tactic.FieldSimp

/-!

# Static hyperboloidal metrics

The static metric of an oblate spheroidal chart, whose coordinate surfaces include one-sheeted
hyperboloids, `diag(-f(μ), f(μ)⁻¹, a²(cosh²μ - sin²ν), a² cosh²μ sin²ν)`, as a coordinate metric.

## i. Overview

Oblate spheroidal coordinates `(t, μ, ν, φ)` are the rotational chart
`x = a cosh μ sin ν cos φ`, `y = a cosh μ sin ν sin φ`, `z = a sinh μ cos ν`, in which flat space
carries the line element `a²(cosh²μ - sin²ν)(dμ² + dν²) + a² cosh²μ sin²ν dφ²`. Its coordinate
surfaces are oblate spheroids and one-sheeted hyperboloids, which is what makes it the hyperboloidal
member of the confocal-quadric triple, the companion of `Spheroidal` (two-sheeted, cosh in the axial
slot) and `Parabolic`. Reciprocating the time-time coefficient in the `dμ²` slot gives

`ds² = -f(μ) dt² + f(μ)⁻¹ dμ² + a²(cosh²μ - sin²ν) dν² + a² cosh²μ sin²ν dφ²`.

The distinguishing feature against the spheroidal family is the sign: `cosh²μ - sin²ν` replaces
`sinh²μ + sin²ν`. The metric is nondegenerate away from `f(μ) = 0`, and from the polar axis
`sin ν = 0` and the throat `cosh μ = sin ν` where a scale vanishes; that open chart is `S.regular`.

## ii. Key results

- `HyperboloidalMetric` : the static hyperboloidal metric, parameterised by the focal parameter
  and the profile.
- `HyperboloidalMetric.gComp`, `HyperboloidalMetric.ginvComp` : the covariant and contravariant
  components.
- `HyperboloidalMetric.regular` : the chart on which the metric is nondegenerate.
- `HyperboloidalMetric.gComp_symm`, `HyperboloidalMetric.sum_gComp_mul_ginvComp` :
  component symmetry and the Kronecker-delta contraction on the regular chart.
- `HyperboloidalMetric.toCoordinateMetric` : the family as a `CoordinateMetric 3` on `regular`.

## iii. Table of contents

- A. The metric and its inverse components
- B. The coordinate metric on the regular chart

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace Metrics.Hyperboloidal

/-!

## A. The metric and its inverse components

The radial coordinate `μ` sits in slot `1` of `SpaceTime 3 = Fin 1 ⊕ Fin 3` and the angular
coordinate `ν` in slot `2`, through `Sum.inr 0` and `Sum.inr 1`; time is `Sum.inl 0`.

-/

/-- A static metric on an oblate spheroidal (one-sheeted hyperboloidal) chart, determined by the
focal parameter `a` and a single metric function `f(μ)`: the ansatz `g_tt = -f(μ)`,
`g_μμ = f(μ)⁻¹`, `g_νν = a²(cosh²μ - sin²ν)`, `g_φφ = a² cosh²μ sin²ν`. -/
structure HyperboloidalMetric where
  /-- The focal parameter `a` of the hyperboloidal chart. -/
  a : ℝ
  /-- The metric function `f(μ)` entering `g_tt = -f(μ)` and `g_μμ = f(μ)⁻¹`. -/
  metricFn : ℝ → ℝ

namespace HyperboloidalMetric

/-- The radial coordinate `μ` of a chart point. -/
noncomputable def radialCoord (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The angular coordinate `ν` of a chart point. -/
noncomputable def polarAngle (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- The common scale `a²(cosh²μ - sin²ν)` of the hyperboloidal chart. -/
noncomputable def scale (S : HyperboloidalMetric) (x : SpaceTime 3) : ℝ :=
  S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 - Real.sin (polarAngle x) ^ 2)

/-- The axial scale `a² cosh²μ sin²ν` of the hyperboloidal chart. -/
noncomputable def axialScale (S : HyperboloidalMetric) (x : SpaceTime 3) : ℝ :=
  S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2)

/-- The common scale written out in the chart coordinates. -/
lemma scale_eq (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.scale x = S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 - Real.sin (polarAngle x) ^ 2) :=
  rfl

/-- The axial scale written out in the chart coordinates. -/
lemma axialScale_eq (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.axialScale x = S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2) :=
  rfl

/-- Spatial diagonal entries `(f(μ)⁻¹, a²(cosh²μ - sin²ν), a² cosh²μ sin²ν)` of the covariant
metric. -/
noncomputable def spatialDiag (S : HyperboloidalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(S.metricFn (radialCoord x))⁻¹, S.scale x, S.axialScale x]

/-- Spatial diagonal entries `(f(μ), a⁻²(cosh²μ - sin²ν)⁻¹, a⁻² cosh⁻²μ sin⁻²ν)` of the inverse
metric. -/
noncomputable def spatialDiagInv (S : HyperboloidalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![S.metricFn (radialCoord x), (S.scale x)⁻¹, (S.axialScale x)⁻¹]

/-- The regular chart of a static hyperboloidal metric: `f(μ) ≠ 0` and both chart scales nonzero,
where the metric and its inverse are defined and nondegenerate. -/
def regular (S : HyperboloidalMetric) : Set (SpaceTime 3) :=
  {x | S.metricFn (radialCoord x) ≠ 0 ∧ S.scale x ≠ 0 ∧ S.axialScale x ≠ 0}

/-- The components of the static hyperboloidal metric as a static diagonal chart: the diagonal
entries `-f(μ)`, `f(μ)⁻¹`, `a²(cosh²μ - sin²ν)` and `a² cosh²μ sin²ν`, with their reciprocals on
`regular S`. -/
noncomputable def components (S : HyperboloidalMetric) : Metrics.StaticDiagonal where
  diag x μ := Sum.elim (fun _ => -(S.metricFn (radialCoord x))) (fun i => spatialDiag S x i) μ
  diagInv x μ :=
    Sum.elim (fun _ => -(S.metricFn (radialCoord x))⁻¹)
      (fun i => spatialDiagInv S x i) μ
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

/-- Covariant metric component `g_{μν}` of the static hyperboloidal ansatz. -/
noncomputable def gComp (S : HyperboloidalMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : ℝ :=
  (components S).gComp x α β

/-- Contravariant metric component `g^{αβ}` of the inverse static hyperboloidal ansatz. -/
noncomputable def ginvComp (S : HyperboloidalMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : ℝ :=
  (components S).ginvComp x α β

@[simp]
lemma gComp_tt (S : HyperboloidalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.gComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radialCoord x)) := by
  simp [gComp, StaticDiagonal.gComp, components]

@[simp]
lemma gComp_rr (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 0) (Sum.inr 0) = (S.metricFn (radialCoord x))⁻¹ := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma gComp_thetatheta (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 1) (Sum.inr 1) = S.scale x := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma gComp_phiphi (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 2) (Sum.inr 2) = S.axialScale x := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma ginvComp_tt (S : HyperboloidalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.ginvComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radialCoord x))⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components]

@[simp]
lemma ginvComp_rr (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 0) (Sum.inr 0) = S.metricFn (radialCoord x) := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

@[simp]
lemma ginvComp_thetatheta (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 1) (Sum.inr 1) = (S.scale x)⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 2) (Sum.inr 2) = (S.axialScale x)⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

/-- Off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (S : HyperboloidalMetric) (x : SpaceTime 3) {α β : Fin 1 ⊕ Fin 3}
    (h : α ≠ β) : S.gComp x α β = 0 :=
  (components S).gComp_off x h

/-- Off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (S : HyperboloidalMetric) (x : SpaceTime 3) {α β : Fin 1 ⊕ Fin 3}
    (h : α ≠ β) : S.ginvComp x α β = 0 :=
  (components S).ginvComp_off x h

/-- The static hyperboloidal components are symmetric, `g_{αβ} = g_{βα}`. -/
lemma gComp_symm (S : HyperboloidalMetric) (x : SpaceTime 3) (α β : Fin 1 ⊕ Fin 3) :
    S.gComp x α β = S.gComp x β α :=
  (components S).gComp_symm x α β

/-- On the regular chart the metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{αρ} g^{ρβ} = δ_α^β`. -/
lemma sum_gComp_mul_ginvComp (S : HyperboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (α β : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, S.gComp x α ρ * S.ginvComp x ρ β) =
      if α = β then 1 else 0 :=
  (components S).sum_gComp_mul_ginvComp x hx α β

/-!

## B. The coordinate metric on the regular chart

Both component functions are fed to `CoordinateMetric.ofComponents`, which returns the metric
together with the certified chart and inverse on it.

-/

/-- The static hyperboloidal metric as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric (S : HyperboloidalMetric) : CoordinateMetric 3 :=
  (components S).toCoordinateMetric

/-- The regular chart of the packaged coordinate metric is `S.regular`. -/
@[simp]
lemma toCoordinateMetric_domain (S : HyperboloidalMetric) :
    S.toCoordinateMetric.domain = S.regular := rfl

/-- The covariant components of the packaged coordinate metric are `S.gComp`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : HyperboloidalMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.gComp x α β = S.gComp x α β :=
  (components S).toCoordinateMetric_gComp x α β

/-- The contravariant components of the packaged coordinate metric are `S.ginvComp`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : HyperboloidalMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.ginvComp x α β = S.ginvComp x α β :=
  (components S).toCoordinateMetric_ginvComp x α β

end HyperboloidalMetric

end Metrics.Hyperboloidal

end GeneralRelativity
