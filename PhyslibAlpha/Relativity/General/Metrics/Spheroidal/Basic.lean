/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
import Mathlib.Tactic.FieldSimp

/-!

# Static spheroidal metrics

The static metric of a prolate spheroidal chart, `diag(-f(ξ), f(ξ)⁻¹, a²(sinh²ξ + sin²η),
a² sinh²ξ sin²η)`, as a coordinate metric.

## i. Overview

Prolate spheroidal coordinates `(t, ξ, η, φ)` are the rotational chart
`x = a sinh ξ sin η cos φ`, `y = a sinh ξ sin η sin φ`, `z = a cosh ξ cos η`, in which flat space
carries the line element `a²(sinh²ξ + sin²η)(dξ² + dη²) + a² sinh²ξ sin²η dφ²`. Replacing the
`dξ²` coefficient by the reciprocal `f(ξ)⁻¹` of the time-time coefficient, exactly as the
Schwarzschild metric reciprocates `g_tt` in its radial slot, gives the family

`ds² = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(sinh²ξ + sin²η) dη² + a² sinh²ξ sin²η dφ²`

of this module. It is the spheroidal analogue of `StaticSphericalMetric`: one profile `f` and a
geometry fixed by the chart, reducing to flat space on the spheroidal chart at `f = 1`.

The metric is nondegenerate away from `f(ξ) = 0`, from the polar axis `sin η = 0`, and from the
focus `sinh ξ = 0` where the axial scale vanishes; the focal parameter `a` must be nonzero for the
chart to be nondegenerate. That open chart is `S.regular`.

## ii. Key results

- `SpheroidalMetric` : the static spheroidal metric, parameterised by the focal parameter and the
  profile.
- `SpheroidalMetric.gComp`, `SpheroidalMetric.ginvComp` : the covariant and contravariant
  components of the family.
- `SpheroidalMetric.regular` : the chart on which the metric is nondegenerate.
- `SpheroidalMetric.gComp_symm`, `SpheroidalMetric.sum_gComp_mul_ginvComp` : component symmetry and
  the Kronecker-delta contraction on the regular chart.
- `SpheroidalMetric.toCoordinateMetric` : the family as a `CoordinateMetric 3` on `regular`.

## iii. Table of contents

- A. The metric and its inverse components
- B. The coordinate metric on the regular chart

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace Metrics.Spheroidal

/-!

## A. The metric and its inverse components

The chart carries the spheroidal radial coordinate in slot `1` and the angular coordinate in slot
`2` of `SpaceTime 3 = Fin 1 ⊕ Fin 3`, through `Sum.inr 0` and `Sum.inr 1`, and time is the single
slot `Sum.inl 0`.

-/

/-- A static metric on a prolate spheroidal chart, determined by the focal parameter `a` and a
single radial metric function `f(ξ)`: the ansatz `g_tt = -f(ξ)`, `g_ξξ = f(ξ)⁻¹`,
`g_ηη = a²(sinh²ξ + sin²η)`, `g_φφ = a² sinh²ξ sin²η`. -/
structure SpheroidalMetric where
  /-- The focal parameter `a` of the spheroidal chart. -/
  a : ℝ
  /-- The radial metric function `f(ξ)` entering `g_tt = -f(ξ)` and `g_ξξ = f(ξ)⁻¹`. -/
  metricFn : ℝ → ℝ

namespace SpheroidalMetric

/-- The spheroidal radial coordinate `ξ` of a chart point. -/
noncomputable def radialCoord (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The spheroidal angular coordinate `η` of a chart point. -/
noncomputable def polarAngle (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- The common scale `a²(sinh²ξ + sin²η)` of the spheroidal chart. -/
noncomputable def scale (S : SpheroidalMetric) (x : SpaceTime 3) : ℝ :=
  S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 + Real.sin (polarAngle x) ^ 2)

/-- The axial scale `a² sinh²ξ sin²η` of the spheroidal chart. -/
noncomputable def axialScale (S : SpheroidalMetric) (x : SpaceTime 3) : ℝ :=
  S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2)

/-- The common scale written out in the chart coordinates. -/
lemma scale_eq (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.scale x = S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 + Real.sin (polarAngle x) ^ 2) :=
  rfl

/-- The axial scale written out in the chart coordinates. -/
lemma axialScale_eq (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.axialScale x = S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2) :=
  rfl

/-- Spatial diagonal entries `(f(ξ)⁻¹, a²(sinh²ξ + sin²η), a² sinh²ξ sin²η)` of the covariant
metric. -/
noncomputable def spatialDiag (S : SpheroidalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(S.metricFn (radialCoord x))⁻¹, S.scale x, S.axialScale x]

/-- Spatial diagonal entries `(f(ξ), a⁻²(sinh²ξ + sin²η)⁻¹, a⁻² sinh⁻²ξ sin⁻²η)` of the inverse
metric. -/
noncomputable def spatialDiagInv (S : SpheroidalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![S.metricFn (radialCoord x), (S.scale x)⁻¹, (S.axialScale x)⁻¹]

/-- Covariant metric component `g_{μν}` of the static spheroidal ansatz. -/
noncomputable def gComp (S : SpheroidalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then Sum.elim (fun _ => -(S.metricFn (radialCoord x))) (fun i => spatialDiag S x i) μ
  else 0

/-- Contravariant metric component `g^{μν}` of the inverse static spheroidal ansatz. -/
noncomputable def ginvComp (S : SpheroidalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    Sum.elim (fun _ => -(S.metricFn (radialCoord x))⁻¹) (fun i => spatialDiagInv S x i) μ
  else 0

/-- The regular chart of a static spheroidal metric: `f(ξ) ≠ 0`, and the two spheroidal scales
nonzero, where both the metric and its inverse are defined and nondegenerate. -/
def regular (S : SpheroidalMetric) : Set (SpaceTime 3) :=
  {x | S.metricFn (radialCoord x) ≠ 0 ∧ S.scale x ≠ 0 ∧ S.axialScale x ≠ 0}

@[simp]
lemma gComp_tt (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.gComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radialCoord x)) := by
  simp [gComp]

@[simp]
lemma gComp_rr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 0) (Sum.inr 0) = (S.metricFn (radialCoord x))⁻¹ := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_thetatheta (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 1) (Sum.inr 1) = S.scale x := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_phiphi (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 2) (Sum.inr 2) = S.axialScale x := by
  simp [gComp, spatialDiag]

@[simp]
lemma ginvComp_tt (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.ginvComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radialCoord x))⁻¹ := by
  simp [ginvComp]

@[simp]
lemma ginvComp_rr (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 0) (Sum.inr 0) = S.metricFn (radialCoord x) := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_thetatheta (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 1) (Sum.inr 1) = (S.scale x)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 2) (Sum.inr 2) = (S.axialScale x)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

-- TODO(dedup): duplicate of `StaticSphericalMetric.gComp_off`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- Off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (S : SpheroidalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : S.gComp x μ ν = 0 := by
  simp [gComp, h]

-- TODO(dedup): duplicate of `StaticSphericalMetric.ginvComp_off`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- Off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (S : SpheroidalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : S.ginvComp x μ ν = 0 := by
  simp [ginvComp, h]

-- TODO(dedup): duplicate of `StaticSphericalMetric.gComp_symm`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The static spheroidal components are symmetric, `g_{μν} = g_{νμ}`. -/
lemma gComp_symm (S : SpheroidalMetric) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    S.gComp x μ ν = S.gComp x ν μ := by
  by_cases h : μ = ν
  · rw [h]
  · rw [gComp_off S x h, gComp_off S x (Ne.symm h)]

-- TODO(dedup): duplicate of `StaticSphericalMetric.sum_gComp_mul_ginvComp`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- On the regular chart the metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_gComp_mul_ginvComp (S : SpheroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, S.gComp x μ ρ * S.ginvComp x ρ ν) =
      if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    have hif : (if μ = μ then (1 : ℝ) else 0) = 1 := by simp
    rw [hif, Finset.sum_eq_single μ]
    · rcases μ with i | i
      · simp only [gComp_tt, ginvComp_tt]
        field_simp [hx.1]
      · fin_cases i
        · show S.gComp x (Sum.inr 0) (Sum.inr 0) * S.ginvComp x (Sum.inr 0) (Sum.inr 0) = 1
          rw [gComp_rr, ginvComp_rr]
          field_simp [hx.1]
        · show S.gComp x (Sum.inr 1) (Sum.inr 1) * S.ginvComp x (Sum.inr 1) (Sum.inr 1) = 1
          rw [gComp_thetatheta, ginvComp_thetatheta]
          field_simp [hx.2.1]
        · show S.gComp x (Sum.inr 2) (Sum.inr 2) * S.ginvComp x (Sum.inr 2) (Sum.inr 2) = 1
          rw [gComp_phiphi, ginvComp_phiphi]
          field_simp [hx.2.2]
    · intro b _ hb
      rw [gComp_off S x (fun hh => hb hh.symm), zero_mul]
    · intro hmem
      simp at hmem
  · have hif : (if μ = ν then (1 : ℝ) else 0) = 0 := by simp [h]
    rw [hif, Finset.sum_eq_zero]
    intro ρ _
    by_cases h1 : μ = ρ
    · subst h1
      rw [ginvComp_off S x h, mul_zero]
    · rw [gComp_off S x h1, zero_mul]

/-!

## B. The coordinate metric on the regular chart

Both component functions are fed to `CoordinateMetric.ofComponents`, which returns the metric
together with the certified chart and inverse on it.

-/

-- TODO(dedup): duplicate of `StaticSphericalMetric.toCoordinateMetric`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The static spheroidal metric as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric (S : SpheroidalMetric) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents S.gComp S.ginvComp S.regular
    (fun x μ ν => S.gComp_symm x μ ν) (fun x hx μ ν => S.sum_gComp_mul_ginvComp x hx μ ν)

-- TODO(dedup): duplicate of `StaticSphericalMetric.toCoordinateMetric_domain`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The regular chart of the packaged coordinate metric is `S.regular`. -/
@[simp]
lemma toCoordinateMetric_domain (S : SpheroidalMetric) :
    S.toCoordinateMetric.domain = S.regular := rfl

-- TODO(dedup): duplicate of `StaticSphericalMetric.toCoordinateMetric_gComp`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The covariant components of the packaged coordinate metric are `S.gComp`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : SpheroidalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.gComp x μ ν = S.gComp x μ ν :=
  CoordinateMetric.ofComponents_gComp x μ ν

-- TODO(dedup): duplicate of `StaticSphericalMetric.toCoordinateMetric_ginvComp`;
-- move to `Metrics/Basic.lean` once the chart branches merge.
/-- The contravariant components of the packaged coordinate metric are `S.ginvComp`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : SpheroidalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.ginvComp x μ ν = S.ginvComp x μ ν :=
  CoordinateMetric.ofComponents_ginvComp x μ ν

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
