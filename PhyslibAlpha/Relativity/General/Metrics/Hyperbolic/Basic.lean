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

# Static hyperbolic (one-sheeted hyperboloidal) metrics

The static metric of an oblate spheroidal chart, whose coordinate surfaces include one-sheeted
hyperboloids, `diag(-f(μ), f(μ)⁻¹, a²(cosh²μ - sin²ν), a² cosh²μ sin²ν)`, as a coordinate metric.

## i. Overview

Oblate spheroidal coordinates `(t, μ, ν, φ)` are the rotational chart
`x = a cosh μ sin ν cos φ`, `y = a cosh μ sin ν sin φ`, `z = a sinh μ cos ν`, in which flat space
carries the line element `a²(cosh²μ - sin²ν)(dμ² + dν²) + a² cosh²μ sin²ν dφ²`. Its coordinate
surfaces are oblate spheroids and one-sheeted hyperboloids, which is what makes it the hyperbolic
member of the confocal-quadric triple, the companion of `Spheroidal` (two-sheeted, cosh in the axial
slot) and `Parabolic`. Reciprocating the time-time coefficient in the `dμ²` slot gives

`ds² = -f(μ) dt² + f(μ)⁻¹ dμ² + a²(cosh²μ - sin²ν) dν² + a² cosh²μ sin²ν dφ²`.

The distinguishing feature against the spheroidal family is the sign: `cosh²μ - sin²ν` replaces
`sinh²μ + sin²ν`. The metric is nondegenerate away from `f(μ) = 0`, and from the polar axis
`sin ν = 0` and the throat `cosh μ = sin ν` where a scale vanishes; that open chart is `S.regular`.

## ii. Key results

- `HyperbolicMetric` : the static hyperboloidal metric, parameterised by the focal parameter and the
  profile.
- `HyperbolicMetric.gComp`, `HyperbolicMetric.ginvComp` : the covariant and contravariant
  components.
- `HyperbolicMetric.regular` : the chart on which the metric is nondegenerate.
- `HyperbolicMetric.gComp_symm`, `HyperbolicMetric.sum_gComp_mul_ginvComp` : component symmetry and
  the Kronecker-delta contraction on the regular chart.
- `HyperbolicMetric.toCoordinateMetric` : the family as a `CoordinateMetric 3` on `regular`.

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

namespace Metrics.Hyperbolic

/-!

## A. The metric and its inverse components

The radial coordinate `μ` sits in slot `1` of `SpaceTime 3 = Fin 1 ⊕ Fin 3` and the angular
coordinate `ν` in slot `2`, through `Sum.inr 0` and `Sum.inr 1`; time is `Sum.inl 0`.

-/

/-- A static metric on an oblate spheroidal (one-sheeted hyperboloidal) chart, determined by the
focal parameter `a` and a single metric function `f(μ)`: the ansatz `g_tt = -f(μ)`,
`g_μμ = f(μ)⁻¹`, `g_νν = a²(cosh²μ - sin²ν)`, `g_φφ = a² cosh²μ sin²ν`. -/
structure HyperbolicMetric where
  /-- The focal parameter `a` of the hyperboloidal chart. -/
  a : ℝ
  /-- The metric function `f(μ)` entering `g_tt = -f(μ)` and `g_μμ = f(μ)⁻¹`. -/
  metricFn : ℝ → ℝ

namespace HyperbolicMetric

/-- The radial coordinate `μ` of a chart point. -/
noncomputable def radialCoord (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The angular coordinate `ν` of a chart point. -/
noncomputable def polarAngle (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- The common scale `a²(cosh²μ - sin²ν)` of the hyperboloidal chart. -/
noncomputable def scale (S : HyperbolicMetric) (x : SpaceTime 3) : ℝ :=
  S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 - Real.sin (polarAngle x) ^ 2)

/-- The axial scale `a² cosh²μ sin²ν` of the hyperboloidal chart. -/
noncomputable def axialScale (S : HyperbolicMetric) (x : SpaceTime 3) : ℝ :=
  S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2)

/-- The common scale written out in the chart coordinates. -/
lemma scale_eq (S : HyperbolicMetric) (x : SpaceTime 3) :
    S.scale x = S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 - Real.sin (polarAngle x) ^ 2) :=
  rfl

/-- The axial scale written out in the chart coordinates. -/
lemma axialScale_eq (S : HyperbolicMetric) (x : SpaceTime 3) :
    S.axialScale x = S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) ^ 2) :=
  rfl

/-- Spatial diagonal entries `(f(μ)⁻¹, a²(cosh²μ - sin²ν), a² cosh²μ sin²ν)` of the covariant
metric. -/
noncomputable def spatialDiag (S : HyperbolicMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(S.metricFn (radialCoord x))⁻¹, S.scale x, S.axialScale x]

/-- Spatial diagonal entries `(f(μ), a⁻²(cosh²μ - sin²ν)⁻¹, a⁻² cosh⁻²μ sin⁻²ν)` of the inverse
metric. -/
noncomputable def spatialDiagInv (S : HyperbolicMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![S.metricFn (radialCoord x), (S.scale x)⁻¹, (S.axialScale x)⁻¹]

/-- Covariant metric component `g_{μν}` of the static hyperboloidal ansatz. -/
noncomputable def gComp (S : HyperbolicMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : ℝ :=
  if α = β then Sum.elim (fun _ => -(S.metricFn (radialCoord x))) (fun i => spatialDiag S x i) α
  else 0

/-- Contravariant metric component `g^{αβ}` of the inverse static hyperboloidal ansatz. -/
noncomputable def ginvComp (S : HyperbolicMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : ℝ :=
  if α = β then
    Sum.elim (fun _ => -(S.metricFn (radialCoord x))⁻¹) (fun i => spatialDiagInv S x i) α
  else 0

/-- The regular chart of a static hyperboloidal metric: `f(μ) ≠ 0` and both chart scales nonzero,
where the metric and its inverse are defined and nondegenerate. -/
def regular (S : HyperbolicMetric) : Set (SpaceTime 3) :=
  {x | S.metricFn (radialCoord x) ≠ 0 ∧ S.scale x ≠ 0 ∧ S.axialScale x ≠ 0}

@[simp]
lemma gComp_tt (S : HyperbolicMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.gComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radialCoord x)) := by
  simp [gComp]

@[simp]
lemma gComp_rr (S : HyperbolicMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 0) (Sum.inr 0) = (S.metricFn (radialCoord x))⁻¹ := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_thetatheta (S : HyperbolicMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 1) (Sum.inr 1) = S.scale x := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_phiphi (S : HyperbolicMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 2) (Sum.inr 2) = S.axialScale x := by
  simp [gComp, spatialDiag]

@[simp]
lemma ginvComp_tt (S : HyperbolicMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.ginvComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radialCoord x))⁻¹ := by
  simp [ginvComp]

@[simp]
lemma ginvComp_rr (S : HyperbolicMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 0) (Sum.inr 0) = S.metricFn (radialCoord x) := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_thetatheta (S : HyperbolicMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 1) (Sum.inr 1) = (S.scale x)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : HyperbolicMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 2) (Sum.inr 2) = (S.axialScale x)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

/-- Off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (S : HyperbolicMetric) (x : SpaceTime 3) {α β : Fin 1 ⊕ Fin 3}
    (h : α ≠ β) : S.gComp x α β = 0 := by
  simp [gComp, h]

/-- Off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (S : HyperbolicMetric) (x : SpaceTime 3) {α β : Fin 1 ⊕ Fin 3}
    (h : α ≠ β) : S.ginvComp x α β = 0 := by
  simp [ginvComp, h]

/-- The static hyperboloidal components are symmetric, `g_{αβ} = g_{βα}`. -/
lemma gComp_symm (S : HyperbolicMetric) (x : SpaceTime 3) (α β : Fin 1 ⊕ Fin 3) :
    S.gComp x α β = S.gComp x β α := by
  by_cases h : α = β
  · rw [h]
  · rw [gComp_off S x h, gComp_off S x (Ne.symm h)]

/-- On the regular chart the metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{αρ} g^{ρβ} = δ_α^β`. -/
lemma sum_gComp_mul_ginvComp (S : HyperbolicMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (α β : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, S.gComp x α ρ * S.ginvComp x ρ β) =
      if α = β then 1 else 0 := by
  by_cases h : α = β
  · subst h
    have hif : (if α = α then (1 : ℝ) else 0) = 1 := by simp
    rw [hif, Finset.sum_eq_single α]
    · rcases α with i | i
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
  · have hif : (if α = β then (1 : ℝ) else 0) = 0 := by simp [h]
    rw [hif, Finset.sum_eq_zero]
    intro ρ _
    by_cases h1 : α = ρ
    · subst h1
      rw [ginvComp_off S x h, mul_zero]
    · rw [gComp_off S x h1, zero_mul]

/-!

## B. The coordinate metric on the regular chart

Both component functions are fed to `CoordinateMetric.ofComponents`, which returns the metric
together with the certified chart and inverse on it.

-/

/-- The static hyperboloidal metric as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric (S : HyperbolicMetric) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents S.gComp S.ginvComp S.regular
    (fun x α β => S.gComp_symm x α β) (fun x hx α β => S.sum_gComp_mul_ginvComp x hx α β)

/-- The regular chart of the packaged coordinate metric is `S.regular`. -/
@[simp]
lemma toCoordinateMetric_domain (S : HyperbolicMetric) :
    S.toCoordinateMetric.domain = S.regular := rfl

/-- The covariant components of the packaged coordinate metric are `S.gComp`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : HyperbolicMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.gComp x α β = S.gComp x α β :=
  CoordinateMetric.ofComponents_gComp x α β

/-- The contravariant components of the packaged coordinate metric are `S.ginvComp`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : HyperbolicMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.ginvComp x α β = S.ginvComp x α β :=
  CoordinateMetric.ofComponents_ginvComp x α β

end HyperbolicMetric

end Metrics.Hyperbolic

end GeneralRelativity
