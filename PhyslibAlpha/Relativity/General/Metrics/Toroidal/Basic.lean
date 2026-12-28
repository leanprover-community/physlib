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

# Static toroidal metrics

The static metric of a toroidal chart, `diag(-f(ξ), f(ξ)⁻¹, a²(cosh ξ - cos η)⁻²,
a² sinh²ξ (cosh ξ - cos η)⁻²)`, as a coordinate metric.

## i. Overview

Toroidal coordinates `(t, ξ, η, φ)` are the rotational chart
`x = a sinh ξ cos φ/(cosh ξ - cos η)`, `y = a sinh ξ sin φ/(cosh ξ - cos η)`,
`z = a sin η/(cosh ξ - cos η)`, in which flat space carries the line element
`a²(cosh ξ - cos η)⁻² (dξ² + dη² + sinh²ξ dφ²)`. Its coordinate surfaces are tori and spheres
through a common circle, which is what makes it the fourth member of the confocal-quadric family,
after `Spheroidal`, `Parabolic` and `Hyperbolic`. Reciprocating the time-time coefficient in the
`dξ²` slot gives

`ds² = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(cosh ξ - cos η)⁻² dη² + a² sinh²ξ (cosh ξ - cos η)⁻² dφ²`.

The distinguishing feature against the other three is that the two scales are not independent
products: both carry the conformal factor `a²(cosh ξ - cos η)⁻²`, and the axial one is that factor
times `sinh²ξ`. The chart therefore stays regular exactly where `f(ξ)`, `cosh ξ - cos η` and
`sinh ξ` are all nonzero, which excludes the polar axis `ξ = 0` and the degenerate ring at
`ξ = η = 0`; that open chart is `S.regular`.

## ii. Key results

- `ToroidalMetric` : the static toroidal metric, parameterised by the focal parameter and the
  profile.
- `ToroidalMetric.gComp`, `ToroidalMetric.ginvComp` : the covariant and contravariant
  components.
- `ToroidalMetric.components` : the same diagonal entries as a `Metrics.StaticDiagonal`, which
  supplies the symmetry, contraction and packaging lemmas shared by the static diagonal charts.
- `ToroidalMetric.regular` : the chart on which the metric is nondegenerate, with
  `ToroidalMetric.eventually_regular` showing that a regular point has a regular neighbourhood.
- `ToroidalMetric.scale_eq`, `ToroidalMetric.axialScale_eq` : the two chart scales as `a²` and
  `a² sinh²ξ`, each divided by the square of the conformal factor.
- `ToroidalMetric.a_ne_zero`, `conformal_ne_zero`, `sinh_ne_zero` : the three quantities the
  metric function of the chart has to be nonzero on.
- `ToroidalMetric.gComp_symm`, `ToroidalMetric.sum_gComp_mul_ginvComp` : component symmetry and
  the Kronecker-delta contraction on the regular chart.
- `ToroidalMetric.toCoordinateMetric` : the family as a `CoordinateMetric 3` on `regular`.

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

namespace Metrics.Toroidal

/-!

## A. The metric and its inverse components

The radial coordinate `ξ` sits in slot `1` of `SpaceTime 3 = Fin 1 ⊕ Fin 3` and the angular
coordinate `η` in slot `2`, through `Sum.inr 0` and `Sum.inr 1`; time is `Sum.inl 0`.

-/

/-- A static metric on a toroidal chart, determined by the focal parameter `a` and a single metric
function `f(ξ)`: the ansatz `g_tt = -f(ξ)`, `g_ξξ = f(ξ)⁻¹`, `g_ηη = a²(cosh ξ - cos η)⁻²`,
`g_φφ = a² sinh²ξ (cosh ξ - cos η)⁻²`. -/
structure ToroidalMetric where
  /-- The focal parameter `a` of the toroidal chart. -/
  a : ℝ
  /-- The metric function `f(ξ)` entering `g_tt = -f(ξ)` and `g_ξξ = f(ξ)⁻¹`. -/
  metricFn : ℝ → ℝ

namespace ToroidalMetric

/-- The chart coordinate `ξ` of a point of the spacetime. -/
noncomputable def xiCoord (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The chart coordinate `η` of a point of the spacetime. -/
noncomputable def etaCoord (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- The conformal factor `D = cosh ξ - cos η` of the toroidal chart, whose reciprocal square is the
common factor of the two spatial scales. -/
noncomputable def conformal (x : SpaceTime 3) : ℝ :=
  Real.cosh (xiCoord x) - Real.cos (etaCoord x)

/-- The angular scale `a²(cosh ξ - cos η)⁻²` of the toroidal chart. -/
noncomputable def scale (S : ToroidalMetric) (x : SpaceTime 3) : ℝ :=
  S.a ^ 2 / (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2

/-- The axial scale `a² sinh²ξ (cosh ξ - cos η)⁻²` of the toroidal chart. -/
noncomputable def axialScale (S : ToroidalMetric) (x : SpaceTime 3) : ℝ :=
  S.a ^ 2 * Real.sinh (xiCoord x) ^ 2 /
    (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2

/-- The angular scale is `a²` divided by the square of the conformal factor. -/
lemma scale_eq (S : ToroidalMetric) (x : SpaceTime 3) :
    S.scale x = S.a ^ 2 / conformal x ^ 2 := rfl

/-- The axial scale is `a² sinh²ξ` divided by the square of the conformal factor. -/
lemma axialScale_eq (S : ToroidalMetric) (x : SpaceTime 3) :
    S.axialScale x = S.a ^ 2 * Real.sinh (xiCoord x) ^ 2 / conformal x ^ 2 := rfl

/-- Spatial diagonal entries `(f(ξ)⁻¹, a²(cosh ξ - cos η)⁻², a² sinh²ξ (cosh ξ - cos η)⁻²)` of the
covariant metric. -/
noncomputable def spatialDiag (S : ToroidalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(S.metricFn (xiCoord x))⁻¹, S.scale x, S.axialScale x]

/-- Spatial diagonal entries `(f(ξ), a⁻²(cosh ξ - cos η)², a⁻² sinh⁻²ξ (cosh ξ - cos η)²)` of the
inverse metric. -/
noncomputable def spatialDiagInv (S : ToroidalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![S.metricFn (xiCoord x), (S.scale x)⁻¹, (S.axialScale x)⁻¹]

/-- The regular chart of a static toroidal metric: `f(ξ) ≠ 0` and both chart scales nonzero,
where the metric and its inverse are defined and nondegenerate. -/
def regular (S : ToroidalMetric) : Set (SpaceTime 3) :=
  {x | S.metricFn (xiCoord x) ≠ 0 ∧ S.scale x ≠ 0 ∧ S.axialScale x ≠ 0}

/-- The components of the static toroidal metric as a static diagonal chart: the diagonal entries
`-f(ξ)`, `f(ξ)⁻¹`, `a²(cosh ξ - cos η)⁻²` and `a² sinh²ξ (cosh ξ - cos η)⁻²`, with their
reciprocals on `regular S`. -/
noncomputable def components (S : ToroidalMetric) : Metrics.StaticDiagonal where
  diag x μ := Sum.elim (fun _ => -(S.metricFn (xiCoord x))) (fun i => spatialDiag S x i) μ
  diagInv x μ := Sum.elim (fun _ => -(S.metricFn (xiCoord x))⁻¹) (fun i => spatialDiagInv S x i) μ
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

/-- Covariant metric component `g_{ξη}` of the static toroidal ansatz. -/
noncomputable def gComp (S : ToroidalMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : ℝ :=
  (components S).gComp x α β

/-- Contravariant metric component `g^{αβ}` of the inverse static toroidal ansatz. -/
noncomputable def ginvComp (S : ToroidalMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : ℝ :=
  (components S).ginvComp x α β

@[simp]
lemma gComp_tt (S : ToroidalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.gComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (xiCoord x)) := by
  simp [gComp, StaticDiagonal.gComp, components]

@[simp]
lemma gComp_xixi (S : ToroidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 0) (Sum.inr 0) = (S.metricFn (xiCoord x))⁻¹ := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma gComp_etaeta (S : ToroidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 1) (Sum.inr 1) = S.scale x := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma gComp_phiphi (S : ToroidalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 2) (Sum.inr 2) = S.axialScale x := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma ginvComp_tt (S : ToroidalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.ginvComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (xiCoord x))⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components]

@[simp]
lemma ginvComp_xixi (S : ToroidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 0) (Sum.inr 0) = S.metricFn (xiCoord x) := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

@[simp]
lemma ginvComp_etaeta (S : ToroidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 1) (Sum.inr 1) = (S.scale x)⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : ToroidalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 2) (Sum.inr 2) = (S.axialScale x)⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

/-- Off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (S : ToroidalMetric) (x : SpaceTime 3) {α β : Fin 1 ⊕ Fin 3}
    (h : α ≠ β) : S.gComp x α β = 0 :=
  (components S).gComp_off x h

/-- Off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (S : ToroidalMetric) (x : SpaceTime 3) {α β : Fin 1 ⊕ Fin 3}
    (h : α ≠ β) : S.ginvComp x α β = 0 :=
  (components S).ginvComp_off x h

/-- The static toroidal components are symmetric, `g_{αβ} = g_{βα}`. -/
lemma gComp_symm (S : ToroidalMetric) (x : SpaceTime 3) (α β : Fin 1 ⊕ Fin 3) :
    S.gComp x α β = S.gComp x β α :=
  (components S).gComp_symm x α β

/-- On the regular chart the metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{αρ} g^{ρβ} = δ_α^β`. -/
lemma sum_gComp_mul_ginvComp (S : ToroidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (α β : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, S.gComp x α ρ * S.ginvComp x ρ β) =
      if α = β then 1 else 0 :=
  (components S).sum_gComp_mul_ginvComp x hx α β

/-!

## B. The coordinate metric on the regular chart

Both component functions are fed to `CoordinateMetric.ofComponents`, which returns the metric
together with the certified chart and inverse on it.

-/

/-- The focal parameter is nonzero on the regular chart. -/
lemma a_ne_zero (S : ToroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular) : S.a ≠ 0 := by
  have h := hx.2.1
  rw [scale_eq] at h
  exact (pow_ne_zero_iff two_ne_zero).mp (div_ne_zero_iff.mp h).1

/-- The conformal factor `D = cosh ξ - cos η` does not vanish on the regular chart. -/
lemma conformal_ne_zero (S : ToroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular) :
    Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0 := by
  have h := hx.2.1
  rw [scale_eq] at h
  exact (pow_ne_zero_iff two_ne_zero).mp (div_ne_zero_iff.mp h).2

/-- `sinh ξ` does not vanish on the regular chart. -/
lemma sinh_ne_zero (S : ToroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular) :
    Real.sinh (xiCoord x) ≠ 0 := by
  have h := hx.2.2
  rw [axialScale_eq] at h
  exact (pow_ne_zero_iff two_ne_zero).mp (mul_ne_zero_iff.mp (div_ne_zero_iff.mp h).1).2

/-- The chart of regular points is open: regularity persists on a neighbourhood. -/
lemma eventually_regular (S : ToroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (xiCoord x)) :
    ∀ᶠ y in nhds x, y ∈ S.regular := by
  have hr : ContinuousAt (fun y : SpaceTime 3 => xiCoord y) x :=
    (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).continuous.continuousAt
  have hp : ContinuousAt (fun y : SpaceTime 3 => etaCoord y) x :=
    (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).continuous.continuousAt
  have hDcont : ContinuousAt
      (fun y : SpaceTime 3 => Real.cosh (xiCoord y) - Real.cos (etaCoord y)) x :=
    (Real.continuous_cosh.continuousAt.comp hr).sub (Real.continuous_cos.continuousAt.comp hp)
  have hsinh : ContinuousAt (fun y : SpaceTime 3 => Real.sinh (xiCoord y)) x :=
    Real.continuous_sinh.continuousAt.comp hr
  have hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0 := conformal_ne_zero S hx
  refine StaticDiagonal.eventually_regular (components S) hx ?_
  intro i
  rcases i with _ | i
  · exact (hcont.comp hr).neg
  · fin_cases i
    · exact (hcont.comp hr).inv₀ hx.1
    · exact continuousAt_const.div (hDcont.pow 2) (pow_ne_zero 2 hD)
    · exact (continuousAt_const.mul (hsinh.pow 2)).div (hDcont.pow 2) (pow_ne_zero 2 hD)

/-- The static toroidal metric as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric (S : ToroidalMetric) : CoordinateMetric 3 :=
  (components S).toCoordinateMetric

/-- The regular chart of the packaged coordinate metric is `S.regular`. -/
@[simp]
lemma toCoordinateMetric_domain (S : ToroidalMetric) :
    S.toCoordinateMetric.domain = S.regular := rfl

/-- The covariant components of the packaged coordinate metric are `S.gComp`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : ToroidalMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.gComp x α β = S.gComp x α β :=
  (components S).toCoordinateMetric_gComp x α β

/-- The contravariant components of the packaged coordinate metric are `S.ginvComp`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : ToroidalMetric) (x : SpaceTime 3)
    (α β : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.ginvComp x α β = S.ginvComp x α β :=
  (components S).toCoordinateMetric_ginvComp x α β

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
