/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.Metrics.Basic
import Mathlib.Tactic.FieldSimp

/-!

# Static spherically symmetric metrics

The static spherically symmetric metric `diag(-f(r), f(r)⁻¹, r², r² sin²θ)` as a coordinate metric.

## i. Overview

A static spherically symmetric spacetime in coordinates `(t, r, θ, φ)` is determined by a single
radial metric function `f(r) = S.metricFn r`, with line element
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`, so the two radial components satisfy
`g_tt g_rr = -1`. The metric is nondegenerate away from the origin `r = 0`, the horizons where
`f(r) = 0`, and the polar axis where `sin θ = 0`; that open chart is `regular S`.

On that chart `toCoordinateMetric S` packages the components as a `CoordinateMetric 3`, so every
curvature operator of `CoordinateMetric/{Christoffel,Riemann,Ricci,Einstein}.lean` applies to this
family. The Schwarzschild, Schwarzschild–de Sitter and Reissner–Nordström metrics are its instances
at particular `f`.

## ii. Key results

- `StaticSphericalMetric` : a static spherically symmetric metric, parameterized by `metricFn`.
- `Metrics.Spherical.gComp`, `Metrics.Spherical.ginvComp` : the covariant components
  `diag(-f, f⁻¹, r², r² sin²θ)` and contravariant components `diag(-f⁻¹, f, r⁻², r⁻² sin⁻²θ)`.
- `Metrics.Spherical.regular` : the chart `r ≠ 0`, `f(r) ≠ 0`, `sin θ ≠ 0` on which the metric
  is nondegenerate, and `Metrics.Spherical.eventually_regular`, which shows that a regular
  point has a regular neighbourhood.
- `Metrics.Spherical.gComp_symm`, `Metrics.Spherical.sum_gComp_mul_ginvComp` : component
  symmetry and the Kronecker-delta contraction on the regular chart.
- `Metrics.Spherical.toCoordinateMetric` : the metric as a `CoordinateMetric 3` on `regular`,
  with `Metrics.Spherical.toCoordinateMetric_gComp` and
  `Metrics.Spherical.toCoordinateMetric_ginvComp` reading back the components.

## iii. Table of contents

- A. The metric and its inverse components
- B. The coordinate metric on the regular chart

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 (Sec. 23.2).
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 13.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace Metrics.Spherical

/-!

## A. The metric and its inverse components

The chart carries the radial coordinate in slot `1` and the polar angle in slot `2` of
`SpaceTime 3 = Fin 1 ⊕ Fin 3`, namely through `Sum.inr 0` and `Sum.inr 1`, and the time coordinate
is the single slot `Sum.inl 0`.

-/

/-- A static spherically symmetric four-dimensional metric determined by a single radial metric
function `f(r)`: the ansatz `g_tt = -f(r)`, `g_rr = f(r)⁻¹`, `g_{θθ} = r²`, `g_{φφ} = r² sin²θ`,
which automatically satisfies `g_tt g_rr = -1`. -/
structure StaticSphericalMetric where
  /-- The radial metric function `f(r)` entering `g_tt = -f(r)` and `g_rr = f(r)⁻¹`. -/
  metricFn : ℝ → ℝ

/-- The radial coordinate `r` of a chart point. -/
noncomputable def radius (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The polar angle `θ` of a chart point. -/
noncomputable def polar (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- Spatial diagonal entries `(f(r)⁻¹, r², r² sin²θ)` of the covariant metric. -/
noncomputable def spatialDiag (S : StaticSphericalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(S.metricFn (radius x))⁻¹, (radius x) ^ 2, (radius x) ^ 2 * Real.sin (polar x) ^ 2]

/-- Spatial diagonal entries `(f(r), r⁻², (r sin θ)⁻²)` of the inverse metric. -/
noncomputable def spatialDiagInv (S : StaticSphericalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![S.metricFn (radius x), ((radius x) ^ 2)⁻¹, ((radius x) ^ 2 * Real.sin (polar x) ^ 2)⁻¹]

/-- The regular chart of a static spherically symmetric metric: `r ≠ 0`, `f(r) ≠ 0` and
`sin θ ≠ 0`, where both the metric and its inverse are defined and nondegenerate. -/
def regular (S : StaticSphericalMetric) : Set (SpaceTime 3) :=
  {x | radius x ≠ 0 ∧ S.metricFn (radius x) ≠ 0 ∧ Real.sin (polar x) ≠ 0}

/-- The components of the static spherically symmetric metric as a static diagonal chart: the
diagonal entries `-f(r)`, `f(r)⁻¹`, `r²`, `r² sin²θ`, with their reciprocals on `regular S`. -/
noncomputable def components (S : StaticSphericalMetric) : Metrics.StaticDiagonal where
  diag x μ := Sum.elim (fun _ => -(S.metricFn (radius x))) (fun i => spatialDiag S x i) μ
  diagInv x μ := Sum.elim (fun _ => -(S.metricFn (radius x))⁻¹) (fun i => spatialDiagInv S x i) μ
  regular := regular S
  mem_regular x := by
    constructor
    · rintro ⟨hr, hf, hs⟩ i
      rcases i with _ | i
      · simpa [spatialDiag] using neg_ne_zero.mpr hf
      · fin_cases i
        · simpa [spatialDiag, spatialDiagInv] using inv_ne_zero hf
        · simpa [spatialDiag, spatialDiagInv] using pow_ne_zero 2 hr
        · simpa [spatialDiag, spatialDiagInv] using
            mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hs)
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · exact (pow_ne_zero_iff two_ne_zero).mp
          (by simpa [spatialDiag, spatialDiagInv] using h (Sum.inr 1))
      · simpa [spatialDiag] using neg_ne_zero.mp (h (Sum.inl 0))
      · exact (pow_ne_zero_iff two_ne_zero).mp
          (mul_ne_zero_iff.mp (by simpa [spatialDiag, spatialDiagInv] using h (Sum.inr 2))).2
  inv x hx i := by
    rcases i with j | i
    · fin_cases j
      simp [spatialDiag]
      field_simp [hx.2.1]
    · fin_cases i
      · simp [spatialDiag, spatialDiagInv]
        field_simp [hx.2.1]
      · simp [spatialDiag, spatialDiagInv]
        field_simp [hx.1]
      · simp [spatialDiag, spatialDiagInv]
        field_simp [hx.1, hx.2.2]

/-- Covariant metric component `g_{μν}` of the ansatz `diag(-f(r), f(r)⁻¹, r², r² sin²θ)`. -/
noncomputable def gComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (components S).gComp x μ ν

/-- Contravariant metric component `g^{μν}` of the inverse ansatz
`diag(-f(r)⁻¹, f(r), r⁻², r⁻² sin⁻²θ)`. -/
noncomputable def ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  (components S).ginvComp x μ ν

/-- The chart of regular points is open: regularity persists on a neighbourhood. -/
lemma eventually_regular (S : StaticSphericalMetric) {x : SpaceTime 3} (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x)) :
    ∀ᶠ y in nhds x, y ∈ regular S := by
  have hr : ContinuousAt (fun y : SpaceTime 3 => radius y) x :=
    (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).continuous.continuousAt
  have hp : ContinuousAt (fun y : SpaceTime 3 => polar y) x :=
    (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).continuous.continuousAt
  refine StaticDiagonal.eventually_regular (components S) hx ?_
  intro i
  rcases i with _ | i
  · exact (hcont.comp hr).neg
  · fin_cases i
    · exact (hcont.comp hr).inv₀ hx.2.1
    · exact hr.pow 2
    · exact (hr.pow 2).mul ((Real.continuous_sin.continuousAt.comp hp).pow 2)

@[simp]
lemma gComp_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (i : Fin 1) :
    gComp S x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radius x)) := by
  simp [gComp, StaticDiagonal.gComp, components]

@[simp]
lemma gComp_rr (S : StaticSphericalMetric) (x : SpaceTime 3) :
    gComp S x (Sum.inr 0) (Sum.inr 0) = (S.metricFn (radius x))⁻¹ := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma gComp_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) :
    gComp S x (Sum.inr 1) (Sum.inr 1) = (radius x) ^ 2 := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma gComp_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) :
    gComp S x (Sum.inr 2) (Sum.inr 2) =
      (radius x) ^ 2 * Real.sin (polar x) ^ 2 := by
  simp [gComp, StaticDiagonal.gComp, components, spatialDiag]

@[simp]
lemma ginvComp_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (i : Fin 1) :
    ginvComp S x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radius x))⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components]

@[simp]
lemma ginvComp_rr (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 0) (Sum.inr 0) = S.metricFn (radius x) := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

@[simp]
lemma ginvComp_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 1) (Sum.inr 1) = ((radius x) ^ 2)⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 2) (Sum.inr 2) =
      ((radius x) ^ 2 * Real.sin (polar x) ^ 2)⁻¹ := by
  simp [ginvComp, StaticDiagonal.ginvComp, components, spatialDiagInv]

/-- Off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (S : StaticSphericalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : gComp S x μ ν = 0 :=
  (components S).gComp_off x h

/-- Off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (S : StaticSphericalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : ginvComp S x μ ν = 0 :=
  (components S).ginvComp_off x h

/-- The static spherically symmetric metric components are symmetric, `g_{μν} = g_{νμ}`. -/
lemma gComp_symm (S : StaticSphericalMetric) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    gComp S x μ ν = gComp S x ν μ :=
  (components S).gComp_symm x μ ν

/-- On the regular chart the metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_gComp_mul_ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, gComp S x μ ρ * ginvComp S x ρ ν) =
      if μ = ν then 1 else 0 :=
  (components S).sum_gComp_mul_ginvComp x hx μ ν

/-!

## B. The coordinate metric on the regular chart

Both component functions are fed to `CoordinateMetric.ofComponents`, which returns the metric
together with the certified chart and inverse on it.

-/

/-- The static spherically symmetric metric as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric (S : StaticSphericalMetric) : CoordinateMetric 3 :=
  (components S).toCoordinateMetric

/-- The regular chart of the packaged coordinate metric is `regular S`. -/
@[simp]
lemma toCoordinateMetric_domain (S : StaticSphericalMetric) :
    (toCoordinateMetric S).domain = regular S := rfl

/-- The covariant components of the packaged coordinate metric are `gComp S`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : (toCoordinateMetric S).gComp x μ ν = gComp S x μ ν :=
  (components S).toCoordinateMetric_gComp x μ ν

/-- The contravariant components of the packaged coordinate metric are `ginvComp S`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : (toCoordinateMetric S).ginvComp x μ ν = ginvComp S x μ ν :=
  (components S).toCoordinateMetric_ginvComp x μ ν

end Metrics.Spherical

end GeneralRelativity
