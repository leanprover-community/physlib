/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
import Mathlib.Tactic.FieldSimp

/-!

# Static spherically symmetric metrics

The static spherically symmetric metric `diag(-f(r), f(r)⁻¹, r², r² sin²θ)` as a coordinate metric.

## i. Overview

A static spherically symmetric spacetime in coordinates `(t, r, θ, φ)` is determined by a single
radial metric function `f(r) = S.metricFn r`, with line element
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`, so the two radial components satisfy
`g_tt g_rr = -1`. The metric is nondegenerate away from the origin `r = 0`, the horizons where
`f(r) = 0`, and the polar axis where `sin θ = 0`; that open chart is `S.regular`, and on it the
inverse metric is `diag(-f⁻¹, f, r⁻², r⁻² sin⁻²θ)`. Writing both as component functions of the
chart, `S.toCoordinateMetric` packages them with `CoordinateMetric.ofComponents`, so every
curvature operator of `CoordinateMetric/{Christoffel,Riemann,Ricci,Einstein}.lean` applies to this
family, and the Schwarzschild, Schwarzschild–de Sitter and Reissner–Nordström metrics are its
instances at particular `f`.

## ii. Key results

- `StaticSphericalMetric` : a static spherically symmetric metric, parameterized by `metricFn`.
- `StaticSphericalMetric.gComp`, `StaticSphericalMetric.ginvComp` : the covariant components
  `diag(-f, f⁻¹, r², r² sin²θ)` and contravariant components `diag(-f⁻¹, f, r⁻², r⁻² sin⁻²θ)`.
- `StaticSphericalMetric.regular` : the chart `r ≠ 0`, `f(r) ≠ 0`, `sin θ ≠ 0` on which the metric
  is nondegenerate, and `StaticSphericalMetric.eventually_regular`, which shows that a regular
  point has a regular neighbourhood.
- `StaticSphericalMetric.gComp_symm`, `StaticSphericalMetric.sum_gComp_mul_ginvComp` : component
  symmetry and the Kronecker-delta contraction on the regular chart.
- `StaticSphericalMetric.toCoordinateMetric` : the metric as a `CoordinateMetric 3` on `regular`,
  with `StaticSphericalMetric.toCoordinateMetric_gComp` and
  `StaticSphericalMetric.toCoordinateMetric_ginvComp` reading back the components.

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

namespace StaticSpherical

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

namespace StaticSphericalMetric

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

/-- Covariant metric component `g_{μν}` of the ansatz `diag(-f(r), f(r)⁻¹, r², r² sin²θ)`. -/
noncomputable def gComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then Sum.elim (fun _ => -(S.metricFn (radius x))) (fun i => spatialDiag S x i) μ
  else 0

/-- Contravariant metric component `g^{μν}` of the inverse ansatz
`diag(-f(r)⁻¹, f(r), r⁻², r⁻² sin⁻²θ)`. -/
noncomputable def ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    Sum.elim (fun _ => -(S.metricFn (radius x))⁻¹) (fun i => spatialDiagInv S x i) μ
  else 0

/-- The regular chart of a static spherically symmetric metric: `r ≠ 0`, `f(r) ≠ 0` and
`sin θ ≠ 0`, where both the metric and its inverse are defined and nondegenerate. -/
def regular (S : StaticSphericalMetric) : Set (SpaceTime 3) :=
  {x | radius x ≠ 0 ∧ S.metricFn (radius x) ≠ 0 ∧ Real.sin (polar x) ≠ 0}

/-- The chart of regular points is open: regularity persists on a neighbourhood. -/
lemma eventually_regular (S : StaticSphericalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radius x)) :
    ∀ᶠ y in nhds x, y ∈ S.regular := by
  have hr : ContinuousAt (fun y : SpaceTime 3 => radius y) x :=
    (Lorentz.Vector.coordCLM (Sum.inr 0 : Fin 1 ⊕ Fin 3)).continuous.continuousAt
  have hp : ContinuousAt (fun y : SpaceTime 3 => polar y) x :=
    (Lorentz.Vector.coordCLM (Sum.inr 1 : Fin 1 ⊕ Fin 3)).continuous.continuousAt
  filter_upwards [hr.eventually_ne hx.1, (hcont.comp hr).eventually_ne hx.2.1,
    (Real.continuous_sin.continuousAt.comp hp).eventually_ne hx.2.2] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

@[simp]
lemma gComp_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.gComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radius x)) := by
  simp [gComp]

@[simp]
lemma gComp_rr (S : StaticSphericalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 0) (Sum.inr 0) = (S.metricFn (radius x))⁻¹ := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 1) (Sum.inr 1) = (radius x) ^ 2 := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) :
    S.gComp x (Sum.inr 2) (Sum.inr 2) =
      (radius x) ^ 2 * Real.sin (polar x) ^ 2 := by
  simp [gComp, spatialDiag]

@[simp]
lemma ginvComp_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (i : Fin 1) :
    S.ginvComp x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radius x))⁻¹ := by
  simp [ginvComp]

@[simp]
lemma ginvComp_rr (S : StaticSphericalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 0) (Sum.inr 0) = S.metricFn (radius x) := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 1) (Sum.inr 1) = ((radius x) ^ 2)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) :
    S.ginvComp x (Sum.inr 2) (Sum.inr 2) =
      ((radius x) ^ 2 * Real.sin (polar x) ^ 2)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

/-- Off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (S : StaticSphericalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : S.gComp x μ ν = 0 := by
  simp [gComp, h]

/-- Off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (S : StaticSphericalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : S.ginvComp x μ ν = 0 := by
  simp [ginvComp, h]

/-- The static spherically symmetric metric components are symmetric, `g_{μν} = g_{νμ}`. -/
lemma gComp_symm (S : StaticSphericalMetric) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    S.gComp x μ ν = S.gComp x ν μ := by
  by_cases h : μ = ν
  · rw [h]
  · rw [gComp_off S x h, gComp_off S x (Ne.symm h)]

/-- On the regular chart the metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_gComp_mul_ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, S.gComp x μ ρ * S.ginvComp x ρ ν) =
      if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    have hif : (if μ = μ then (1 : ℝ) else 0) = 1 := by simp
    rw [hif, Finset.sum_eq_single μ]
    · rcases μ with i | i
      · simp only [gComp_tt, ginvComp_tt]
        field_simp [hx.2.1]
      · fin_cases i
        · show S.gComp x (Sum.inr 0) (Sum.inr 0) * S.ginvComp x (Sum.inr 0) (Sum.inr 0) = 1
          rw [gComp_rr, ginvComp_rr]
          field_simp [hx.2.1]
        · show S.gComp x (Sum.inr 1) (Sum.inr 1) * S.ginvComp x (Sum.inr 1) (Sum.inr 1) = 1
          rw [gComp_thetatheta, ginvComp_thetatheta]
          field_simp [hx.1]
        · show S.gComp x (Sum.inr 2) (Sum.inr 2) * S.ginvComp x (Sum.inr 2) (Sum.inr 2) = 1
          rw [gComp_phiphi, ginvComp_phiphi]
          field_simp [hx.1, hx.2.2]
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

/-- The static spherically symmetric metric as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric (S : StaticSphericalMetric) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents S.gComp S.ginvComp S.regular
    (fun x μ ν => S.gComp_symm x μ ν) (fun x hx μ ν => S.sum_gComp_mul_ginvComp x hx μ ν)

/-- The regular chart of the packaged coordinate metric is `S.regular`. -/
@[simp]
lemma toCoordinateMetric_domain (S : StaticSphericalMetric) :
    S.toCoordinateMetric.domain = S.regular := rfl

/-- The covariant components of the packaged coordinate metric are `S.gComp`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.gComp x μ ν = S.gComp x μ ν :=
  CoordinateMetric.ofComponents_gComp x μ ν

/-- The contravariant components of the packaged coordinate metric are `S.ginvComp`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : S.toCoordinateMetric.ginvComp x μ ν = S.ginvComp x μ ν :=
  CoordinateMetric.ofComponents_ginvComp x μ ν

end StaticSphericalMetric

end StaticSpherical

end GeneralRelativity
