/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Physlib.Relativity.SpeedOfLight
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic

/-!

# FLRW spacetime metric

The comoving FLRW metric `diag(-1, a(t)²/(1 - k r²), a(t)² r², a(t)² r² sin²θ)` as a coordinate
metric.

## i. Overview

The homogeneous, isotropic Friedmann–Lemaître–Robertson–Walker spacetime in comoving spherical
coordinates `x = (t, r, θ, φ)` is parameterized by a scale factor `a(t)` and normalized spatial
curvature `k`, with line element

`g = diag(-1, a(t)² / (1 - k r²), a(t)² r², a(t)² r² sin²θ)`.

The metric is nondegenerate where the scale factor, `r`, `1 - k r²` and `sin θ` are all nonzero;
that chart is `regular S`. On it `toCoordinateMetric S` packages the components as a
`CoordinateMetric 3`, so the curvature operators of
`CoordinateMetric/{Christoffel,Riemann,Ricci,Einstein}.lean` apply to FLRW. Section C records the
chart point constructor and the partial-derivative rules for profiles of the coordinates.

## ii. Key results

- `FLRWSpacetime` : comoving FLRW spacetime parameterized by scale factor `a` and curvature `k`.
- `FLRWSpacetime.gComp`, `FLRWSpacetime.ginvComp` : the covariant components
  `diag(-1, a²/(1 - k r²), a² r², a² r² sin²θ)` and their inverse.
- `FLRWSpacetime.regular` : the chart `a(t) ≠ 0`, `r ≠ 0`, `1 - k r² ≠ 0`, `sin θ ≠ 0`.
- `FLRWSpacetime.gComp_symm`, `FLRWSpacetime.sum_gComp_mul_ginvComp` : component symmetry and the
  Kronecker-delta contraction on the regular chart.
- `FLRWSpacetime.toCoordinateMetric` : the metric as a `CoordinateMetric 3` on `regular`, with
  `FLRWSpacetime.toCoordinateMetric_gComp` and `FLRWSpacetime.toCoordinateMetric_ginvComp` reading
  back the components.
- `FLRWSpacetime.chartPoint` : the chart point with coordinate time `c t`, radius `r₀` and polar
  angle `θ₀`.
- `FLRWSpacetime.deriv_comp_time_at` and its siblings : chain rules and differentiability for
  profiles of the chart coordinates.

## iii. Table of contents

- A. The metric and its inverse components
- B. The coordinate metric on the regular chart
- C. Chart points and coordinate calculus

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 5 (Sec. 5.1-5.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 27.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 8
  (https://arxiv.org/pdf/gr-qc/9712019#page=201). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity

open SpaceTime

open scoped SpaceTime

namespace Cosmology.FLRW

/-!

## A. The metric and its inverse components

The chart carries the scale factor in slot `0` (`Sum.inl 0`), the radius in slot `1`
(`Sum.inr 0`) and the polar angle in slot `2` (`Sum.inr 1`) of `SpaceTime 3 = Fin 1 ⊕ Fin 3`.

-/

/-- Comoving Friedmann–Lemaître–Robertson–Walker (FLRW) spacetime parameterized by a scale
factor `a(t)` and spatial curvature `k`. -/
structure FLRWSpacetime where
  /-- Scale factor `a(t)` as a function of comoving coordinate time. -/
  a : ℝ → ℝ
  /-- Normalized spatial curvature parameter `k`. -/
  k : ℝ

namespace FLRWSpacetime

/-- The comoving coordinate time `t` of a chart point. -/
noncomputable def time (x : SpaceTime 3) : ℝ := x (Sum.inl 0)

/-- The comoving radial coordinate `r` of a chart point. -/
noncomputable def radius (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The polar angle `θ` of a chart point. -/
noncomputable def polar (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- The chart point with coordinate time `c t`, where `c` is the speed of light and `t` is cosmic
time, radius `r₀`, polar angle `θ₀`, and azimuth `0`. -/
noncomputable def chartPoint (c : SpeedOfLight) (t : Time) (r₀ θ₀ : ℝ) : SpaceTime 3 :=
  ⟨Sum.elim (fun _ => (c : ℝ) * t.val) ![r₀, θ₀, 0]⟩

@[simp]
lemma time_chartPoint (c : SpeedOfLight) (t : Time) (r₀ θ₀ : ℝ) :
    time (chartPoint c t r₀ θ₀) = (c : ℝ) * t.val := by
  simp [chartPoint, time]

@[simp]
lemma radius_chartPoint (c : SpeedOfLight) (t : Time) (r₀ θ₀ : ℝ) :
    radius (chartPoint c t r₀ θ₀) = r₀ := by
  simp [chartPoint, radius]

@[simp]
lemma polar_chartPoint (c : SpeedOfLight) (t : Time) (r₀ θ₀ : ℝ) :
    polar (chartPoint c t r₀ θ₀) = θ₀ := by
  simp [chartPoint, polar]

/-- Spatial diagonal entries `(a²/(1 - k r²), a² r², a² r² sin²θ)` of the covariant metric. -/
noncomputable def spatialDiag (S : FLRWSpacetime) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(S.a (time x)) ^ 2 / (1 - S.k * (radius x) ^ 2), (S.a (time x)) ^ 2 * (radius x) ^ 2,
    (S.a (time x)) ^ 2 * (radius x) ^ 2 * Real.sin (polar x) ^ 2]

/-- Spatial diagonal entries `((1 - k r²)/a², (a² r²)⁻¹, (a² r² sin²θ)⁻¹)` of the inverse
metric. -/
noncomputable def spatialDiagInv (S : FLRWSpacetime) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(1 - S.k * (radius x) ^ 2) / (S.a (time x)) ^ 2,
    ((S.a (time x)) ^ 2 * (radius x) ^ 2)⁻¹,
    ((S.a (time x)) ^ 2 * (radius x) ^ 2 * Real.sin (polar x) ^ 2)⁻¹]

/-- Covariant metric component `g_{μν}` of the comoving FLRW ansatz
`diag(-1, a²/(1 - k r²), a² r², a² r² sin²θ)`. -/
noncomputable def gComp (S : FLRWSpacetime) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then Sum.elim (fun _ => -1) (fun i => spatialDiag S x i) μ else 0

/-- Contravariant metric component `g^{μν}` of the inverse FLRW ansatz
`diag(-1, (1 - k r²)/a², (a² r²)⁻¹, (a² r² sin²θ)⁻¹)`. -/
noncomputable def ginvComp (S : FLRWSpacetime) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then Sum.elim (fun _ => -1) (fun i => spatialDiagInv S x i) μ else 0

/-- The regular chart of an FLRW metric: `a(t) ≠ 0`, `r ≠ 0`, `1 - k r² ≠ 0` and `sin θ ≠ 0`,
where both the metric and its inverse are defined and nondegenerate. -/
def regular (S : FLRWSpacetime) : Set (SpaceTime 3) :=
  {x | S.a (time x) ≠ 0 ∧ radius x ≠ 0 ∧ 1 - S.k * (radius x) ^ 2 ≠ 0 ∧
    Real.sin (polar x) ≠ 0}

@[simp]
lemma gComp_tt (S : FLRWSpacetime) (x : SpaceTime 3) (i : Fin 1) :
    gComp S x (Sum.inl i) (Sum.inl i) = -1 := by
  simp [gComp]

@[simp]
lemma gComp_rr (S : FLRWSpacetime) (x : SpaceTime 3) :
    gComp S x (Sum.inr 0) (Sum.inr 0) =
      (S.a (time x)) ^ 2 / (1 - S.k * (radius x) ^ 2) := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_thetatheta (S : FLRWSpacetime) (x : SpaceTime 3) :
    gComp S x (Sum.inr 1) (Sum.inr 1) = (S.a (time x)) ^ 2 * (radius x) ^ 2 := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_phiphi (S : FLRWSpacetime) (x : SpaceTime 3) :
    gComp S x (Sum.inr 2) (Sum.inr 2) =
      (S.a (time x)) ^ 2 * (radius x) ^ 2 * Real.sin (polar x) ^ 2 := by
  simp [gComp, spatialDiag]

@[simp]
lemma ginvComp_tt (S : FLRWSpacetime) (x : SpaceTime 3) (i : Fin 1) :
    ginvComp S x (Sum.inl i) (Sum.inl i) = -1 := by
  simp [ginvComp]

@[simp]
lemma ginvComp_rr (S : FLRWSpacetime) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 0) (Sum.inr 0) =
      (1 - S.k * (radius x) ^ 2) / (S.a (time x)) ^ 2 := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_thetatheta (S : FLRWSpacetime) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 1) (Sum.inr 1) = ((S.a (time x)) ^ 2 * (radius x) ^ 2)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : FLRWSpacetime) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 2) (Sum.inr 2) =
      ((S.a (time x)) ^ 2 * (radius x) ^ 2 * Real.sin (polar x) ^ 2)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

/-- Off-diagonal covariant components of the FLRW metric vanish. -/
@[simp]
lemma gComp_off (S : FLRWSpacetime) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3} (h : μ ≠ ν) :
    gComp S x μ ν = 0 := by
  simp [gComp, h]

/-- Off-diagonal contravariant components of the FLRW inverse metric vanish. -/
@[simp]
lemma ginvComp_off (S : FLRWSpacetime) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3} (h : μ ≠ ν) :
    ginvComp S x μ ν = 0 := by
  simp [ginvComp, h]

/-- The FLRW metric components are symmetric, `g_{μν} = g_{νμ}`. -/
lemma gComp_symm (S : FLRWSpacetime) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    gComp S x μ ν = gComp S x ν μ := by
  by_cases h : μ = ν
  · rw [h]
  · rw [gComp_off S x h, gComp_off S x (Ne.symm h)]

/-- On the regular chart the FLRW metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_gComp_mul_ginvComp (S : FLRWSpacetime) (x : SpaceTime 3)
    (hx : x ∈ regular S) (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, gComp S x μ ρ * ginvComp S x ρ ν) = if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    have hif : (if μ = μ then (1 : ℝ) else 0) = 1 := by simp
    rw [hif, Finset.sum_eq_single μ]
    · rcases μ with i | i
      · simp only [gComp_tt, ginvComp_tt]
        norm_num
      · fin_cases i
        · show gComp S x (Sum.inr 0) (Sum.inr 0) * ginvComp S x (Sum.inr 0) (Sum.inr 0) = 1
          rw [gComp_rr, ginvComp_rr]
          field_simp [hx.1, hx.2.2.1]
        · show gComp S x (Sum.inr 1) (Sum.inr 1) * ginvComp S x (Sum.inr 1) (Sum.inr 1) = 1
          rw [gComp_thetatheta, ginvComp_thetatheta]
          field_simp [hx.1, hx.2.1]
        · show gComp S x (Sum.inr 2) (Sum.inr 2) * ginvComp S x (Sum.inr 2) (Sum.inr 2) = 1
          rw [gComp_phiphi, ginvComp_phiphi]
          field_simp [hx.1, hx.2.1, hx.2.2.2]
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

/-- The comoving FLRW metric as a `CoordinateMetric 3` on its regular chart. -/
noncomputable def toCoordinateMetric (S : FLRWSpacetime) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (gComp S) (ginvComp S) (regular S)
    (fun x μ ν => gComp_symm S x μ ν) (fun x hx μ ν => sum_gComp_mul_ginvComp S x hx μ ν)

/-- The regular chart of the packaged coordinate metric is `regular S`. -/
@[simp]
lemma toCoordinateMetric_domain (S : FLRWSpacetime) :
    (toCoordinateMetric S).domain = regular S := rfl

/-- The covariant components of the packaged coordinate metric are `gComp S`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : FLRWSpacetime) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).gComp x μ ν = gComp S x μ ν :=
  CoordinateMetric.ofComponents_gComp x μ ν

/-- The contravariant components of the packaged coordinate metric are `ginvComp S`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : FLRWSpacetime) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).ginvComp x μ ν = ginvComp S x μ ν :=
  CoordinateMetric.ofComponents_ginvComp x μ ν

/-!

## C. Chart points and coordinate calculus

The chart point constructor collects the coordinate data of a point, and the chain rules and
differentiability lemmas below support the metric and connection computations in later files.

-/

/-- The time coordinate is continuous. -/
lemma continuous_time : Continuous (fun y : SpaceTime 3 => time y) := by
  have h : (fun y : SpaceTime 3 => time y) = fun y => y (Sum.inl 0) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inl 0)).continuous

/-- The radius is continuous. -/
lemma continuous_radius : Continuous (fun y : SpaceTime 3 => radius y) := by
  have h : (fun y : SpaceTime 3 => radius y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 0)).continuous

/-- The polar angle is continuous. -/
lemma continuous_polar : Continuous (fun y : SpaceTime 3 => polar y) := by
  have h : (fun y : SpaceTime 3 => polar y) = fun y => y (Sum.inr 1) := rfl
  rw [h]
  exact (Lorentz.Vector.coordCLM (Sum.inr 1)).continuous

/-- The radial coordinate `r` varies only in its own slot. -/
lemma radius_deriv (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => radius y) x = if μ = Sum.inr 0 then 1 else 0 := by
  have h : (fun y : SpaceTime 3 => radius y) = fun y => y (Sum.inr 0) := rfl
  rw [h]
  exact SpaceTime.deriv_coord_apply μ (Sum.inr 0) x

/-- The radius is differentiable everywhere. -/
lemma differentiableAt_radius (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => radius y) x :=
  Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x

/-- The time coordinate `t` varies only in its own slot. -/
lemma time_deriv (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => time y) x = if μ = Sum.inl 0 then 1 else 0 := by
  have h : (fun y : SpaceTime 3 => time y) = fun y => y (Sum.inl 0) := rfl
  rw [h]
  exact SpaceTime.deriv_coord_apply μ (Sum.inl 0) x

/-- Chain rule for a profile of the time coordinate: `∂_μ (ψ ∘ t) = ψ'(t) δ_{μt}`. -/
lemma deriv_comp_time_at (ψ : ℝ → ℝ) (ψ' : ℝ) (x : SpaceTime 3)
    (hψ : HasDerivAt ψ ψ' (time x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => ψ (time y)) x = ψ' * (if μ = Sum.inl 0 then 1 else 0) := by
  have h : (fun y : SpaceTime 3 => ψ (time y)) = fun y => ψ (y (Sum.inl 0)) := rfl
  rw [h]
  simpa using SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inl 0) hψ

/-- Chain rule for a profile of the radius: `∂_μ (ψ ∘ r) = ψ'(r) δ_{μr}`. -/
lemma deriv_comp_radius_at (ψ : ℝ → ℝ) (ψ' : ℝ) (x : SpaceTime 3)
    (hψ : HasDerivAt ψ ψ' (radius x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => ψ (radius y)) x = ψ' * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : (fun y : SpaceTime 3 => ψ (radius y)) = fun y => ψ (y (Sum.inr 0)) := rfl
  rw [h]
  simpa using SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 0) hψ

/-- Chain rule for a profile of the polar angle: `∂_μ (ψ ∘ θ) = ψ'(θ) δ_{μθ}`. -/
lemma deriv_comp_polar_at (ψ : ℝ → ℝ) (ψ' : ℝ) (x : SpaceTime 3)
    (hψ : HasDerivAt ψ ψ' (polar x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => ψ (polar y)) x = ψ' * (if μ = Sum.inr 1 then 1 else 0) := by
  have h : (fun y : SpaceTime 3 => ψ (polar y)) = fun y => ψ (y (Sum.inr 1)) := rfl
  rw [h]
  simpa using SpaceTime.deriv_comp_coord_of_hasDerivAt μ (Sum.inr 1) hψ

/-- The time coordinate is differentiable everywhere. -/
lemma differentiableAt_time (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => time y) x :=
  Lorentz.Vector.coord_differentiableAt (Sum.inl 0) x

/-- The squared radius `r²` is differentiable everywhere. -/
lemma differentiableAt_radius_sq (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => radius y ^ 2) x :=
  (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).pow 2

/-- The squared sine of the polar angle is differentiable everywhere. -/
lemma differentiableAt_sin_polar_sq (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => Real.sin (polar y) ^ 2) x :=
  (Real.differentiableAt_sin.comp x (Lorentz.Vector.coord_differentiableAt (Sum.inr 1) x)).pow 2

/-- The factor `1 - k r²` is differentiable everywhere. -/
lemma differentiableAt_one_sub_k_radius_sq (S : FLRWSpacetime) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => 1 - S.k * radius y ^ 2) x :=
  (differentiableAt_const (1 : ℝ)).sub ((differentiableAt_radius_sq x).const_mul S.k)

/-- The scale factor read through the time coordinate is differentiable at a differentiability
point of `a`. -/
lemma differentiableAt_a_comp (S : FLRWSpacetime) (x : SpaceTime 3)
    (ha : DifferentiableAt ℝ S.a (time x)) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => S.a (time y)) x :=
  ha.comp x (differentiableAt_time x)

/-- The squared scale factor read through the time coordinate is differentiable at a
differentiability point of `a`. -/
lemma differentiableAt_a_sq_comp (S : FLRWSpacetime) (x : SpaceTime 3)
    (ha : DifferentiableAt ℝ S.a (time x)) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => S.a (time y) ^ 2) x :=
  (differentiableAt_a_comp S x ha).pow 2

/-- The derivative of `a ∘ t` is `a'(t)` in the time slot. -/
lemma deriv_a (S : FLRWSpacetime) (x : SpaceTime 3) (ha : DifferentiableAt ℝ S.a (time x))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.a (time y)) x = deriv S.a (time x) * (if μ = Sum.inl 0 then 1 else 0) :=
  deriv_comp_time_at S.a (deriv S.a (time x)) x ha.hasDerivAt μ

/-- The derivative of `(a ∘ t)²` is `2 a a'` in the time slot. -/
lemma deriv_a_sq (S : FLRWSpacetime) (x : SpaceTime 3) (ha : DifferentiableAt ℝ S.a (time x))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.a (time y) ^ 2) x =
      (2 * S.a (time x) * deriv S.a (time x)) * (if μ = Sum.inl 0 then 1 else 0) := by
  have hψ : HasDerivAt (fun s : ℝ => S.a s ^ 2) (2 * S.a (time x) * deriv S.a (time x))
      (time x) := by
    convert ha.hasDerivAt.pow 2 using 1
    ring
  exact deriv_comp_time_at (fun s : ℝ => S.a s ^ 2) _ x hψ μ

/-- The derivative of `r²` is `2 r` in the radial slot. -/
lemma deriv_radius_sq (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => radius y ^ 2) x = (2 * radius x) * (if μ = Sum.inr 0 then 1 else 0) :=
  deriv_comp_radius_at (fun s : ℝ => s ^ 2) (2 * radius x) x
    (by simpa using hasDerivAt_pow 2 (radius x)) μ

/-- The derivative of `1 - k r²` is `-2 k r` in the radial slot. -/
lemma deriv_one_sub_k_radius_sq (S : FLRWSpacetime) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => 1 - S.k * radius y ^ 2) x =
      (-2 * S.k * radius x) * (if μ = Sum.inr 0 then 1 else 0) :=
  deriv_comp_radius_at (fun s : ℝ => 1 - S.k * s ^ 2) (-2 * S.k * radius x) x
    (by
      convert (hasDerivAt_const (radius x) 1).sub
        ((hasDerivAt_pow 2 (radius x)).const_mul S.k) using 1
      ring) μ

/-- The derivative of `sin²θ` is `2 sin θ cos θ` in the polar slot. -/
lemma deriv_sin_polar_sq (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => Real.sin (polar y) ^ 2) x =
      (2 * Real.sin (polar x) * Real.cos (polar x)) * (if μ = Sum.inr 1 then 1 else 0) :=
  deriv_comp_polar_at (fun s : ℝ => Real.sin s ^ 2)
    (2 * Real.sin (polar x) * Real.cos (polar x)) x
    (by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * Real.sin (polar x)) (Real.sin (polar x)) := by
        simpa using hasDerivAt_pow 2 (Real.sin (polar x))
      exact hsq.comp (polar x) (Real.hasDerivAt_sin (polar x))) μ

/-- The derivative of `r² sin²θ` is `2 r sin²θ` radially and `2 r² sin θ cos θ` polarly. -/
lemma deriv_radius_sq_sin_polar_sq (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => radius y ^ 2 * Real.sin (polar y) ^ 2) x =
      (2 * radius x * Real.sin (polar x) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) +
        (radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x))) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_mul_apply μ (f := fun y => radius y ^ 2)
    (g := fun y => Real.sin (polar y) ^ 2) (differentiableAt_radius_sq x)
    (differentiableAt_sin_polar_sq x)]
  rw [deriv_radius_sq, deriv_sin_polar_sq]
  ring

end FLRWSpacetime

end Cosmology.FLRW
