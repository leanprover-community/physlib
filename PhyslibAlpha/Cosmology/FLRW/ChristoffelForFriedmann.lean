/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibAlpha.Cosmology.FLRW.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!

# FLRW Christoffel symbols

Closed-form Levi-Civita Christoffel symbols of the comoving FLRW metric and their agreement with
the Levi-Civita connection of the coordinate metric.

## i. Overview

The Levi-Civita Christoffel symbols of a coordinate metric are built from the partial derivatives
`∂_μ g_{ab}` of its covariant components. For the comoving FLRW chart `(t, r, θ, φ)` the scale
factor enters only through the time coordinate and the metric is diagonal, so every symbol is a
closed-form expression in `a(t)`, `a'(t)`, `k`, `r` and `θ`.

1. Section A records the partial-derivative table `∂_μ g_{ab}` of the covariant components,
   reduced to the chain rule for profiles of the time, radial and polar coordinates.
2. Section B defines the closed-form table `FLRWSpacetime.christoffel`.
3. Section C proves that the Levi-Civita connection of `toCoordinateMetric S` reproduces that
   table, index by index, and that the two agree in a neighborhood of a regular chart point.
4. Section D differentiates the closed-form table itself, and section E feeds it to
   `riemannOfConnectionComp` to obtain the coordinate Riemann tensor.

## ii. Key results

- `FLRWSpacetime.deriv_gComp` : the partial-derivative table `∂_μ g_{ab}` of the FLRW metric.
- `FLRWSpacetime.christoffel` : closed-form Christoffel symbols `Γ^m_{ij}`.
- `FLRWSpacetime.christoffel_eq` : the connection of `toCoordinateMetric S` equals the table.
- `FLRWSpacetime.eventually_christoffel_eq` : the same identity in a neighborhood.
- `FLRWSpacetime.deriv_a_mul_deriv_a_div_one_sub_k_radius_sq` and its siblings : the partial
  derivatives `∂_μ Γ^m_{ij}` of the closed form.
- `FLRWSpacetime.riemannComp_eq_riemannOfConnectionComp` : the coordinate Riemann tensor from the
  closed-form connection and its partial derivatives.

## iii. Table of contents

- A. Partial derivatives of the metric components
- B. Closed-form Christoffel symbols
- C. Agreement with the coordinate metric connection
- D. Partial derivatives of the closed-form connection
- E. The coordinate Riemann tensor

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

namespace FLRWSpacetime

/-!

## A. Partial derivatives of the metric components

Every component depends on the chart only through the time coordinate `t`, the radius `r` and the
polar angle `θ`, so each partial derivative `∂_μ g_{ab}` is a multiple of the Kronecker deltas
`δ_{μt}`, `δ_{μr}` and `δ_{μθ}`. The coordinate derivative API is in `Basic.lean`; here the metric
profile derivatives follow from it together with the product and inverse rules
`SpaceTime.deriv_mul_at` and `SpaceTime.deriv_inv_at`.

-/

/-- Off-diagonal metric components are identically zero, so their derivatives vanish. -/
lemma deriv_gComp_off (S : FLRWSpacetime) (x : SpaceTime 3)
    {a b : Fin 1 ⊕ Fin 3} (h : a ≠ b) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y a b) x = 0 := by
  have hfun : (fun y : SpaceTime 3 => gComp S y a b) = fun _ => 0 := by
    funext y
    exact gComp_off S y h
  rw [hfun]
  exact SpaceTime.deriv_const_at μ 0 x

/-- The `tt` component `-1` is constant, so its derivatives vanish. -/
lemma deriv_gComp_tt (S : FLRWSpacetime) (x : SpaceTime 3) (i : Fin 1) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y (Sum.inl i) (Sum.inl i)) x = 0 := by
  have hfun : (fun y : SpaceTime 3 => gComp S y (Sum.inl i) (Sum.inl i)) = fun _ => -1 := by
    funext y
    exact gComp_tt S y i
  rw [hfun]
  exact SpaceTime.deriv_const_at μ (-1) x

/-- The `rr` component `a²/(1 - k r²)` has time derivative `2 a a'/(1 - k r²)` and radial
derivative `a² (2 k r)/(1 - k r²)²`. -/
lemma deriv_gComp_rr (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha : DifferentiableAt ℝ S.a (time x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y (Sum.inr 0) (Sum.inr 0)) x =
      (2 * S.a (time x) * deriv S.a (time x) / (1 - S.k * radius x ^ 2)) *
          (if μ = Sum.inl 0 then 1 else 0) +
        (S.a (time x) ^ 2 * (2 * S.k * radius x) / (1 - S.k * radius x ^ 2) ^ 2) *
          (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => gComp S y (Sum.inr 0) (Sum.inr 0))
      = fun y => S.a (time y) ^ 2 * (1 - S.k * radius y ^ 2)⁻¹ := by
    funext y
    rw [gComp_rr, div_eq_mul_inv]
  rw [hfun]
  rw [SpaceTime.deriv_mul_at μ (f := fun y => S.a (time y) ^ 2)
    (g := fun y => (1 - S.k * radius y ^ 2)⁻¹) (differentiableAt_a_sq_comp S x ha)
    ((differentiableAt_one_sub_k_radius_sq S x).inv hx.2.2.1)]
  rw [deriv_a_sq S x ha,
    SpaceTime.deriv_inv_at μ (differentiableAt_one_sub_k_radius_sq S x) hx.2.2.1,
    deriv_one_sub_k_radius_sq S x]
  field_simp [hx.2.2.1]

/-- The `θθ` component `a² r²` has time derivative `2 a a' r²` and radial derivative `2 a² r`. -/
lemma deriv_gComp_thetatheta (S : FLRWSpacetime) (x : SpaceTime 3)
    (ha : DifferentiableAt ℝ S.a (time x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y (Sum.inr 1) (Sum.inr 1)) x =
      (2 * S.a (time x) * deriv S.a (time x) * radius x ^ 2) *
          (if μ = Sum.inl 0 then 1 else 0) +
        (S.a (time x) ^ 2 * (2 * radius x)) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => gComp S y (Sum.inr 1) (Sum.inr 1))
      = fun y => S.a (time y) ^ 2 * radius y ^ 2 := by
    funext y
    exact gComp_thetatheta S y
  rw [hfun]
  rw [SpaceTime.deriv_mul_at μ (f := fun y => S.a (time y) ^ 2) (g := fun y => radius y ^ 2)
    (differentiableAt_a_sq_comp S x ha) (differentiableAt_radius_sq x)]
  rw [deriv_a_sq S x ha, deriv_radius_sq x]
  ring

/-- The `φφ` component `a² r² sin²θ` has time derivative `2 a a' r² sin²θ`, radial derivative
`2 a² r sin²θ` and polar derivative `2 a² r² sin θ cos θ`. -/
lemma deriv_gComp_phiphi (S : FLRWSpacetime) (x : SpaceTime 3)
    (ha : DifferentiableAt ℝ S.a (time x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y (Sum.inr 2) (Sum.inr 2)) x =
      (2 * S.a (time x) * deriv S.a (time x) * radius x ^ 2 * Real.sin (polar x) ^ 2) *
          (if μ = Sum.inl 0 then 1 else 0) +
        (S.a (time x) ^ 2 * (2 * radius x * Real.sin (polar x) ^ 2)) *
          (if μ = Sum.inr 0 then 1 else 0) +
        (S.a (time x) ^ 2 * radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x))) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => gComp S y (Sum.inr 2) (Sum.inr 2))
      = fun y => S.a (time y) ^ 2 * (radius y ^ 2 * Real.sin (polar y) ^ 2) := by
    funext y
    rw [gComp_phiphi]
    ring
  rw [hfun]
  rw [SpaceTime.deriv_mul_at μ (f := fun y => S.a (time y) ^ 2)
    (g := fun y => radius y ^ 2 * Real.sin (polar y) ^ 2) (differentiableAt_a_sq_comp S x ha)
    ((differentiableAt_radius_sq x).mul (differentiableAt_sin_polar_sq x))]
  rw [deriv_a_sq S x ha, deriv_radius_sq_sin_polar_sq x]
  ring

/-- The complete partial-derivative table `∂_μ g_{ab}` of the covariant FLRW components. -/
lemma deriv_gComp (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha : DifferentiableAt ℝ S.a (time x)) (c d μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => gComp S y c d) x =
      (if c = Sum.inr 0 ∧ d = Sum.inr 0 then
          (2 * S.a (time x) * deriv S.a (time x) / (1 - S.k * radius x ^ 2)) *
              (if μ = Sum.inl 0 then 1 else 0) +
            (S.a (time x) ^ 2 * (2 * S.k * radius x) / (1 - S.k * radius x ^ 2) ^ 2) *
              (if μ = Sum.inr 0 then 1 else 0)
        else if c = Sum.inr 1 ∧ d = Sum.inr 1 then
          (2 * S.a (time x) * deriv S.a (time x) * radius x ^ 2) *
              (if μ = Sum.inl 0 then 1 else 0) +
            (S.a (time x) ^ 2 * (2 * radius x)) * (if μ = Sum.inr 0 then 1 else 0)
        else if c = Sum.inr 2 ∧ d = Sum.inr 2 then
          (2 * S.a (time x) * deriv S.a (time x) * radius x ^ 2 * Real.sin (polar x) ^ 2) *
              (if μ = Sum.inl 0 then 1 else 0) +
            (S.a (time x) ^ 2 * (2 * radius x * Real.sin (polar x) ^ 2)) *
              (if μ = Sum.inr 0 then 1 else 0) +
            (S.a (time x) ^ 2 * radius x ^ 2 * (2 * Real.sin (polar x) * Real.cos (polar x))) *
              (if μ = Sum.inr 1 then 1 else 0)
        else 0) := by
  rcases c with c0 | c'
  · rcases d with d0 | d'
    · fin_cases c0
      fin_cases d0
      exact deriv_gComp_tt S x 0 μ
    · have h : ∂_ μ (fun y => gComp S y (Sum.inl c0) (Sum.inr d')) x = 0 :=
        deriv_gComp_off S x (by simp) μ
      rw [h]
      simp
  · rcases d with d0 | d'
    · have h : ∂_ μ (fun y => gComp S y (Sum.inr c') (Sum.inl d0)) x = 0 :=
        deriv_gComp_off S x (by simp) μ
      rw [h]
      simp
    · by_cases hc : c' = d'
      · subst hc
        fin_cases c'
        · simpa using deriv_gComp_rr S x hx ha μ
        · simpa using deriv_gComp_thetatheta S x ha μ
        · simpa using deriv_gComp_phiphi S x ha μ
      · have h : ∂_ μ (fun y => gComp S y (Sum.inr c') (Sum.inr d')) x = 0 :=
          deriv_gComp_off S x (by simpa using hc) μ
        have h1 : ¬ ((c' = 0 ∧ d' = 0) : Prop) := fun hcon => hc (hcon.1.trans hcon.2.symm)
        have h2 : ¬ ((c' = 1 ∧ d' = 1) : Prop) := fun hcon => hc (hcon.1.trans hcon.2.symm)
        have h3 : ¬ ((c' = 2 ∧ d' = 2) : Prop) := fun hcon => hc (hcon.1.trans hcon.2.symm)
        rw [h]
        simp [h1, h2, h3]

/-!

## B. Closed-form Christoffel symbols

The connection components, evaluated from the diagonal reduction of the Christoffel formula.

-/

/-- Closed-form Levi-Civita Christoffel symbols `Γ^m_{ij}` of the comoving FLRW spacetime in the
coordinates `(t, r, θ, φ)`. -/
noncomputable def christoffel (S : FLRWSpacetime) (x : SpaceTime 3) (m i j : Fin 1 ⊕ Fin 3) :
    ℝ :=
  if m = Sum.inl 0 then
    (if i = Sum.inr 0 ∧ j = Sum.inr 0 then
       S.a (time x) * deriv S.a (time x) / (1 - S.k * (radius x) ^ 2)
     else if i = Sum.inr 1 ∧ j = Sum.inr 1 then
       S.a (time x) * deriv S.a (time x) * (radius x) ^ 2
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       S.a (time x) * deriv S.a (time x) * (radius x) ^ 2 * Real.sin (polar x) ^ 2
     else 0)
  else if m = Sum.inr 0 then
    (if (i = Sum.inl 0 ∧ j = Sum.inr 0) ∨ (i = Sum.inr 0 ∧ j = Sum.inl 0) then
       deriv S.a (time x) / S.a (time x)
     else if i = Sum.inr 0 ∧ j = Sum.inr 0 then S.k * radius x / (1 - S.k * (radius x) ^ 2)
     else if i = Sum.inr 1 ∧ j = Sum.inr 1 then -(radius x * (1 - S.k * (radius x) ^ 2))
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then
       -(radius x * (1 - S.k * (radius x) ^ 2) * Real.sin (polar x) ^ 2)
     else 0)
  else if m = Sum.inr 1 then
    (if (i = Sum.inl 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inl 0) then
       deriv S.a (time x) / S.a (time x)
     else if (i = Sum.inr 0 ∧ j = Sum.inr 1) ∨ (i = Sum.inr 1 ∧ j = Sum.inr 0) then 1 / radius x
     else if i = Sum.inr 2 ∧ j = Sum.inr 2 then -(Real.sin (polar x) * Real.cos (polar x))
     else 0)
  else
    (if (i = Sum.inl 0 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inl 0) then
       deriv S.a (time x) / S.a (time x)
     else if (i = Sum.inr 0 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 0) then 1 / radius x
     else if (i = Sum.inr 1 ∧ j = Sum.inr 2) ∨ (i = Sum.inr 2 ∧ j = Sum.inr 1) then
       Real.cos (polar x) / Real.sin (polar x)
     else 0)

/-!

## C. Agreement with the coordinate metric connection

On the regular chart the diagonal inverse metric reduces the Christoffel sum to the single term
`l = m`, and the component derivatives of section A evaluate that term to the closed form.

-/

/-- Time components (`m = t`) of the FLRW Christoffel comparison. -/
private lemma christoffel_eq_m0 (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha : DifferentiableAt ℝ S.a (time x)) (i j : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).christoffel x (Sum.inl 0) i j = S.christoffel x (Sum.inl 0) i j := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inl 0) i j fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_tt,
    deriv_gComp S x hx ha]
  rcases i with i0 | i' <;> rcases j with j0 | j'
  · fin_cases i0; fin_cases j0; simp [christoffel]
  · fin_cases i0; fin_cases j' <;> simp [christoffel]
  · fin_cases i' <;> (fin_cases j0; simp [christoffel])
  · fin_cases i' <;> fin_cases j' <;> simp [christoffel]
    all_goals field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- Radial components (`m = r`) of the FLRW Christoffel comparison. -/
private lemma christoffel_eq_m1 (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha : DifferentiableAt ℝ S.a (time x)) (i j : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).christoffel x (Sum.inr 0) i j = S.christoffel x (Sum.inr 0) i j := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 0) i j fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_rr,
    deriv_gComp S x hx ha]
  rcases i with i0 | i' <;> rcases j with j0 | j'
  · fin_cases i0; fin_cases j0; simp [christoffel]
  · fin_cases i0; fin_cases j' <;> simp [christoffel]
    field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  · fin_cases i' <;> (fin_cases j0; simp [christoffel])
    field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  · fin_cases i' <;> fin_cases j' <;> simp [christoffel]
    all_goals field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- Polar components (`m = θ`) of the FLRW Christoffel comparison. -/
private lemma christoffel_eq_m2 (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha : DifferentiableAt ℝ S.a (time x)) (i j : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).christoffel x (Sum.inr 1) i j = S.christoffel x (Sum.inr 1) i j := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 1) i j fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_thetatheta,
    deriv_gComp S x hx ha]
  rcases i with i0 | i' <;> rcases j with j0 | j'
  · fin_cases i0; fin_cases j0; simp [christoffel]
  · fin_cases i0; fin_cases j' <;> simp [christoffel]
    field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  · fin_cases i' <;> (fin_cases j0; simp [christoffel])
    field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  · fin_cases i' <;> fin_cases j' <;> simp [christoffel]
    all_goals field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- Azimuthal components (`m = φ`) of the FLRW Christoffel comparison. -/
private lemma christoffel_eq_m3 (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha : DifferentiableAt ℝ S.a (time x)) (i j : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).christoffel x (Sum.inr 2) i j = S.christoffel x (Sum.inr 2) i j := by
  rw [CoordinateMetric.christoffel_diag _ x (Sum.inr 2) i j fun l hl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x (Ne.symm hl)]
  simp only [toCoordinateMetric_ginvComp, toCoordinateMetric_gComp, ginvComp_phiphi,
    deriv_gComp S x hx ha]
  rcases i with i0 | i' <;> rcases j with j0 | j'
  · fin_cases i0; fin_cases j0; simp [christoffel]
  · fin_cases i0; fin_cases j' <;> simp [christoffel]
    field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  · fin_cases i' <;> (fin_cases j0; simp [christoffel])
    field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  · fin_cases i' <;> fin_cases j' <;> simp [christoffel]
    all_goals field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- All Levi-Civita Christoffel symbols of the FLRW coordinate metric match
`FLRWSpacetime.christoffel`. -/
lemma christoffel_eq (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha : DifferentiableAt ℝ S.a (time x)) (m i j : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).christoffel x m i j = S.christoffel x m i j := by
  rcases m with m0 | m'
  · fin_cases m0
    exact christoffel_eq_m0 S x hx ha i j
  · fin_cases m'
    · exact christoffel_eq_m1 S x hx ha i j
    · exact christoffel_eq_m2 S x hx ha i j
    · exact christoffel_eq_m3 S x hx ha i j

/-- Neighborhood equality between the connection of the FLRW coordinate metric and the closed-form
`FLRWSpacetime.christoffel` around a regular chart point. -/
lemma eventually_christoffel_eq (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t) (m i j : Fin 1 ⊕ Fin 3) :
    (fun y => (toCoordinateMetric S).christoffel y m i j)
      =ᶠ[nhds x] fun y => S.christoffel y m i j := by
  have ha_cont : ContinuousAt S.a (time x) := ha_diff.self_of_nhds.continuousAt
  have ha' : ∀ᶠ y in nhds x, S.a (time y) ≠ 0 :=
    (continuous_time.continuousAt (x := x)).tendsto.eventually (ha_cont.eventually_ne hx.1)
  have hr' : ∀ᶠ y in nhds x, radius y ≠ 0 :=
    continuous_radius.continuousAt.eventually_ne hx.2.1
  have hkr' : ∀ᶠ y in nhds x, 1 - S.k * (radius y) ^ 2 ≠ 0 :=
    (continuous_const.sub (continuous_const.mul (continuous_radius.pow 2))).continuousAt
      |>.eventually_ne hx.2.2.1
  have hsin' : ∀ᶠ y in nhds x, Real.sin (polar y) ≠ 0 :=
    (continuous_polar.continuousAt (x := x)).tendsto.eventually
      (Real.continuous_sin.continuousAt.eventually_ne hx.2.2.2)
  have hdiff' : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.a (time y) :=
    continuous_time.continuousAt.tendsto.eventually ha_diff
  filter_upwards [ha', hr', hkr', hsin', hdiff'] with y hya hyr hykr hysin hydiff
  exact S.christoffel_eq y ⟨hya, hyr, hykr, hysin⟩ hydiff m i j


/-!

## D. Partial derivatives of the closed-form connection

Every connection component is a product of the profiles `a a'`, `a' / a`, `1 - k r²`, `r`, `1`,
`1 / r`, `sin θ cos θ` and `cos θ / sin θ`, so its partial derivatives are the profile derivatives
of section A multiplied by the Kronecker deltas of the differentiated slot.

-/

/-- Spacetime derivative of the product `a a'` of the scale factor and its derivative. -/
lemma deriv_a_mul_deriv_a (S : FLRWSpacetime) (x : SpaceTime 3)
    (ha1 : DifferentiableAt ℝ S.a (time x)) (ha2 : DifferentiableAt ℝ (deriv S.a) (time x))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.a (time y) * deriv S.a (time y)) x =
      ((deriv S.a (time x)) ^ 2 + S.a (time x) * deriv (deriv S.a) (time x)) *
        (if μ = Sum.inl 0 then 1 else 0) := by
  rw [SpaceTime.deriv_mul_at μ (f := fun y => S.a (time y)) (g := fun y => deriv S.a (time y))
    (differentiableAt_a_comp S x ha1) (ha2.comp x (differentiableAt_time x)),
    deriv_comp_time_at (fun s : ℝ => S.a s) (deriv S.a (time x)) x ha1.hasDerivAt,
    deriv_comp_time_at (deriv S.a) (deriv (deriv S.a) (time x)) x ha2.hasDerivAt]
  ring

/-- The product `a a'` read through the time coordinate is differentiable. -/
lemma differentiableAt_a_mul_deriv_a (S : FLRWSpacetime) (x : SpaceTime 3)
    (ha1 : DifferentiableAt ℝ S.a (time x)) (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => S.a (time y) * deriv S.a (time y)) x :=
  (differentiableAt_a_comp S x ha1).mul (ha2.comp x (differentiableAt_time x))

/-- Spacetime derivative of `a a'/(1 - k r²)`. -/
lemma deriv_a_mul_deriv_a_div_one_sub_k_radius_sq (S : FLRWSpacetime) (x : SpaceTime 3)
    (hx : x ∈ regular S) (ha1 : DifferentiableAt ℝ S.a (time x))
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.a (time y) * deriv S.a (time y) / (1 - S.k * radius y ^ 2)) x =
      (((deriv S.a (time x)) ^ 2 + S.a (time x) * deriv (deriv S.a) (time x)) /
          (1 - S.k * radius x ^ 2)) * (if μ = Sum.inl 0 then 1 else 0) +
        (S.a (time x) * deriv S.a (time x) * (2 * S.k * radius x) /
            (1 - S.k * radius x ^ 2) ^ 2) * (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_div_at μ (f := fun y => S.a (time y) * deriv S.a (time y))
    (g := fun y => 1 - S.k * radius y ^ 2) (differentiableAt_a_mul_deriv_a S x ha1 ha2)
    (differentiableAt_one_sub_k_radius_sq S x) hx.2.2.1,
    deriv_a_mul_deriv_a S x ha1 ha2, deriv_one_sub_k_radius_sq S x]
  field_simp [hx.2.2.1]
  ring

/-- Spacetime derivative of `a a' r²`. -/
lemma deriv_a_mul_deriv_a_mul_radius_sq (S : FLRWSpacetime) (x : SpaceTime 3)
    (ha1 : DifferentiableAt ℝ S.a (time x)) (ha2 : DifferentiableAt ℝ (deriv S.a) (time x))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.a (time y) * deriv S.a (time y) * radius y ^ 2) x =
      (((deriv S.a (time x)) ^ 2 + S.a (time x) * deriv (deriv S.a) (time x)) *
          radius x ^ 2) * (if μ = Sum.inl 0 then 1 else 0) +
        (S.a (time x) * deriv S.a (time x) * (2 * radius x)) *
          (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_mul_at μ (f := fun y => S.a (time y) * deriv S.a (time y))
    (g := fun y => radius y ^ 2) (differentiableAt_a_mul_deriv_a S x ha1 ha2)
    (differentiableAt_radius_sq x), deriv_a_mul_deriv_a S x ha1 ha2, deriv_radius_sq x]
  ring

/-- Spacetime derivative of `a a' r² sin²θ`. -/
lemma deriv_a_mul_deriv_a_mul_radius_sq_sin_sq (S : FLRWSpacetime) (x : SpaceTime 3)
    (ha1 : DifferentiableAt ℝ S.a (time x)) (ha2 : DifferentiableAt ℝ (deriv S.a) (time x))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y =>
        S.a (time y) * deriv S.a (time y) * radius y ^ 2 * Real.sin (polar y) ^ 2) x =
      (((deriv S.a (time x)) ^ 2 + S.a (time x) * deriv (deriv S.a) (time x)) * radius x ^ 2 *
            Real.sin (polar x) ^ 2) * (if μ = Sum.inl 0 then 1 else 0) +
        (S.a (time x) * deriv S.a (time x) * (2 * radius x) * Real.sin (polar x) ^ 2) *
            (if μ = Sum.inr 0 then 1 else 0) +
        (S.a (time x) * deriv S.a (time x) * radius x ^ 2 *
            (2 * Real.sin (polar x) * Real.cos (polar x))) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_mul_at μ
    (f := fun y => S.a (time y) * deriv S.a (time y) * radius y ^ 2)
    (g := fun y => Real.sin (polar y) ^ 2)
    ((differentiableAt_a_mul_deriv_a S x ha1 ha2).mul (differentiableAt_radius_sq x))
    (differentiableAt_sin_polar_sq x),
    deriv_a_mul_deriv_a_mul_radius_sq S x ha1 ha2, deriv_sin_polar_sq x]
  ring

/-- Spacetime derivative of the Hubble rate `a' / a`. -/
lemma deriv_deriv_a_div_a (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha1 : DifferentiableAt ℝ S.a (time x)) (ha2 : DifferentiableAt ℝ (deriv S.a) (time x))
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => deriv S.a (time y) / S.a (time y)) x =
      ((deriv (deriv S.a) (time x) * S.a (time x) - (deriv S.a (time x)) ^ 2) /
          (S.a (time x)) ^ 2) * (if μ = Sum.inl 0 then 1 else 0) := by
  rw [SpaceTime.deriv_div_at μ (f := fun y => deriv S.a (time y)) (g := fun y => S.a (time y))
    (ha2.comp x (differentiableAt_time x)) (differentiableAt_a_comp S x ha1) hx.1,
    deriv_comp_time_at (deriv S.a) (deriv (deriv S.a) (time x)) x ha2.hasDerivAt,
    deriv_comp_time_at (fun s : ℝ => S.a s) (deriv S.a (time x)) x ha1.hasDerivAt]
  field_simp [hx.1]

/-- Spacetime derivative of `k r/(1 - k r²)`. -/
lemma deriv_k_mul_radius_div_one_sub_k_radius_sq (S : FLRWSpacetime) (x : SpaceTime 3)
    (hx : x ∈ regular S) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => S.k * radius y / (1 - S.k * radius y ^ 2)) x =
      (S.k * (1 + S.k * radius x ^ 2) / (1 - S.k * radius x ^ 2) ^ 2) *
        (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_div_at μ (f := fun y => S.k * radius y)
    (g := fun y => 1 - S.k * radius y ^ 2) ((differentiableAt_radius x).const_mul S.k)
    (differentiableAt_one_sub_k_radius_sq S x) hx.2.2.1,
    SpaceTime.deriv_const_mul_at μ S.k (f := fun y => radius y) (differentiableAt_radius x),
    radius_deriv, deriv_one_sub_k_radius_sq S x]
  field_simp [hx.2.2.1]
  ring

/-- Spacetime derivative of `-(r (1 - k r²))`. -/
lemma deriv_neg_radius_mul_one_sub_k_radius_sq (S : FLRWSpacetime) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => -(radius y * (1 - S.k * radius y ^ 2))) x =
      (-(1 - 3 * S.k * radius x ^ 2)) * (if μ = Sum.inr 0 then 1 else 0) := by
  rw [SpaceTime.deriv_neg_at μ (f := fun y => radius y * (1 - S.k * radius y ^ 2)) x,
    SpaceTime.deriv_mul_at μ (f := fun y => radius y) (g := fun y => 1 - S.k * radius y ^ 2)
      (differentiableAt_radius x) (differentiableAt_one_sub_k_radius_sq S x), radius_deriv,
    deriv_one_sub_k_radius_sq S x]
  ring

/-- The profile `-(r (1 - k r²))` is differentiable. -/
lemma differentiableAt_neg_radius_mul_one_sub_k_radius_sq (S : FLRWSpacetime) (x : SpaceTime 3) :
    DifferentiableAt ℝ (fun y : SpaceTime 3 => -(radius y * (1 - S.k * radius y ^ 2))) x :=
  ((differentiableAt_radius x).mul (differentiableAt_one_sub_k_radius_sq S x)).neg

/-- Spacetime derivative of `-(r (1 - k r²) sin²θ)`. -/
lemma deriv_neg_radius_mul_one_sub_k_radius_sq_mul_sin_sq (S : FLRWSpacetime) (x : SpaceTime 3)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => -(radius y * (1 - S.k * radius y ^ 2) * Real.sin (polar y) ^ 2)) x =
      (-(1 - 3 * S.k * radius x ^ 2) * Real.sin (polar x) ^ 2) *
          (if μ = Sum.inr 0 then 1 else 0) +
        (-(radius x * (1 - S.k * radius x ^ 2)) *
            (2 * Real.sin (polar x) * Real.cos (polar x))) *
          (if μ = Sum.inr 1 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 =>
      -(radius y * (1 - S.k * radius y ^ 2) * Real.sin (polar y) ^ 2)) =
      fun y => -(radius y * (1 - S.k * radius y ^ 2)) * Real.sin (polar y) ^ 2 := by
    funext y
    ring
  rw [hfun, SpaceTime.deriv_mul_at μ
    (f := fun y => -(radius y * (1 - S.k * radius y ^ 2)))
    (g := fun y => Real.sin (polar y) ^ 2)
    (differentiableAt_neg_radius_mul_one_sub_k_radius_sq S x)
    (differentiableAt_sin_polar_sq x),
    deriv_neg_radius_mul_one_sub_k_radius_sq S x, deriv_sin_polar_sq x]
  ring

/-- Spacetime derivative of `1 / r`. -/
lemma deriv_one_div_radius (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => 1 / radius y) x =
      (-1 / radius x ^ 2) * (if μ = Sum.inr 0 then 1 else 0) := by
  have hfun : (fun y : SpaceTime 3 => 1 / radius y) = fun y => (radius y)⁻¹ := by
    funext y
    rw [one_div]
  rw [hfun, SpaceTime.deriv_inv_at μ (φ := fun y => radius y) (differentiableAt_radius x) hx.2.1,
    radius_deriv]
  field_simp [hx.2.1]

/-- Spacetime derivative of `-(sin θ cos θ)`. -/
lemma deriv_neg_sin_mul_cos (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => -(Real.sin (polar y) * Real.cos (polar y))) x =
      (Real.sin (polar x) ^ 2 - Real.cos (polar x) ^ 2) * (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_neg_at μ (f := fun y => Real.sin (polar y) * Real.cos (polar y)) x,
    SpaceTime.deriv_mul_at μ (f := fun y => Real.sin (polar y)) (g := fun y => Real.cos (polar y))
      (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x))
      (Real.differentiableAt_cos.comp x (differentiableAt_coord (Sum.inr 1) x)),
    deriv_comp_polar_at Real.sin (Real.cos (polar x)) x (Real.hasDerivAt_sin (polar x)),
    deriv_comp_polar_at Real.cos (-Real.sin (polar x)) x (Real.hasDerivAt_cos (polar x))]
  ring

/-- Spacetime derivative of `cos θ / sin θ`. -/
lemma deriv_cos_div_sin (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => Real.cos (polar y) / Real.sin (polar y)) x =
      (-1 / Real.sin (polar x) ^ 2) * (if μ = Sum.inr 1 then 1 else 0) := by
  rw [SpaceTime.deriv_div_at μ (f := fun y => Real.cos (polar y))
    (g := fun y => Real.sin (polar y))
    (Real.differentiableAt_cos.comp x (differentiableAt_coord (Sum.inr 1) x))
    (Real.differentiableAt_sin.comp x (differentiableAt_coord (Sum.inr 1) x)) hx.2.2.2,
    deriv_comp_polar_at Real.cos (-Real.sin (polar x)) x (Real.hasDerivAt_cos (polar x)),
    deriv_comp_polar_at Real.sin (Real.cos (polar x)) x (Real.hasDerivAt_sin (polar x))]
  have hsq : Real.sin (polar x) ^ 2 + Real.cos (polar x) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (polar x)
  field_simp [hx.2.2.2]
  linear_combination (-(if μ = Sum.inr 1 then 1 else 0)) * hsq

/-!

## E. The coordinate Riemann tensor

The coordinate Riemann components are the closed-form connection together with its partial
derivatives, so `riemannOfConnectionComp` reads the curvature off the table of section D.

-/

/-- The coordinate Riemann components of an FLRW spacetime in terms of the closed-form connection
and its partial derivatives. -/
lemma riemannComp_eq_riemannOfConnectionComp (S : FLRWSpacetime) (x : SpaceTime 3)
    (hx : x ∈ regular S) (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ρ σ μ ν : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).riemannComp x ρ σ μ ν =
      riemannOfConnectionComp (S.christoffel x)
        (fun α a b c => ∂_ α (fun y => S.christoffel y a b c) x) ρ σ μ ν := by
  refine CoordinateMetric.riemannComp_eq_riemannOfConnectionComp_of_eventuallyEq
    (C := toCoordinateMetric S) (G := fun y => S.christoffel y)
    (dΓ := fun α a b c => ∂_ α (fun y => S.christoffel y a b c) x) x ρ σ μ ν ?_ ?_ ?_ ?_ ?_
  · simpa using christoffel_eq S x hx ha_diff.self_of_nhds
  · exact eventually_christoffel_eq S x hx ha_diff ρ ν σ
  · exact eventually_christoffel_eq S x hx ha_diff ρ μ σ
  · rfl
  · rfl

end FLRWSpacetime

end Cosmology.FLRW
