/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Cosmology.FLRW.ChristoffelForFriedmann
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Ricci
public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# FLRW curvature in the coordinate chart

Ricci tensor, Ricci scalar and Einstein tensor of an FLRW spacetime, computed from the
closed-form connection of `PhyslibAlpha.Cosmology.FLRW.ChristoffelForFriedmann`.

## i. Overview

The FLRW metric is diagonal in the chart `(t, r, θ, φ)`, so its connection has eleven nonzero
components, and every one of them is a product of the profiles whose partial derivatives are
recorded in `PhyslibAlpha.Cosmology.FLRW.ChristoffelForFriedmann`. Contracting the resulting
coordinate Riemann components gives the diagonal Ricci tensor
`Ric_{tt} = -3 a''/a`, `Ric_{rr} = (a a'' + 2 a'² + 2 k)/(1 - k r²)` and its angular partners,
the scalar curvature `R = 6 (a''/a + (a'/a)² + k/a²)`, and the Einstein tensor
`G_{tt} = 3 ((a'/a)² + k/a²)` with `G_{ii} = -(2 a''/a + (a'/a)² + k/a²) g_{ii}`. Everything is
stated on the physical objects of the chart: the coordinate metric of `FLRWSpacetime` and the
`CoordinateMetric` curvature operators.

## ii. Key results

- `FLRWSpacetime.derivChristoffel` : the partial derivatives `∂_α Γ^m_{ij}` of the closed-form
  connection, as a function of the four indices.
- `FLRWSpacetime.riemannComp_eq` : the coordinate Riemann components in terms of the closed-form
  connection and `derivChristoffel`.
- `FLRWSpacetime.ricciComp_tt`, `FLRWSpacetime.ricciComp_rr`,
  `FLRWSpacetime.ricciComp_thetatheta`, `FLRWSpacetime.ricciComp_phiphi` : the diagonal
  components of the FLRW Ricci tensor.
- `FLRWSpacetime.ricciComp_offDiagonal` : vanishing of the off-diagonal Ricci components.
- `FLRWSpacetime.ricciScalar_eq` : the scalar curvature `R = 6 (a''/a + (a'/a)² + k/a²)`.
- `FLRWSpacetime.einsteinComp_eq` : the Einstein components `G_{ij}` of the FLRW metric.

## iii. Table of contents

- A. Riemann curvature
- B. Ricci tensor
- C. Scalar curvature
- D. Einstein tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 5 (Sec. 5.1). [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 8
  (https://arxiv.org/pdf/gr-qc/9712019#page=216). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity GeneralRelativity.CoordinateMetric

open SpaceTime

open scoped SpaceTime

namespace Cosmology

namespace FLRW

namespace FLRWSpacetime

/-!

## A. Riemann curvature

The coordinate Riemann components of the FLRW metric are those of the closed-form connection
together with the partial derivatives of its components, which is exactly what
`riemannOfConnectionComp` consumes.

-/

/-- Partial derivatives `∂_α Γ^m_{ij}` of the closed-form FLRW connection. -/
noncomputable def derivChristoffel (S : FLRWSpacetime) (x : SpaceTime 3)
    (α m i j : Fin 1 ⊕ Fin 3) : ℝ :=
  ∂_ α (fun y => S.christoffel y m i j) x

/-- The defining equation of `FLRWSpacetime.derivChristoffel`. -/
lemma derivChristoffel_def (S : FLRWSpacetime) (x : SpaceTime 3) (α m i j : Fin 1 ⊕ Fin 3) :
    S.derivChristoffel x α m i j = ∂_ α (fun y => S.christoffel y m i j) x := rfl

/-- The coordinate Riemann components of an FLRW spacetime are those of the closed-form connection
and its partial derivatives. -/
lemma riemannComp_eq (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t) (ρ σ μ ν : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).riemannComp x ρ σ μ ν =
      riemannOfConnectionComp (S.christoffel x)
        (fun α a b c => S.derivChristoffel x α a b c) ρ σ μ ν :=
  S.riemannComp_eq_riemannOfConnectionComp x hx ha_diff ρ σ μ ν


/-! `simp` writes some of the connection profiles through an inverse rather than a quotient, so
the radius inverse is recorded in that form as well.

-/

/-!

## B. Ricci tensor

Contracting the coordinate Riemann components with the diagonal FLRW metric gives the diagonal
Ricci components below.

-/

/-- Profile derivative of `1 / r`. -/
private lemma deriv_inv_radius (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (fun y => (radius y)⁻¹) x = (-1 / radius x ^ 2) * (if μ = Sum.inr 0 then 1 else 0) := by
  have h : (fun y : SpaceTime 3 => (radius y)⁻¹) = fun y => 1 / radius y := by
    funext y
    rw [one_div]
  rw [h, deriv_one_div_radius S x hx μ]

/-- The `tt` component of the FLRW Ricci tensor: `Ric_{tt} = -3 a''/a`. -/
lemma ricciComp_tt (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inl 0) (Sum.inl 0)
      = -3 * deriv (deriv S.a) (time x) / S.a (time x) := by
  have ha1 : DifferentiableAt ℝ S.a (time x) := ha_diff.self_of_nhds
  simp only [CoordinateMetric.ricciComp, S.riemannComp_eq x hx ha_diff,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, riemannOfConnectionComp]
  simp [derivChristoffel, christoffel]
  rw [deriv_deriv_a_div_a S x hx ha1 ha2 (Sum.inl 0)]
  simp only [Fin.isValue, ↓reduceIte, mul_one]
  field_simp [hx.1]
  ring

/-- The `rr` component of the FLRW Ricci tensor:
`Ric_{rr} = (a a'' + 2 a'² + 2 k)/(1 - k r²)`. -/
lemma ricciComp_rr (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 0) (Sum.inr 0)
      = (S.a (time x) * deriv (deriv S.a) (time x) + 2 * (deriv S.a (time x)) ^ 2 + 2 * S.k) /
          (1 - S.k * radius x ^ 2) := by
  have ha1 : DifferentiableAt ℝ S.a (time x) := ha_diff.self_of_nhds
  simp only [CoordinateMetric.ricciComp, S.riemannComp_eq x hx ha_diff,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, riemannOfConnectionComp]
  simp [derivChristoffel, christoffel]
  rw [deriv_a_mul_deriv_a_div_one_sub_k_radius_sq S x hx ha1 ha2 (Sum.inl 0),
    deriv_inv_radius S x hx (Sum.inr 0)]
  simp only [Fin.isValue, ↓reduceIte, mul_one, reduceCtorEq, mul_zero, add_zero]
  field_simp [hx.1, hx.2.1, hx.2.2.1]
  ring

/-- The `θθ` component of the FLRW Ricci tensor:
`Ric_{θθ} = (a a'' + 2 a'² + 2 k) r²`. -/
lemma ricciComp_thetatheta (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 1) (Sum.inr 1)
      = (S.a (time x) * deriv (deriv S.a) (time x) + 2 * (deriv S.a (time x)) ^ 2 + 2 * S.k)
          * radius x ^ 2 := by
  have ha1 : DifferentiableAt ℝ S.a (time x) := ha_diff.self_of_nhds
  simp only [CoordinateMetric.ricciComp, S.riemannComp_eq x hx ha_diff,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, riemannOfConnectionComp]
  simp [derivChristoffel, christoffel]
  rw [deriv_a_mul_deriv_a_mul_radius_sq S x ha1 ha2 (Sum.inl 0),
    deriv_neg_radius_mul_one_sub_k_radius_sq S x (Sum.inr 0),
    deriv_cos_div_sin S x hx (Sum.inr 1)]
  have hkr : 1 - radius x ^ 2 * S.k ≠ 0 := by
    rw [mul_comm]
    exact hx.2.2.1
  simp only [Fin.isValue, ↓reduceIte, mul_one, reduceCtorEq, mul_zero, add_zero, neg_sub]
  field_simp [hx.1, hx.2.1, hkr]
  field_simp [hx.2.2.2]
  nlinarith [Real.sin_sq_add_cos_sq (polar x)]

/-- The `φφ` component of the FLRW Ricci tensor:
`Ric_{φφ} = (a a'' + 2 a'² + 2 k) r² sin²θ`. -/
lemma ricciComp_phiphi (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    (toCoordinateMetric S).ricciComp x (Sum.inr 2) (Sum.inr 2)
      = (S.a (time x) * deriv (deriv S.a) (time x) + 2 * (deriv S.a (time x)) ^ 2 + 2 * S.k)
          * radius x ^ 2 * Real.sin (polar x) ^ 2 := by
  have ha1 : DifferentiableAt ℝ S.a (time x) := ha_diff.self_of_nhds
  simp only [CoordinateMetric.ricciComp, S.riemannComp_eq x hx ha_diff,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, riemannOfConnectionComp]
  simp [derivChristoffel, christoffel]
  rw [deriv_a_mul_deriv_a_mul_radius_sq_sin_sq S x ha1 ha2 (Sum.inl 0),
    deriv_neg_radius_mul_one_sub_k_radius_sq_mul_sin_sq S x (Sum.inr 0),
    deriv_neg_sin_mul_cos x (Sum.inr 1)]
  have hkr : 1 - radius x ^ 2 * S.k ≠ 0 := by
    rw [mul_comm]
    exact hx.2.2.1
  simp only [Fin.isValue, ↓reduceIte, mul_one, reduceCtorEq, mul_zero, add_zero, neg_sub, neg_mul,
    Sum.inr.injEq, zero_ne_one]
  field_simp [hx.1, hx.2.1, hkr]
  field_simp [hx.2.2.2]
  nlinarith [Real.sin_sq_add_cos_sq (polar x)]

/-- Off-diagonal components of the FLRW Ricci tensor vanish. -/
lemma ricciComp_offDiagonal (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) {i j : Fin 1 ⊕ Fin 3} (hij : i ≠ j) :
    (toCoordinateMetric S).ricciComp x i j = 0 := by
  have ha1 : DifferentiableAt ℝ S.a (time x) := ha_diff.self_of_nhds
  simp only [CoordinateMetric.ricciComp, S.riemannComp_eq x hx ha_diff,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, riemannOfConnectionComp]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals simp [derivChristoffel, christoffel,
    deriv_deriv_a_div_a S x hx ha1 ha2, deriv_k_mul_radius_div_one_sub_k_radius_sq S x hx,
    deriv_inv_radius S x hx, deriv_cos_div_sin S x hx]
  all_goals ring

/-!

## C. Scalar curvature

Contracting the Ricci tensor with the inverse metric gives the FLRW scalar curvature.

-/

/-- The FLRW scalar curvature: `R = 6 (a''/a + (a'/a)² + k/a²)`. -/
lemma ricciScalar_eq (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    (toCoordinateMetric S).ricciScalar x =
      6 * (deriv (deriv S.a) (time x) / S.a (time x)
        + (deriv S.a (time x) / S.a (time x)) ^ 2 + S.k / (S.a (time x)) ^ 2) := by
  rw [CoordinateMetric.ricciScalar_eq_diag _ x (fun k l hkl => by
    rw [toCoordinateMetric_ginvComp]
    exact ginvComp_off S x hkl)]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [toCoordinateMetric_ginvComp, ginvComp_tt, ginvComp_rr, ginvComp_thetatheta,
    ginvComp_phiphi]
  rw [ricciComp_tt S x hx ha_diff ha2, ricciComp_rr S x hx ha_diff ha2,
    ricciComp_thetatheta S x hx ha_diff ha2, ricciComp_phiphi S x hx ha_diff ha2]
  have hkr : 1 - radius x ^ 2 * S.k ≠ 0 := by
    rw [mul_comm]
    exact hx.2.2.1
  field_simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hkr]
  ring

/-!

## D. Einstein tensor

Subtracting half the scalar curvature times the metric from the Ricci tensor gives the FLRW
Einstein components.

-/

/-- The `tt` Einstein component of the FLRW metric: `G_{tt} = 3 ((a'/a)² + k/a²)`. -/
lemma einsteinComp_tt (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    (toCoordinateMetric S).einsteinComp x (Sum.inl 0) (Sum.inl 0)
      = 3 * ((deriv S.a (time x) / S.a (time x)) ^ 2 + S.k / (S.a (time x)) ^ 2) := by
  rw [CoordinateMetric.einsteinComp_def, S.ricciScalar_eq x hx ha_diff ha2,
    S.ricciComp_tt x hx ha_diff ha2, toCoordinateMetric_gComp, gComp_tt]
  field_simp [hx.1]
  ring

/-- Diagonal spatial Einstein components of the FLRW metric: for spatial `k`,
`G_{kk} = -(2 a''/a + (a'/a)² + k/a²) g_{kk}`. -/
private lemma einsteinComp_spatial_diag (S : FLRWSpacetime) (x : SpaceTime 3)
    (hx : x ∈ regular S) (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) (k : Fin 3) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr k) (Sum.inr k)
      = -(2 * (deriv (deriv S.a) (time x) / S.a (time x))
          + (deriv S.a (time x) / S.a (time x)) ^ 2 + S.k / (S.a (time x)) ^ 2)
        * gComp S x (Sum.inr k) (Sum.inr k) := by
  have hkr : 1 - radius x ^ 2 * S.k ≠ 0 := by
    rw [mul_comm]
    exact hx.2.2.1
  rw [CoordinateMetric.einsteinComp_def, S.ricciScalar_eq x hx ha_diff ha2,
    toCoordinateMetric_gComp]
  fin_cases k
  · simp only [Fin.reduceFinMk]
    rw [ricciComp_rr S x hx ha_diff ha2]
    have hgr : gComp S x (Sum.inr 0) (Sum.inr 0) =
        S.a (time x) ^ 2 / (1 - S.k * radius x ^ 2) := gComp_rr S x
    rw [hgr]
    field_simp [hx.1, hx.2.1, hx.2.2.1]
    ring
  · simp only [Fin.reduceFinMk]
    rw [ricciComp_thetatheta S x hx ha_diff ha2]
    have hgt : gComp S x (Sum.inr 1) (Sum.inr 1) = S.a (time x) ^ 2 * radius x ^ 2 :=
      gComp_thetatheta S x
    rw [hgt]
    field_simp [hx.1, hx.2.1, hkr]
    ring
  · simp only [Fin.reduceFinMk]
    rw [ricciComp_phiphi S x hx ha_diff ha2]
    have hgp : gComp S x (Sum.inr 2) (Sum.inr 2) =
        S.a (time x) ^ 2 * radius x ^ 2 * Real.sin (polar x) ^ 2 := gComp_phiphi S x
    rw [hgp]
    field_simp [hx.1, hx.2.1, hkr, hx.2.2.2]
    ring

/-- The Einstein components of the FLRW metric: `G_{tt} = 3 ((a'/a)² + k/a²)`, and for spatial
`i`, `G_{ii} = -(2 a''/a + (a'/a)² + k/a²) g_{ii}`, with off-diagonal components zero. -/
lemma einsteinComp_eq (S : FLRWSpacetime) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) (i j : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).einsteinComp x i j =
      if i = j then
        if i = Sum.inl 0 then
          3 * ((deriv S.a (time x) / S.a (time x)) ^ 2 + S.k / (S.a (time x)) ^ 2)
        else
          -(2 * (deriv (deriv S.a) (time x) / S.a (time x))
              + (deriv S.a (time x) / S.a (time x)) ^ 2 + S.k / (S.a (time x)) ^ 2)
            * gComp S x i j
      else 0 := by
  by_cases hij : i = j
  · subst hij
    rcases i with i0 | i'
    · have hi0 : i0 = 0 := Fin.eq_zero i0
      rw [hi0, einsteinComp_tt S x hx ha_diff ha2]
      simp only [ite_true]
    · rw [einsteinComp_spatial_diag S x hx ha_diff ha2 i']
      simp [Sum.inr_ne_inl]
  · rw [CoordinateMetric.einsteinComp_def, S.ricciScalar_eq x hx ha_diff ha2,
      toCoordinateMetric_gComp, S.ricciComp_offDiagonal x hx ha_diff ha2 hij,
      gComp_off S x hij]
    simp [hij]

end FLRWSpacetime

end FLRW

end Cosmology
