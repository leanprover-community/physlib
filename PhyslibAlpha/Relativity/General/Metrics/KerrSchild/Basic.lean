/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.MinkowskiMatrix
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
import Mathlib.Tactic.Ring

/-!

# Kerr–Schild metrics

A Kerr–Schild metric adds a rank-one null term to the flat Minkowski metric. With a null covector
`k` and a scalar profile `H`, the covariant components are the flat components plus `H k k`, and
the exact inverse is the flat inverse minus `H k^♯ k^♯`.

## i. Overview

A Kerr–Schild metric writes a curved metric as the flat Minkowski metric plus a rank-one term
built from a null covector and a scalar profile. The key algebraic point is that the inverse
metric keeps the same rank-one form with the opposite sign, because the null condition makes the
cubic term vanish. This avoids the rational-function inversion needed for rotating metrics such as
Kerr and Kerr–Newman in Boyer–Lindquist coordinates.

This module defines the deformation relative to `minkowskiMatrix` on `SpaceTime d` in component
form, proves that the proposed inverse is a genuine inverse on the domain, and packages the result
as a `CoordinateMetric`, whose fields `g` and `ginv` are the metric and inverse metric tensors.

In the formulas below, `x` is a spacetime point with components `x^μ`, `k_μ` are the components
of the covector `k`, `k^μ` are the components of `k` with the index raised by `minkowskiMatrix`,
`H` is the scalar profile, and `g_{μν}` and `g^{μν}` are the covariant and contravariant
components of the metric. The covector is raised with `minkowskiMatrix`, and it stays null for
both the flat and the deformed metric. The components use the geometric-unit convention of the
other metric charts, with the speed of light set to one.

## ii. Key results

- `KerrSchildMetric` : the profile `H`, the null covector `k`, the domain and the null condition.
- `KerrSchildMetric.gComp`, `KerrSchildMetric.ginvComp` : the covariant and contravariant
  tensor components.
- `KerrSchildMetric.sum_gComp_mul_ginvComp` : the exact inverse contraction on the domain.
- `KerrSchildMetric.toCoordinateMetric` : the Kerr–Schild metric tensor as a `CoordinateMetric d`.
- `KerrSchildMetric.null_raised_vector` : the raised covector is null for the deformed metric.
- `KerrSchildMetric.sum_gComp_mul_raised`, `KerrSchildMetric.sum_ginvComp_mul_k` : the null
  covector keeps its index position under the deformed metric and its inverse.
- `minkowski_quadratic_eq_time_sq_sub_spatial_sq` : the Minkowski quadratic form as time square
  minus spatial squares.

## iii. Table of contents

- A. The deformation and its components
- B. The inverse metric and the coordinate metric
- C. Null propagation
- D. The Minkowski quadratic form

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 11. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 33.
  [ref: mtw_1973_gravitation]
* T. Adamo and E. T. Newman, *The Kerr–Newman metric: A Review* (2014), Sec. 2, eq. (2.36)
  (https://arxiv.org/pdf/1410.6626#page=12). [ref: adamo_newman_2014_kerr_newman]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.KerrSchild

/-- A Kerr–Schild deformation of the flat metric on `SpaceTime d`: a scalar profile `H` and a
covector `k` that is null with respect to `minkowskiMatrix`. -/
structure KerrSchildMetric (d : ℕ) where
  /-- The scalar profile `H` of the deformation. -/
  H : SpaceTime d → ℝ
  /-- The covector `k_μ` whose rank-one product deforms the flat metric. -/
  k : SpaceTime d → Fin 1 ⊕ Fin d → ℝ
  /-- The chart on which the deformation is defined and the inverse formula holds. -/
  domain : Set (SpaceTime d)
  /-- The covector is null on the domain: its contraction with `minkowskiMatrix` vanishes. -/
  null : ∀ x ∈ domain, ∑ μ, ∑ ν,
    minkowskiMatrix (d := d) μ ν * k x μ * k x ν = 0

namespace KerrSchildMetric

variable {d : ℕ} (K : KerrSchildMetric d)

/-- The covector `k` with its index raised by `minkowskiMatrix`. -/
noncomputable def kRaised (x : SpaceTime d) (μ : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ ν, minkowskiMatrix (d := d) μ ν * K.k x ν

/-- Raising `k` by the diagonal flat metric multiplies each component by its Minkowski sign. -/
@[simp]
lemma kRaised_eq (x : SpaceTime d) (μ : Fin 1 ⊕ Fin d) :
    K.kRaised x μ = minkowskiMatrix (d := d) μ μ * K.k x μ := by
  simp [kRaised, minkowskiMatrix.as_diagonal, Matrix.diagonal_apply]

/-- The covariant tensor components of the Kerr–Schild metric: the flat components of
`minkowskiMatrix` plus `H k_μ k_ν`. -/
noncomputable def gComp (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  minkowskiMatrix (d := d) μ ν + K.H x * K.k x μ * K.k x ν

/-- The defining formula for the covariant Kerr–Schild components. -/
@[simp]
lemma gComp_eq (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    K.gComp x μ ν = minkowskiMatrix (d := d) μ ν + K.H x * K.k x μ * K.k x ν := rfl

/-- The contravariant tensor components proposed for the inverse: the flat components of
`minkowskiMatrix` minus `H k^μ k^ν`, with `k^μ` the covector `k` raised by `minkowskiMatrix`. -/
noncomputable def ginvComp (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  minkowskiMatrix (d := d) μ ν - K.H x * K.kRaised x μ * K.kRaised x ν

/-- The defining formula for the contravariant Kerr–Schild components. -/
@[simp]
lemma ginvComp_eq (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    K.ginvComp x μ ν =
      minkowskiMatrix (d := d) μ ν - K.H x * K.kRaised x μ * K.kRaised x ν := rfl

/-!

## A. The deformation and its components

The covariant components are the flat components plus the rank-one term `H k k`, and they are
symmetric because both factors commute.

-/

/-- The covariant Kerr–Schild components are symmetric, `g_{μν} = g_{νμ}`. -/
lemma gComp_symm (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    K.gComp x μ ν = K.gComp x ν μ := by
  have hM : minkowskiMatrix (d := d) μ ν = minkowskiMatrix (d := d) ν μ := by
    simpa using congrFun (congrFun (minkowskiMatrix.eq_transpose (d := d)) ν) μ
  simp only [gComp_eq, hM]
  ring

/-- Summing the covector against the flat metric in its right index gives the raised covector. -/
lemma sum_k_mul_minkowski (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, K.k x ρ * minkowskiMatrix (d := d) ρ ν) = K.kRaised x ν := by
  have hsymm : ∀ ρ : Fin 1 ⊕ Fin d,
      minkowskiMatrix (d := d) ρ ν = minkowskiMatrix (d := d) ν ρ := by
    intro ρ
    simpa using congrFun (congrFun (minkowskiMatrix.eq_transpose (d := d)) ν) ρ
  calc (∑ ρ : Fin 1 ⊕ Fin d, K.k x ρ * minkowskiMatrix (d := d) ρ ν)
      = ∑ ρ : Fin 1 ⊕ Fin d, minkowskiMatrix (d := d) ν ρ * K.k x ρ := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [hsymm ρ, mul_comm]
    _ = K.kRaised x ν := rfl

/-- Summing the flat metric against the raised covector gives back the covector. -/
lemma sum_minkowski_mul_raised (x : SpaceTime d) (μ : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, minkowskiMatrix (d := d) μ ρ * K.kRaised x ρ) = K.k x μ := by
  have hstep : (∑ ρ : Fin 1 ⊕ Fin d,
        minkowskiMatrix (d := d) μ ρ * K.kRaised x ρ) =
      ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d,
        minkowskiMatrix (d := d) μ ρ *
          (minkowskiMatrix (d := d) ρ σ * K.k x σ) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [kRaised]
    rw [Finset.mul_sum]
  calc (∑ ρ : Fin 1 ⊕ Fin d, minkowskiMatrix (d := d) μ ρ * K.kRaised x ρ)
      = ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d,
          minkowskiMatrix (d := d) μ ρ *
            (minkowskiMatrix (d := d) ρ σ * K.k x σ) := hstep
    _ = ∑ σ : Fin 1 ⊕ Fin d,
          ((minkowskiMatrix (d := d) * minkowskiMatrix (d := d)) μ σ) * K.k x σ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        calc (∑ ρ : Fin 1 ⊕ Fin d,
              minkowskiMatrix (d := d) μ ρ *
                (minkowskiMatrix (d := d) ρ σ * K.k x σ))
            = ∑ ρ : Fin 1 ⊕ Fin d,
                (minkowskiMatrix (d := d) μ ρ * minkowskiMatrix (d := d) ρ σ) *
                  K.k x σ := by
              refine Finset.sum_congr rfl fun ρ _ => ?_
              ring
          _ = (∑ ρ : Fin 1 ⊕ Fin d,
                minkowskiMatrix (d := d) μ ρ * minkowskiMatrix (d := d) ρ σ) *
                  K.k x σ := by
              rw [Finset.sum_mul]
          _ = ((minkowskiMatrix (d := d) * minkowskiMatrix (d := d)) μ σ) *
                K.k x σ := by
              rw [Matrix.mul_apply]
    _ = ∑ σ : Fin 1 ⊕ Fin d,
          (if μ = σ then (1 : ℝ) else 0) * K.k x σ := by
        simp_rw [minkowskiMatrix.sq]
        simp [Matrix.one_apply]
    _ = K.k x μ := by simp

/-- The null condition in the form `∑ ρ, k_ρ k^ρ = 0`. -/
lemma sum_k_mul_raised (x : SpaceTime d) (hx : x ∈ K.domain) :
    (∑ ρ : Fin 1 ⊕ Fin d, K.k x ρ * K.kRaised x ρ) = 0 := by
  have hdiag : (∑ μ : Fin 1 ⊕ Fin d,
      K.k x μ * (minkowskiMatrix (d := d) μ μ * K.k x μ)) = 0 := by
    rw [← K.null x hx]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← K.kRaised_eq x μ, kRaised, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  simpa [kRaised_eq] using hdiag

/-- The null condition in the form `∑ ρ, k^ρ k_ρ = 0`. -/
lemma sum_raised_mul_k (x : SpaceTime d) (hx : x ∈ K.domain) :
    (∑ ρ : Fin 1 ⊕ Fin d, K.kRaised x ρ * K.k x ρ) = 0 := by
  rw [← K.sum_k_mul_raised x hx]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  ring

/-!

## B. The inverse metric and the coordinate metric

The cross terms cancel because the flat metric contracts the covector with its raised form, and the
quadratic term in `H` vanishes because `k` is null. The inverse is therefore exact on the domain
of the deformation.

-/

/-- On the domain, the Kerr–Schild components contract with the proposed inverse to the
Kronecker delta: `∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_gComp_mul_ginvComp (x : SpaceTime d) (hx : x ∈ K.domain)
    (μ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, K.gComp x μ ρ * K.ginvComp x ρ ν) =
      if μ = ν then 1 else 0 := by
  have hA : (∑ ρ : Fin 1 ⊕ Fin d,
      minkowskiMatrix (d := d) μ ρ * minkowskiMatrix (d := d) ρ ν) =
      if μ = ν then 1 else 0 := by
    rw [← Matrix.mul_apply, minkowskiMatrix.sq]
    simp [Matrix.one_apply]
  have hB : K.k x μ *
      (∑ ρ : Fin 1 ⊕ Fin d, K.k x ρ * minkowskiMatrix (d := d) ρ ν) =
      K.k x μ * K.kRaised x ν := by
    rw [K.sum_k_mul_minkowski x ν]
  have hC : K.kRaised x ν *
      (∑ ρ : Fin 1 ⊕ Fin d, minkowskiMatrix (d := d) μ ρ * K.kRaised x ρ) =
      K.kRaised x ν * K.k x μ := by
    rw [K.sum_minkowski_mul_raised x μ]
  have hD : (K.k x μ * K.kRaised x ν) *
      (∑ ρ : Fin 1 ⊕ Fin d, K.k x ρ * K.kRaised x ρ) = 0 := by
    rw [K.sum_k_mul_raised x hx, mul_zero]
  have hexp : (∑ ρ : Fin 1 ⊕ Fin d, K.gComp x μ ρ * K.ginvComp x ρ ν) =
      (∑ ρ : Fin 1 ⊕ Fin d,
          (minkowskiMatrix (d := d) μ ρ * minkowskiMatrix (d := d) ρ ν
            + K.H x * (K.k x μ * (K.k x ρ * minkowskiMatrix (d := d) ρ ν))
            - K.H x * (K.kRaised x ν * (minkowskiMatrix (d := d) μ ρ * K.kRaised x ρ))
            - (K.H x * K.H x) * ((K.k x μ * K.kRaised x ν) *
                (K.k x ρ * K.kRaised x ρ)))) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [gComp_eq, ginvComp_eq]
    ring
  rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hA, hB, hC, hD, mul_zero, sub_zero]
  have hcomm : K.k x μ * K.kRaised x ν = K.kRaised x ν * K.k x μ := mul_comm _ _
  rw [hcomm]
  ring

/-- The Kerr–Schild metric as a `CoordinateMetric d` on its domain. The fields `g` and `ginv` are
the metric tensor and its inverse tensor. -/
noncomputable def toCoordinateMetric : CoordinateMetric d :=
  CoordinateMetric.ofComponents K.gComp K.ginvComp K.domain
    (fun x μ ν => K.gComp_symm x μ ν)
    (fun x hx μ ν => K.sum_gComp_mul_ginvComp x hx μ ν)

/-- The domain of the packaged Kerr–Schild metric is `K.domain`. -/
@[simp]
lemma toCoordinateMetric_domain : K.toCoordinateMetric.domain = K.domain := rfl

/-- The packaged metric tensor has the Kerr–Schild covariant components. -/
@[simp]
lemma toCoordinateMetric_gComp (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    K.toCoordinateMetric.gComp x μ ν = K.gComp x μ ν :=
  CoordinateMetric.ofComponents_gComp x μ ν

/-- The packaged inverse metric tensor has the proposed Kerr–Schild contravariant components. -/
@[simp]
lemma toCoordinateMetric_ginvComp (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    K.toCoordinateMetric.ginvComp x μ ν = K.ginvComp x μ ν :=
  CoordinateMetric.ofComponents_ginvComp x μ ν

/-!

## C. Null propagation

Raising the covector with the flat metric gives a vector `k^♯` that is null both for the flat
metric and for the Kerr–Schild metric. This is why the rank-one term is built from a null
covector.

-/

/-- Component form of `g_{μν} k^ν = k_μ` on the domain. -/
lemma sum_gComp_mul_raised (x : SpaceTime d) (hx : x ∈ K.domain)
    (μ : Fin 1 ⊕ Fin d) :
    (∑ ν : Fin 1 ⊕ Fin d, K.gComp x μ ν * K.kRaised x ν) = K.k x μ := by
  have hsplit : (∑ ν : Fin 1 ⊕ Fin d, K.gComp x μ ν * K.kRaised x ν) =
      (∑ ν : Fin 1 ⊕ Fin d, minkowskiMatrix (d := d) μ ν * K.kRaised x ν)
        + K.H x * (K.k x μ * ∑ ν : Fin 1 ⊕ Fin d, K.k x ν * K.kRaised x ν) := by
    calc (∑ ν : Fin 1 ⊕ Fin d, K.gComp x μ ν * K.kRaised x ν)
        = ∑ ν : Fin 1 ⊕ Fin d,
            (minkowskiMatrix (d := d) μ ν * K.kRaised x ν
              + K.H x * (K.k x μ * (K.k x ν * K.kRaised x ν))) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [gComp_eq]
          ring
      _ = (∑ ν : Fin 1 ⊕ Fin d, minkowskiMatrix (d := d) μ ν * K.kRaised x ν)
            + K.H x * (K.k x μ * ∑ ν : Fin 1 ⊕ Fin d, K.k x ν * K.kRaised x ν) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hsplit, K.sum_minkowski_mul_raised x μ, K.sum_k_mul_raised x hx]
  ring

/-- Component form of `g^{μν} k_ν = k^μ` on the domain. -/
lemma sum_ginvComp_mul_k (x : SpaceTime d) (hx : x ∈ K.domain)
    (μ : Fin 1 ⊕ Fin d) :
    (∑ ν : Fin 1 ⊕ Fin d, K.ginvComp x μ ν * K.k x ν) = K.kRaised x μ := by
  have hsplit : (∑ ν : Fin 1 ⊕ Fin d, K.ginvComp x μ ν * K.k x ν) =
      (∑ ν : Fin 1 ⊕ Fin d, minkowskiMatrix (d := d) μ ν * K.k x ν)
        - K.H x * (K.kRaised x μ * ∑ ν : Fin 1 ⊕ Fin d, K.kRaised x ν * K.k x ν) := by
    calc (∑ ν : Fin 1 ⊕ Fin d, K.ginvComp x μ ν * K.k x ν)
        = ∑ ν : Fin 1 ⊕ Fin d,
            (minkowskiMatrix (d := d) μ ν * K.k x ν
              - K.H x * (K.kRaised x μ * (K.kRaised x ν * K.k x ν))) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [ginvComp_eq]
          ring
      _ = (∑ ν : Fin 1 ⊕ Fin d, minkowskiMatrix (d := d) μ ν * K.k x ν)
            - K.H x * (K.kRaised x μ * ∑ ν : Fin 1 ⊕ Fin d, K.kRaised x ν * K.k x ν) := by
          rw [Finset.sum_sub_distrib]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hsplit, show (∑ ν : Fin 1 ⊕ Fin d,
      minkowskiMatrix (d := d) μ ν * K.k x ν) = K.kRaised x μ from rfl,
    K.sum_raised_mul_k x hx]
  ring

/-- The raised Kerr–Schild vector is null with respect to the deformed metric:
`g_{μν} k^μ k^ν = 0`. -/
lemma null_raised_vector (x : SpaceTime d) (hx : x ∈ K.domain) :
    (∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
      K.gComp x μ ν * K.kRaised x μ * K.kRaised x ν) = 0 := by
  have hrewrite : (∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        K.gComp x μ ν * K.kRaised x μ * K.kRaised x ν) =
      ∑ μ : Fin 1 ⊕ Fin d,
        (∑ ν : Fin 1 ⊕ Fin d, K.gComp x μ ν * K.kRaised x ν) * K.kRaised x μ := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [hrewrite]
  simp_rw [K.sum_gComp_mul_raised x hx]
  exact K.sum_k_mul_raised x hx

end KerrSchildMetric

/-!

## D. The Minkowski quadratic form

The null condition of a covector and the null condition of its raised form both reduce, with
`minkowskiMatrix`, to the square of the time component minus the squares of the spatial components.

-/

/-- The Minkowski quadratic form of a covector `v` is the square of its time component minus the
squares of its spatial components. -/
lemma minkowski_quadratic_eq_time_sq_sub_spatial_sq {d : ℕ} (v : Fin 1 ⊕ Fin d → ℝ) :
    (∑ μ, ∑ ν, minkowskiMatrix (d := d) μ ν * v μ * v ν) =
      v (Sum.inl 0) ^ 2 - ∑ i : Fin d, v (Sum.inr i) ^ 2 := by
  have hinner : ∀ μ : Fin 1 ⊕ Fin d,
      (∑ ν, minkowskiMatrix (d := d) μ ν * v μ * v ν) =
        minkowskiMatrix (d := d) μ μ * v μ * v μ := by
    intro μ
    rw [Finset.sum_eq_single μ
      (fun ν _ hν => by simp [minkowskiMatrix.off_diag_zero (Ne.symm hν)])
      (fun h => by simp at h)]
  simp only [hinner]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [minkowskiMatrix.inl_0_inl_0, one_mul, minkowskiMatrix.inr_i_inr_i]
  have hspatial : (∑ i : Fin d, -1 * v (Sum.inr i) * v (Sum.inr i)) =
      -∑ i : Fin d, v (Sum.inr i) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hspatial]
  ring

end Metrics.KerrSchild

end GeneralRelativity
