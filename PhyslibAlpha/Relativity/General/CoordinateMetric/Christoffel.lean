/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Mathematics.Calculus.CoordDeriv
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
import Mathlib.Tactic.Ring

/-!

# Coordinate Christoffel symbols

Levi-Civita Christoffel symbols of a coordinate metric field and their basic properties.

## i. Overview

For a coordinate metric, the Christoffel symbols of the second kind are defined in terms of the
inverse metric components and coordinate partial derivatives by
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`.
Symmetry of the metric guarantees torsion-free symmetry `Γ^k_{ij} = Γ^k_{ji}`. For a diagonal
inverse metric, the contraction sum reduces to a single term; for a differentiable metric in the
interior of the regular domain, the inverse metric is differentiable and a `C²` metric has
differentiable Christoffel symbols; locally constant metrics have vanishing connection coefficients
in a neighborhood; and on the regular domain the Levi-Civita connection satisfies metric
compatibility `∂_l g_{kj} = Γ^a_{lk} g_{aj} + Γ^a_{lj} g_{ka}`.

## ii. Key results

- `CoordinateMetric.christoffel` : Levi-Civita Christoffel symbols `Γ^k_{ij}` of a coordinate
  metric.
- `CoordinateMetric.christoffel_formula` : explicit coordinate-derivative expression.
- `CoordinateMetric.christoffel_symm` : torsion-free symmetry `Γ^k_{ij} = Γ^k_{ji}`.
- `CoordinateMetric.christoffel_diag` : reduction of the sum to a single term for diagonal inverse
  metrics.
- `CoordinateMetric.ginv_differentiableAt` : differentiability of the inverse metric `g^{ij}` in
  the interior of the regular domain.
- `CoordinateMetric.christoffel_differentiableAt` : differentiability of `Γ^k_{ij}` for a `C²`
  metric in the interior of its regular domain.
- `CoordinateMetric.christoffel_congr_nhds` : local dependence on a neighborhood of the metric.
- `CoordinateMetric.christoffel_const`, `CoordinateMetric.christoffel_eventuallyEq_zero_of_const` :
  vanishing symbols at and near a locally constant metric point.
- `CoordinateMetric.metric_compatibility`, `CoordinateMetric.metric_compatibility_nhds` : metric
  compatibility expressing partial derivatives of the metric in terms of Christoffel symbols.

## iii. Table of contents

- A. Christoffel symbols from a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.1. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  The Levi-Civita Connection. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Christoffel Connection
  (https://arxiv.org/pdf/gr-qc/9712019#page=63). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open CoordinateCurvature

namespace CoordinateMetric

/-!

## A. Christoffel symbols from a coordinate metric

At any coordinate point, contracting the inverse metric `g^{kl}` against the coordinate partial
derivatives `∂_μ g_{ij}` yields the Levi-Civita connection coefficients.

-/

/-- Levi-Civita Christoffel symbols of the second kind for a coordinate metric:
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, C.ginv x k l *
    (coordDeriv i (fun y => C.g y j l) x + coordDeriv j (fun y => C.g y i l) x
      - coordDeriv l (fun y => C.g y i j) x)

/-- Explicit formula for the Christoffel symbols of a coordinate metric:
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
lemma christoffel_formula {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) :
    C.christoffel x k i j =
      (1 / 2) * ∑ l, C.ginv x k l *
        (coordDeriv i (fun y => C.g y j l) x + coordDeriv j (fun y => C.g y i l) x
          - coordDeriv l (fun y => C.g y i j) x) :=
  rfl

/-- Symmetry of the Christoffel symbols in the lower indices (`Γ^k_{ij} = Γ^k_{ji}`), following
from metric symmetry `g_{ij} = g_{ji}`. -/
lemma christoffel_symm {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) :
    C.christoffel x k i j = C.christoffel x k j i := by
  rw [christoffel_formula, christoffel_formula]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coordDeriv_congr l x (fun y => C.symm y i j)]
  ring

/-- When the `k`-th row of the inverse metric has only a diagonal entry at a coordinate point,
the contraction sum reduces to the single term `l = k`. -/
lemma christoffel_diag {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (k i j : Fin n) (hdiag : ∀ l : Fin n, l ≠ k → C.ginv x k l = 0) :
    C.christoffel x k i j =
      (1 / 2) * (C.ginv x k k *
        (coordDeriv i (fun y => C.g y j k) x + coordDeriv j (fun y => C.g y i k) x
          - coordDeriv k (fun y => C.g y i j) x)) := by
  rw [christoffel_formula]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hdiag l hl]) (by simp)]

private lemma matrix_det_differentiableAt {n : ℕ} {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).differentiableAt

/-- For a coordinate metric whose components are differentiable at an interior point `x` of the
regular domain, the inverse metric components `g^{ab}` are also differentiable at `x`. -/
lemma ginv_differentiableAt {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.g y a b) x)
    (a b : Fin n) :
    DifferentiableAt ℝ (fun y => C.ginv y a b) x := by
  have hdet : DifferentiableAt ℝ (fun y => (C.g y).det) x :=
    matrix_det_differentiableAt hgD
  have hdet_ne : (C.g x).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (C.inv_left x (mem_of_mem_nhds hdom))).ne_zero
  have hadj : DifferentiableAt ℝ (fun y => (C.g y).adjugate a b) x := by
    simp_rw [Matrix.adjugate_apply]
    refine matrix_det_differentiableAt fun r c => ?_
    by_cases h : r = b
    · subst h
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne h]
      exact hgD r c
  have heq : (fun y => C.ginv y a b) =ᶠ[nhds x]
      fun y => (C.g y).det⁻¹ * (C.g y).adjugate a b :=
    Filter.Eventually.mono hdom fun y hy => by
      dsimp only
      rw [← Matrix.inv_eq_right_inv (C.inv_left y hy), Matrix.inv_def,
        Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((hdet.inv hdet_ne).mul hadj).congr_of_eventuallyEq heq

/-- The Christoffel symbols of a `C²` coordinate metric are differentiable at every interior point
`x` of its regular domain. -/
lemma christoffel_differentiableAt {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.g y a b) x)
    (k i j : Fin n) :
    DifferentiableAt ℝ (fun y => C.christoffel y k i j) x := by
  have hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.g y a b) x :=
    fun a b => (hgC2 a b).differentiableAt two_ne_zero
  simp only [christoffel_formula]
  refine (DifferentiableAt.fun_sum fun l _ =>
    (C.ginv_differentiableAt hdom hgD k l).fun_mul ?_).const_mul (1 / 2)
  exact ((coordDeriv_differentiableAt i (hgC2 j l)).fun_add
    (coordDeriv_differentiableAt j (hgC2 i l))).fun_sub
    (coordDeriv_differentiableAt l (hgC2 i j))

/-- Christoffel symbols at `x` depend only on the covariant metric in a neighborhood of `x` and
the inverse metric at `x`. -/
lemma christoffel_congr_nhds {n : ℕ} {C₁ C₂ : CoordinateMetric n} (x : Fin n → ℝ)
    (k i j : Fin n) (hg : ∀ᶠ y in nhds x, C₁.g y = C₂.g y)
    (hginv : C₁.ginv x = C₂.ginv x) :
    C₁.christoffel x k i j = C₂.christoffel x k i j := by
  have hpd : ∀ (μ a b : Fin n),
      coordDeriv μ (fun y => C₁.g y a b) x = coordDeriv μ (fun y => C₂.g y a b) x :=
    fun μ a b => coordDeriv_congr_nhds μ x (hg.mono fun _ hy => congrArg (fun M => M a b) hy)
  rw [christoffel_formula, christoffel_formula, hginv]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hpd i j l, hpd j i l, hpd l i j]

/-- If the metric is constant in a neighborhood of `x`, its Christoffel symbols vanish at `x`. -/
lemma christoffel_const {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (k i j : Fin n) :
    C.christoffel x k i j = 0 := by
  have hpd : ∀ (μ a b : Fin n), coordDeriv μ (fun y => C.g y a b) x = 0 := by
    intro μ a b
    rw [coordDeriv_congr_nhds μ x (hg.mono fun _ hy => congrArg (fun M => M a b) hy),
      coordDeriv_const]
  rw [christoffel_formula]
  rw [Finset.sum_eq_zero (fun l _ => by rw [hpd i j l, hpd j i l, hpd l i j]; ring)]
  ring

/-- If the metric is constant in a neighborhood of `x`, its Christoffel symbols vanish identically
in a neighborhood of `x`. -/
lemma christoffel_eventuallyEq_zero_of_const {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (k i j : Fin n) :
    (fun y => C.christoffel y k i j) =ᶠ[nhds x] fun _ => 0 :=
  (hg.and hg.eventually_nhds).mono fun y ⟨hy, hz⟩ =>
    C.christoffel_const y (hz.mono fun _ hzx => hzx.trans hy.symm) k i j

/-- Contraction of a Christoffel symbol with the covariant metric on the regular domain:
`∑ a, Γ^a_{lp} g_{aq} = (1/2) (∂_l g_{pq} + ∂_p g_{lq} - ∂_q g_{lp})`. -/
lemma sum_christoffel_mul_g {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hx : x ∈ C.domain) (l p q : Fin n) :
    (∑ a, C.christoffel x a l p * C.g x a q) =
      (1 / 2) * (coordDeriv l (fun y => C.g y p q) x +
        coordDeriv p (fun y => C.g y l q) x - coordDeriv q (fun y => C.g y l p) x) := by
  simp_rw [christoffel_formula]
  calc ∑ a, ((1 / 2) * ∑ m, C.ginv x a m *
        (coordDeriv l (fun y => C.g y p m) x + coordDeriv p (fun y => C.g y l m) x
          - coordDeriv m (fun y => C.g y l p) x)) * C.g x a q
      = ∑ m, (1 / 2) * (coordDeriv l (fun y => C.g y p m) x +
          coordDeriv p (fun y => C.g y l m) x - coordDeriv m (fun y => C.g y l p) x) *
          ∑ a, C.ginv x m a * C.g x a q := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [C.ginv_symm hx a m]
        ring
    _ = _ := by
        simp [C.sum_ginv_mul_g hx]

/-- Metric compatibility in component form on the regular domain:
`∂_l g_{kj} = ∑ a, Γ^a_{lk} g_{aj} + ∑ a, Γ^a_{lj} g_{ka}`. -/
lemma metric_compatibility {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ} (hx : x ∈ C.domain)
    (l k j : Fin n) :
    coordDeriv l (fun y => C.g y k j) x =
      (∑ a, C.christoffel x a l k * C.g x a j) +
        ∑ a, C.christoffel x a l j * C.g x k a := by
  have h1 := C.sum_christoffel_mul_g hx l k j
  have h2 : (∑ a, C.christoffel x a l j * C.g x k a) =
      ∑ a, C.christoffel x a l j * C.g x a k :=
    Finset.sum_congr rfl fun a _ => by rw [C.symm x k a]
  have h3 := C.sum_christoffel_mul_g hx l j k
  have hpd : coordDeriv l (fun y => C.g y j k) x =
      coordDeriv l (fun y => C.g y k j) x :=
    coordDeriv_congr l x (fun y => C.symm y j k)
  rw [h1, h2, h3, hpd]
  ring

/-- Metric compatibility holds in a neighborhood of any interior point of the regular domain. -/
lemma metric_compatibility_nhds {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x) (a b c : Fin n) :
    (fun y => coordDeriv c (fun z => C.g z a b) y) =ᶠ[nhds x]
      fun y => (∑ β, C.christoffel y β c a * C.g y β b) +
        ∑ β, C.christoffel y β c b * C.g y a β :=
  Filter.Eventually.mono hdom fun _ hy => C.metric_compatibility hy c a b

end CoordinateMetric

end GeneralRelativity
