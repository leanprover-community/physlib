/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Tactic.Ring

/-!

# Coordinate Christoffel symbols

Levi-Civita Christoffel symbols of a spacetime coordinate metric field and metric compatibility.

## i. Overview

On a curved coordinate chart on `SpaceTime d`, parallel transport and the geodesic equation are
governed by the Levi-Civita Christoffel symbols
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. Symmetry of the metric
guarantees torsion-free symmetry `Γ^k_{ij} = Γ^k_{ji}`, and for a diagonal inverse metric the
contraction sum reduces to a single term. In locally flat coordinates where the metric is constant
in a neighborhood, all connection coefficients vanish identically. Everywhere on the regular
domain, the Levi-Civita connection satisfies metric compatibility `∇_l g_{kj} = 0`; differentiating
this relation once more yields the second partial derivative expansion `∂_p ∂_q g_{ασ}` used to
establish first-pair antisymmetry of the covariant Riemann curvature tensor.

## ii. Key results

- `CoordinateMetric.christoffel` : Levi-Civita Christoffel symbols `Γ^k_{ij}` of a coordinate
  metric on `SpaceTime d`.
- `CoordinateMetric.christoffel_symm` : torsion-free symmetry `Γ^k_{ij} = Γ^k_{ji}`.
- `CoordinateMetric.metric_compatibility` : metric compatibility `∇_l g_{kj} = 0` on the regular
  domain.
- `CoordinateMetric.sum_ginvComp_mul_deriv_gComp` : the trace identity
  `∑_{μν} g^{μν} ∂_ρ g_{μν} = 2 ∑_a Γ^a_{ρa}`, the coordinate form of
  `∂_ρ log |det g| = 2 Γ^ν_{ρν}`.
- `CoordinateMetric.sum_ginvComp_mul_christoffel` : the contraction
  `∑_{σν} g^{σν} Γ^a_{σν} = -∑_σ ∂_σ g^{aσ} - ∑_{λb} g^{aλ} Γ^b_{λb}` of the connection against
  the inverse metric, the divergence of the inverse metric corrected by the connection trace.
- `CoordinateMetric.christoffel_const` : vanishing symbols at a locally constant metric point.
- `CoordinateMetric.christoffel_differentiableAt` : differentiability of `Γ^k_{ij}` for a `C²`
  metric in the interior of its regular domain.
- `CoordinateMetric.deriv_deriv_g` : second spacetime partial derivatives of a regular `C²` metric
  in terms of Christoffel derivatives and quadratic connection products.

## iii. Table of contents

- A. Christoffel symbols from a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.1. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  The Levi-Civita Connection. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Christoffel Connection
  (https://arxiv.org/pdf/gr-qc/9712019#page=66). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. Christoffel symbols from a coordinate metric

At any spacetime point, contracting the inverse metric `g^{kl}` against the spacetime partial
derivatives `∂_μ g_{ij}` yields the Levi-Civita connection coefficients.

-/

/-- Levi-Civita Christoffel symbols of the second kind for a coordinate metric on `SpaceTime d`:
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (k i j : Fin 1 ⊕ Fin d) : ℝ :=
  (1 / 2) * ∑ l, C.ginvComp x k l *
    (∂_ i (fun y => C.gComp y j l) x + ∂_ j (fun y => C.gComp y i l) x
      - ∂_ l (fun y => C.gComp y i j) x)

/-- Explicit formula for the Christoffel symbols of a coordinate metric:
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
lemma christoffel_formula {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (k i j : Fin 1 ⊕ Fin d) :
    C.christoffel x k i j =
      (1 / 2) * ∑ l, C.ginvComp x k l *
        (∂_ i (fun y => C.gComp y j l) x + ∂_ j (fun y => C.gComp y i l) x
          - ∂_ l (fun y => C.gComp y i j) x) :=
  rfl

/-- Symmetry of the Christoffel symbols in the lower indices (`Γ^k_{ij} = Γ^k_{ji}`), following
from metric symmetry `g_{ij} = g_{ji}`. -/
lemma christoffel_symm {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (k i j : Fin 1 ⊕ Fin d) :
    C.christoffel x k i j = C.christoffel x k j i := by
  rw [christoffel_formula, christoffel_formula]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsym : (fun y => C.gComp y i j) = fun y => C.gComp y j i :=
    funext fun y => C.gComp_symm y i j
  rw [hsym]
  ring

/-- When the `k`-th row of the inverse metric has only a diagonal entry at a spacetime point,
the contraction sum reduces to the single term `l = k`. -/
lemma christoffel_diag {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (k i j : Fin 1 ⊕ Fin d) (hdiag : ∀ l : Fin 1 ⊕ Fin d, l ≠ k → C.ginvComp x k l = 0) :
    C.christoffel x k i j =
      (1 / 2) * (C.ginvComp x k k *
        (∂_ i (fun y => C.gComp y j k) x + ∂_ j (fun y => C.gComp y i k) x
          - ∂_ k (fun y => C.gComp y i j) x)) := by
  rw [christoffel_formula]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hdiag l hl]) (by simp)]

/-- The Christoffel symbols of a `C²` coordinate metric are differentiable at every interior point
of its regular domain. -/
lemma christoffel_differentiableAt {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (k i j : Fin 1 ⊕ Fin d) :
    DifferentiableAt ℝ (fun y => C.christoffel y k i j) x := by
  have hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x :=
    fun a b => (hgC2 a b).differentiableAt two_ne_zero
  simp only [christoffel_formula]
  refine (DifferentiableAt.fun_sum fun l _ =>
    (C.ginvComp_differentiableAt hdom hgD k l).fun_mul ?_).const_mul (1 / 2)
  exact ((SpaceTime.deriv_differentiableAt i (hgC2 j l)).fun_add
    (SpaceTime.deriv_differentiableAt j (hgC2 i l))).fun_sub
    (SpaceTime.deriv_differentiableAt l (hgC2 i j))

/-- Christoffel symbols at a spacetime point depend only on the covariant metric in a neighborhood
of that point and the inverse metric there. -/
lemma christoffel_congr_nhds {d : ℕ} {C₁ C₂ : CoordinateMetric d} (x : SpaceTime d)
    (k i j : Fin 1 ⊕ Fin d) (hg : ∀ᶠ y in nhds x, C₁.g y = C₂.g y)
    (hginv : C₁.ginv x = C₂.ginv x) :
    C₁.christoffel x k i j = C₂.christoffel x k i j := by
  have hpd : ∀ (μ a b : Fin 1 ⊕ Fin d),
      ∂_ μ (fun y => C₁.gComp y a b) x = ∂_ μ (fun y => C₂.gComp y a b) x :=
    fun μ a b => SpaceTime.deriv_congr_nhds μ
      (hg.mono fun _ hy => congrArg (fun t : ℝT[d, .down, .down] =>
        (Tensor.basis _).repr t ![a, b]) hy)
  have hginv' : ∀ a b, C₁.ginvComp x a b = C₂.ginvComp x a b := fun a b =>
    congrArg (fun t : ℝT[d, .up, .up] => (Tensor.basis _).repr t ![a, b]) hginv
  rw [christoffel_formula, christoffel_formula]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hginv' k l, hpd i j l, hpd j i l, hpd l i j]

/-- If the metric is constant in a neighborhood of a spacetime point, its Christoffel symbols
vanish there. -/
lemma christoffel_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (k i j : Fin 1 ⊕ Fin d) :
    C.christoffel x k i j = 0 := by
  have hpd : ∀ (μ a b : Fin 1 ⊕ Fin d), ∂_ μ (fun y => C.gComp y a b) x = 0 := by
    intro μ a b
    rw [SpaceTime.deriv_congr_nhds μ
      (hg.mono fun _ hy => show C.gComp _ a b = C.gComp x a b from
        congrArg (fun t : ℝT[d, .down, .down] => (Tensor.basis _).repr t ![a, b]) hy),
      SpaceTime.deriv_const_at]
  rw [christoffel_formula]
  rw [Finset.sum_eq_zero (fun l _ => by rw [hpd i j l, hpd j i l, hpd l i j]; ring)]
  ring

/-- If the metric is constant in a neighborhood of a spacetime point, its Christoffel symbols
vanish identically in a neighborhood of that point. -/
lemma christoffel_eventuallyEq_zero_of_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (k i j : Fin 1 ⊕ Fin d) :
    (fun y => C.christoffel y k i j) =ᶠ[nhds x] fun _ => 0 :=
  (hg.and hg.eventually_nhds).mono fun y ⟨hy, hz⟩ =>
    C.christoffel_const y (hz.mono fun _ hzx => hzx.trans hy.symm) k i j

/-- Contraction of a Christoffel symbol with the covariant metric on the regular domain:
`∑ a, Γ^a_{lp} g_{aq} = (1/2) (∂_l g_{pq} + ∂_p g_{lq} - ∂_q g_{lp})`. -/
lemma sum_christoffel_mul_g {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (l p q : Fin 1 ⊕ Fin d) :
    (∑ a, C.christoffel x a l p * C.gComp x a q) =
      (1 / 2) * (∂_ l (fun y => C.gComp y p q) x +
        ∂_ p (fun y => C.gComp y l q) x - ∂_ q (fun y => C.gComp y l p) x) := by
  simp_rw [christoffel_formula]
  calc ∑ a, ((1 / 2) * ∑ m, C.ginvComp x a m *
        (∂_ l (fun y => C.gComp y p m) x + ∂_ p (fun y => C.gComp y l m) x
          - ∂_ m (fun y => C.gComp y l p) x)) * C.gComp x a q
      = ∑ m, (1 / 2) * (∂_ l (fun y => C.gComp y p m) x +
          ∂_ p (fun y => C.gComp y l m) x - ∂_ m (fun y => C.gComp y l p) x) *
          ∑ a, C.ginvComp x m a * C.gComp x a q := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [C.ginvComp_symm hx a m]
        ring
    _ = _ := by
        simp [C.sum_ginv_mul_g hx]

/-- Metric compatibility (`∇_l g_{kj} = 0`) in component form on the regular domain:
`∂_l g_{kj} = ∑ a, Γ^a_{lk} g_{aj} + ∑ a, Γ^a_{lj} g_{ka}`. -/
lemma metric_compatibility {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain)
    (l k j : Fin 1 ⊕ Fin d) :
    ∂_ l (fun y => C.gComp y k j) x =
      (∑ a, C.christoffel x a l k * C.gComp x a j) +
        ∑ a, C.christoffel x a l j * C.gComp x k a := by
  have h1 := C.sum_christoffel_mul_g hx l k j
  have h2 : (∑ a, C.christoffel x a l j * C.gComp x k a) =
      ∑ a, C.christoffel x a l j * C.gComp x a k :=
    Finset.sum_congr rfl fun a _ => by rw [C.gComp_symm x k a]
  have h3 := C.sum_christoffel_mul_g hx l j k
  have hsym : (fun y => C.gComp y j k) = fun y => C.gComp y k j :=
    funext fun y => C.gComp_symm y j k
  rw [h1, h2, h3, hsym]
  ring

/-- Trace of the metric derivative: on the regular domain,
`∑_{μν} g^{μν} ∂_ρ g_{μν} = 2 ∑_a Γ^a_{ρa}`, the coordinate expression of
`∂_ρ log |det g| = 2 Γ^ν_{ρν}`. -/
lemma sum_ginvComp_mul_deriv_gComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (ρ : Fin 1 ⊕ Fin d) :
    (∑ μ, ∑ ν, C.ginvComp x μ ν * ∂_ ρ (fun y => C.gComp y μ ν) x) =
      2 * (∑ a, C.christoffel x a ρ a) := by
  have hexp : 2 * (∑ a, C.christoffel x a ρ a) =
      ∑ a, ∑ l, C.ginvComp x a l * (∂_ ρ (fun y => C.gComp y a l) x
        + ∂_ a (fun y => C.gComp y ρ l) x - ∂_ l (fun y => C.gComp y ρ a) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [christoffel_formula]
    ring_nf
  have hP23 : (∑ a, ∑ l, C.ginvComp x a l * ∂_ a (fun y => C.gComp y ρ l) x)
      = ∑ a, ∑ l, C.ginvComp x a l * ∂_ l (fun y => C.gComp y ρ a) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
    rw [C.ginvComp_symm hx]
  rw [hexp]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hP23]
  ring

/-- Pointwise expansion of a Christoffel symbol against the inverse metric: twice
`g^{σν} Γ^a_{σν}` is the sum of the three metric-derivative contractions that the Christoffel
formula produces. -/
private lemma two_mul_ginvComp_mul_christoffel {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (a σ ν : Fin 1 ⊕ Fin d) :
    2 * (C.ginvComp x σ ν * C.christoffel x a σ ν) =
      (∑ l, C.ginvComp x σ ν * C.ginvComp x a l * ∂_ σ (fun y => C.gComp y ν l) x) +
        (∑ l, C.ginvComp x σ ν * C.ginvComp x a l * ∂_ ν (fun y => C.gComp y σ l) x) -
          ∑ l, C.ginvComp x σ ν * C.ginvComp x a l * ∂_ l (fun y => C.gComp y σ ν) x := by
  rw [christoffel_formula]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The `∂_σ g_{νl}` contraction of the inverse metric is minus the divergence of the inverse
metric, which is the differentiated inverse of the metric. -/
private lemma sum_ginvComp_ginvComp_deriv_gComp_divergence {d : ℕ} (C : CoordinateMetric d)
    {x : SpaceTime d} (hdom : C.domain ∈ nhds x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x) (a : Fin 1 ⊕ Fin d) :
    (∑ σ, ∑ ν, ∑ l, C.ginvComp x σ ν * C.ginvComp x a l * ∂_ σ (fun y => C.gComp y ν l) x) =
      -(∑ σ, ∂_ σ (fun y => C.ginvComp y a σ) x) := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [C.deriv_ginvComp hdom hgD σ a σ]
  simp only [neg_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
  rw [C.ginvComp_symm hx,
    SpaceTime.deriv_congr_nhds σ (Filter.Eventually.of_forall fun y => C.gComp_symm y l n)]
  ring

/-- Exchanging the two summed derivative slots of the inverse-metric contraction leaves the sum
unchanged. -/
private lemma sum_ginvComp_ginvComp_deriv_gComp_swap {d : ℕ} (C : CoordinateMetric d)
    {x : SpaceTime d} (hx : x ∈ C.domain) (a : Fin 1 ⊕ Fin d) :
    (∑ σ, ∑ ν, ∑ l, C.ginvComp x σ ν * C.ginvComp x a l * ∂_ ν (fun y => C.gComp y σ l) x) =
      ∑ σ, ∑ ν, ∑ l,
        C.ginvComp x σ ν * C.ginvComp x a l * ∂_ σ (fun y => C.gComp y ν l) x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
  rw [C.ginvComp_symm hx]

/-- The `∂_l g_{σν}` contraction of the inverse metric against the trace of the connection is
twice the contracted connection. -/
private lemma sum_ginvComp_ginvComp_deriv_gComp_trace {d : ℕ} (C : CoordinateMetric d)
    {x : SpaceTime d} (hx : x ∈ C.domain) (a : Fin 1 ⊕ Fin d) :
    (∑ σ, ∑ ν, ∑ l, C.ginvComp x σ ν * C.ginvComp x a l * ∂_ l (fun y => C.gComp y σ ν) x) =
      2 * (∑ l, ∑ b, C.ginvComp x a l * C.christoffel x b l b) := by
  have hperm : (∑ σ, ∑ ν, ∑ l, C.ginvComp x σ ν * C.ginvComp x a l *
        ∂_ l (fun y => C.gComp y σ ν) x) =
      ∑ l, ∑ σ, ∑ ν, C.ginvComp x σ ν * C.ginvComp x a l *
        ∂_ l (fun y => C.gComp y σ ν) x := by
    rw [Finset.sum_congr rfl (fun σ _ => by rw [Finset.sum_comm])]
    rw [Finset.sum_comm]
  have hfac : ∀ l : Fin 1 ⊕ Fin d,
      2 * (∑ b, C.ginvComp x a l * C.christoffel x b l b) =
        C.ginvComp x a l * (2 * ∑ b, C.christoffel x b l b) := by
    intro l
    rw [← Finset.mul_sum]
    ring
  rw [hperm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hfac l, ← C.sum_ginvComp_mul_deriv_gComp hx l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- Contraction of the Christoffel symbols against the inverse metric on the regular domain:
`∑_{σν} g^{σν} Γ^a_{σν} = -∑_σ ∂_σ g^{aσ} - ∑_{λb} g^{aλ} Γ^b_{λb}`, the divergence of the
inverse metric corrected by the trace of the connection. -/
lemma sum_ginvComp_mul_christoffel {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x) (a : Fin 1 ⊕ Fin d) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x a σ ν) =
      -(∑ σ, ∂_ σ (fun y => C.ginvComp y a σ) x)
        - ∑ l, ∑ b, C.ginvComp x a l * C.christoffel x b l b := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have h2 : 2 * (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x a σ ν) =
      (∑ σ, ∑ ν, ∑ l, C.ginvComp x σ ν * C.ginvComp x a l *
          ∂_ σ (fun y => C.gComp y ν l) x) +
        (∑ σ, ∑ ν, ∑ l, C.ginvComp x σ ν * C.ginvComp x a l *
          ∂_ ν (fun y => C.gComp y σ l) x) -
          ∑ σ, ∑ ν, ∑ l, C.ginvComp x σ ν * C.ginvComp x a l *
            ∂_ l (fun y => C.gComp y σ ν) x := by
    refine (show 2 * (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x a σ ν) =
      ∑ σ, ∑ ν, ((∑ l, C.ginvComp x σ ν * C.ginvComp x a l *
          ∂_ σ (fun y => C.gComp y ν l) x) +
        (∑ l, C.ginvComp x σ ν * C.ginvComp x a l *
          ∂_ ν (fun y => C.gComp y σ l) x) -
          ∑ l, C.ginvComp x σ ν * C.ginvComp x a l *
            ∂_ l (fun y => C.gComp y σ ν) x) from ?_).trans ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => C.two_mul_ginvComp_mul_christoffel x a σ ν
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [C.sum_ginvComp_ginvComp_deriv_gComp_swap hx a,
    C.sum_ginvComp_ginvComp_deriv_gComp_divergence hdom hgD a,
    C.sum_ginvComp_ginvComp_deriv_gComp_trace hx a] at h2
  linear_combination h2 / 2

/-- Metric compatibility holds in a neighborhood of any interior point of the regular domain. -/
lemma metric_compatibility_nhds {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (a b c : Fin 1 ⊕ Fin d) :
    (fun y => ∂_ c (fun z => C.gComp z a b) y) =ᶠ[nhds x]
      fun y => (∑ β, C.christoffel y β c a * C.gComp y β b) +
        ∑ β, C.christoffel y β c b * C.gComp y a β :=
  Filter.Eventually.mono hdom fun _ hy => C.metric_compatibility hy c a b

/-- Spacetime partial derivative of a Christoffel-metric product `Γ^β_{qa} g_{bc}` expanded
via metric compatibility at an interior point of the regular domain. -/
lemma deriv_christoffel_mul_g {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (β a b c p q : Fin 1 ⊕ Fin d) :
    ∂_ p (fun y => C.christoffel y β q a * C.gComp y b c) x =
      ∂_ p (fun y => C.christoffel y β q a) x * C.gComp x b c +
        C.christoffel x β q a * ((∑ γ, C.christoffel x γ p b * C.gComp x γ c) +
          ∑ γ, C.christoffel x γ p c * C.gComp x b γ) := by
  have hgD := (hgC2 b c).differentiableAt two_ne_zero
  have hΓD := C.christoffel_differentiableAt hdom hgC2 β q a
  rw [SpaceTime.deriv_mul_at p hΓD hgD,
    C.metric_compatibility (mem_of_mem_nhds hdom) p b c]

/-- Second spacetime partial derivative of a regular `C²` metric expanded via metric
compatibility in terms of Christoffel derivatives and quadratic Christoffel products; subtracting
the swapped indices `(p, q)` isolates the symmetric part of the covariant Riemann tensor. -/
lemma deriv_deriv_g {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (α σ p q : Fin 1 ⊕ Fin d) :
    ∂_ p (∂_ q (fun z => C.gComp z α σ)) x =
      (∑ β, ∂_ p (fun y => C.christoffel y β q α) x * C.gComp x β σ)
        + (∑ β, ∂_ p (fun y => C.christoffel y β q σ) x * C.gComp x α β)
        + (∑ β, ∑ γ, C.christoffel x β q α * C.christoffel x γ p β * C.gComp x γ σ)
        + (∑ β, ∑ γ, C.christoffel x β q α * C.christoffel x γ p σ * C.gComp x β γ)
        + (∑ β, ∑ γ, C.christoffel x β q σ * C.christoffel x γ p α * C.gComp x γ β)
        + (∑ β, ∑ γ, C.christoffel x β q σ * C.christoffel x γ p β * C.gComp x α γ) := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x :=
    C.christoffel_differentiableAt hdom hgC2
  rw [SpaceTime.deriv_congr_nhds p (C.metric_compatibility_nhds hdom α σ q)]
  have h1 : DifferentiableAt ℝ (fun y => ∑ β, C.christoffel y β q α * C.gComp y β σ) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q α).mul (hgD β σ)
  have h2 : DifferentiableAt ℝ (fun y => ∑ β, C.christoffel y β q σ * C.gComp y α β) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q σ).mul (hgD α β)
  rw [SpaceTime.deriv_add_at p h1 h2,
    SpaceTime.deriv_sum_at p (fun β y => C.christoffel y β q α * C.gComp y β σ)
      (fun β => (hΓD β q α).fun_mul (hgD β σ)),
    SpaceTime.deriv_sum_at p (fun β y => C.christoffel y β q σ * C.gComp y α β)
      (fun β => (hΓD β q σ).fun_mul (hgD α β))]
  simp_rw [C.deriv_christoffel_mul_g hdom hgC2, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, mul_assoc]
  ring

end CoordinateMetric

end GeneralRelativity
