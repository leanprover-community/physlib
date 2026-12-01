/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import PhyslibAlpha.Relativity.General.Riemann.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Covariant coordinate Riemann curvature and algebraic bridge

Lowering the first index of the coordinate Riemann tensor and deriving its algebraic `RiemannTensor`
symmetries from metric regularity.

## i. Overview

Lowering the first index of the mixed coordinate curvature tensor `R^λ_{σμν}` with the covariant
metric `g_{ρλ}` yields the covariant curvature components `R_{ρσμν} = g_{ρλ} R^λ_{σμν}`. This
covariant tensor automatically satisfies antisymmetry in the last index pair `(μ, ν)` and the first
Bianchi identity. When the metric is `C²` on an open neighborhood of the regular domain and the
Christoffel symbols are differentiable at the point, Schwarz mixed-derivative symmetry of
`∂_μ ∂_ν g_{ασ}` gives antisymmetry in the first index pair, and `RiemannTensor.ofSkew` builds an
unconditional `RiemannTensor n` with pair symmetry `R_{ρσμν} = R_{μνρσ}`. For locally constant
metrics, the resulting algebraic Riemann tensor agrees with `RiemannTensor.flat`.

## ii. Key results

- `CoordinateMetric.covariantRiemann` : covariant coordinate Riemann components `R_{ρσμν}`.
- `CoordinateMetric.covariantRiemann_formula` : explicit metric-lowering contraction formula.
- `CoordinateMetric.covariantRiemann_skew_last` : antisymmetry in the last index pair.
- `CoordinateMetric.covariantRiemann_bianchi` : first (algebraic) Bianchi identity.
- `CoordinateMetric.covariantRiemann_skew_first`, `CoordinateMetric.covariantRiemann_pair_symm` :
  first-pair antisymmetry and pair-exchange symmetry for regular `C²` metrics.
- `CoordinateMetric.covariantRiemann_const` : vanishing covariant components for a locally constant
  metric.
- `CoordinateMetric.toRiemannTensorOfContDiff`, `CoordinateMetric.toRiemannTensorOfContDiff_comp` :
  unconditional algebraic `RiemannTensor` of a regular `C²` metric.
- `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensor_comp` : algebraic
  `RiemannTensor` given pair symmetry and the first Bianchi identity.
- `CoordinateMetric.toRiemannTensorOfLocallyConst`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_comp`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_eq_flat` : identification of the algebraic
  curvature of a locally constant metric with `RiemannTensor.flat`.

## iii. Table of contents

- A. Covariant coordinate Riemann curvature
  - A.1. Bridge to the algebraic Riemann tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=72). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open CoordinateCurvature

namespace CoordinateMetric

/-!

## A. Covariant coordinate Riemann curvature

Contracting the mixed curvature components `R^λ_{σμν}` against `g_{ρλ}` produces covariant
components `R_{ρσμν}` matching the index convention of `RiemannTensor`.

-/

/-- Covariant coordinate Riemann curvature components obtained by lowering the first index with
the metric: `R_{ρσμν} = g_{ρλ} R^λ_{σμν}`. -/
noncomputable def covariantRiemann {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) : ℝ :=
  ∑ a, C.g x ρ a * C.riemann x a σ μ ν

/-- Explicit contraction formula for `covariantRiemann`. -/
lemma covariantRiemann_formula {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    C.covariantRiemann x ρ σ μ ν = ∑ a, C.g x ρ a * C.riemann x a σ μ ν :=
  rfl

/-- Covariant coordinate Riemann components are antisymmetric in the last index pair:
`R_{ρσμν} = -R_{ρσνμ}`. -/
lemma covariantRiemann_skew_last {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (ρ σ μ ν : Fin n) :
    C.covariantRiemann x ρ σ μ ν = -C.covariantRiemann x ρ σ ν μ := by
  rw [covariantRiemann_formula, covariantRiemann_formula, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [C.riemann_skew_last]
  ring

/-- Algebraic first Bianchi identity for the covariant coordinate Riemann components:
`R_{ασμν} + R_{αμνσ} + R_{ανσμ} = 0`. -/
lemma covariantRiemann_bianchi {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν + C.covariantRiemann x α μ ν σ +
      C.covariantRiemann x α ν σ μ = 0 := by
  rw [covariantRiemann_formula, covariantRiemann_formula, covariantRiemann_formula,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hb := C.riemann_bianchi x a σ μ ν
  have hmul : C.g x α a * (C.riemann x a σ μ ν + C.riemann x a μ ν σ +
      C.riemann x a ν σ μ) = 0 := by rw [hb, mul_zero]
  linarith

/-- A locally constant metric has vanishing covariant curvature components. -/
lemma covariantRiemann_const {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (ρ σ μ ν : Fin n) :
    C.covariantRiemann x ρ σ μ ν = 0 := by
  rw [covariantRiemann_formula]
  simp [C.riemann_const x hg]

private lemma coordDeriv_coordDeriv_g {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x)
    (α σ p q : Fin n) :
    coordDeriv p (coordDeriv q (fun z => C.g z α σ)) x =
      (∑ β, coordDeriv p (fun y => C.christoffel y β q α) x * C.g x β σ)
        + (∑ β, coordDeriv p (fun y => C.christoffel y β q σ) x * C.g x α β)
        + (∑ β, ∑ γ, C.christoffel x β q α * C.christoffel x γ p β * C.g x γ σ)
        + (∑ β, ∑ γ, C.christoffel x β q α * C.christoffel x γ p σ * C.g x β γ)
        + (∑ β, ∑ γ, C.christoffel x β q σ * C.christoffel x γ p α * C.g x γ β)
        + (∑ β, ∑ γ, C.christoffel x β q σ * C.christoffel x γ p β * C.g x α γ) := by
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => C.g y i j) x :=
    fun i j => (hgC2 i j).differentiableAt two_ne_zero
  have hmc_nhds := C.coordDeriv_g_eq_nhds hdom α σ q
  rw [coordDeriv_congr_nhds p x hmc_nhds]
  have h1 : DifferentiableAt ℝ (fun y => ∑ β, C.christoffel y β q α * C.g y β σ) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q α).mul (hgD β σ)
  have h2 : DifferentiableAt ℝ (fun y => ∑ β, C.christoffel y β q σ * C.g y α β) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q σ).mul (hgD α β)
  rw [coordDeriv_add p x (slice_differentiableAt p h1) (slice_differentiableAt p h2),
    coordDeriv_sum p (fun β y => C.christoffel y β q α * C.g y β σ) x
      (fun β => slice_differentiableAt p ((hΓD β q α).fun_mul (hgD β σ))),
    coordDeriv_sum p (fun β y => C.christoffel y β q σ * C.g y α β) x
      (fun β => slice_differentiableAt p ((hΓD β q σ).fun_mul (hgD α β)))]
  have hm1 : ∀ β, coordDeriv p (fun y => C.christoffel y β q α * C.g y β σ) x =
      coordDeriv p (fun y => C.christoffel y β q α) x * C.g x β σ +
        C.christoffel x β q α * ((∑ γ, C.christoffel x γ p β * C.g x γ σ) +
          ∑ γ, C.christoffel x γ p σ * C.g x β γ) := fun β => by
    rw [coordDeriv_mul p x (slice_differentiableAt p (hΓD β q α))
      (slice_differentiableAt p (hgD β σ)), C.coordDeriv_g_eq (mem_of_mem_nhds hdom) p β σ]
  have hm2 : ∀ β, coordDeriv p (fun y => C.christoffel y β q σ * C.g y α β) x =
      coordDeriv p (fun y => C.christoffel y β q σ) x * C.g x α β +
        C.christoffel x β q σ * ((∑ γ, C.christoffel x γ p α * C.g x γ β) +
          ∑ γ, C.christoffel x γ p β * C.g x α γ) := fun β => by
    rw [coordDeriv_mul p x (slice_differentiableAt p (hΓD β q σ))
      (slice_differentiableAt p (hgD α β)), C.coordDeriv_g_eq (mem_of_mem_nhds hdom) p α β]
  simp_rw [hm1, hm2, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  ring

private lemma sum_swap_metric {n : ℕ} (w : Fin n → ℝ) (A B : Fin n → Fin n → ℝ) :
    (∑ β, ∑ γ, A β γ * B γ β * w γ) = ∑ β, w β * ∑ γ, B β γ * A γ β := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by ring

private lemma sum_cross_metric {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ)
    (A B : Fin n → ℝ) (hg : ∀ a b, g a b = g b a) :
    (∑ β, ∑ γ, A β * B γ * g β γ) = ∑ β, ∑ γ, B β * A γ * g γ β := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by rw [hg γ β]; ring

/-- Antisymmetry of the covariant coordinate Riemann components in their first index pair
(`R_{ασμν} = -R_{σαμν}`), derived from Schwarz mixed-derivative symmetry on a `C²` metric field
over an open neighborhood of the regular domain. -/
lemma covariantRiemann_skew_first {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν = -C.covariantRiemann x σ α μ ν := by
  have hcomm : coordDeriv μ (coordDeriv ν (fun z => C.g z α σ)) x -
      coordDeriv ν (coordDeriv μ (fun z => C.g z α σ)) x = 0 := by
    rw [coordDeriv_comm μ ν (hgC2 α σ)]; ring
  rw [coordDeriv_coordDeriv_g C hdom hgC2 hΓD α σ μ ν,
    coordDeriv_coordDeriv_g C hdom hgC2 hΓD α σ ν μ] at hcomm
  rw [sum_cross_metric (C.g x) (fun β => C.christoffel x β ν α) (fun γ => C.christoffel x γ μ σ)
    (C.symm x), sum_cross_metric (C.g x) (fun β => C.christoffel x β μ α)
    (fun γ => C.christoffel x γ ν σ) (C.symm x)] at hcomm
  have hs_sym : ∀ γ, C.g x γ σ = C.g x σ γ := fun γ => C.symm x γ σ
  simp_rw [hs_sym] at hcomm
  rw [sum_swap_metric (fun β => C.g x σ β) (fun β γ => C.christoffel x β ν α)
    (fun γ β => C.christoffel x γ μ β),
    sum_swap_metric (fun β => C.g x σ β) (fun β γ => C.christoffel x β μ α)
    (fun γ β => C.christoffel x γ ν β),
    sum_swap_metric (fun β => C.g x α β) (fun β γ => C.christoffel x β ν σ)
    (fun γ β => C.christoffel x γ μ β),
    sum_swap_metric (fun β => C.g x α β) (fun β γ => C.christoffel x β μ σ)
    (fun γ β => C.christoffel x γ ν β)] at hcomm
  have htarget : C.covariantRiemann x α σ μ ν + C.covariantRiemann x σ α μ ν = 0 := by
    rw [covariantRiemann_formula, covariantRiemann_formula]
    simp_rw [C.riemann_formula, Finset.sum_sub_distrib, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∀ f : Fin n → ℝ,
        (∑ β, C.g x σ β * f β) = ∑ β, f β * C.g x σ β := fun f =>
      Finset.sum_congr rfl fun β _ => by ring
    have ha1 : ∀ f : Fin n → ℝ,
        (∑ β, C.g x α β * f β) = ∑ β, f β * C.g x α β := fun f =>
      Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hs1 (fun β => coordDeriv μ (fun y => C.christoffel y β ν α) x),
      hs1 (fun β => coordDeriv ν (fun y => C.christoffel y β μ α) x),
      ha1 (fun β => coordDeriv μ (fun y => C.christoffel y β ν σ) x),
      ha1 (fun β => coordDeriv ν (fun y => C.christoffel y β μ σ) x)]
    linarith [hcomm]
  linarith

/-!

### A.1. Bridge to the algebraic Riemann tensor

For a `C²` coordinate metric on an open neighborhood of the regular domain with differentiable
Christoffel symbols, first-pair antisymmetry combines with last-pair antisymmetry and the algebraic
first Bianchi identity via `RiemannTensor.ofSkew` to build an unconditional `RiemannTensor`.

-/

/-- Algebraic `RiemannTensor` constructed from a `C²` coordinate metric on a regular
neighborhood with differentiable Christoffel symbols, deriving pair symmetry automatically via
`RiemannTensor.ofSkew`. -/
noncomputable def toRiemannTensorOfContDiff {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x) :
    RiemannTensor n :=
  RiemannTensor.ofSkew (C.covariantRiemann x)
    (C.covariantRiemann_skew_first hdom hgC2 hΓD)
    (C.covariantRiemann_skew_last x)
    (C.covariantRiemann_bianchi x)

/-- Component projection of `toRiemannTensorOfContDiff`. -/
@[simp]
lemma toRiemannTensorOfContDiff_comp {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x)
    (i j k l : Fin n) :
    (C.toRiemannTensorOfContDiff hdom hgC2 hΓD).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- Pair-exchange symmetry `R_{ασμν} = R_{μνασ}` for the covariant coordinate Riemann tensor of a
regular `C²` metric. -/
lemma covariantRiemann_pair_symm {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν = C.covariantRiemann x μ ν α σ :=
  (C.toRiemannTensorOfContDiff hdom hgC2 hΓD).pair_symm α σ μ ν

/-- Algebraic `RiemannTensor` formed from the covariant coordinate curvature at a point, given pair
symmetry and the first Bianchi identity. -/
noncomputable def toRiemannTensor {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hpair : ∀ i j k l, C.covariantRiemann x i j k l = C.covariantRiemann x k l i j)
    (hbianchi : ∀ i j k l, C.covariantRiemann x i j k l + C.covariantRiemann x i k l j +
      C.covariantRiemann x i l j k = 0) : RiemannTensor n where
  comp := C.covariantRiemann x
  skew_last := fun i j k l => C.covariantRiemann_skew_last x i j k l
  pair_symm := hpair
  bianchi := hbianchi

/-- Component projection of `toRiemannTensor`. -/
@[simp]
lemma toRiemannTensor_comp {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hpair : ∀ i j k l, C.covariantRiemann x i j k l = C.covariantRiemann x k l i j)
    (hbianchi : ∀ i j k l, C.covariantRiemann x i j k l + C.covariantRiemann x i k l j +
      C.covariantRiemann x i l j k = 0)
    (i j k l : Fin n) :
    (C.toRiemannTensor x hpair hbianchi).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- Algebraic `RiemannTensor` of a locally constant metric. Unlike `RiemannTensor.flat`, this
packages the coordinate-curvature calculation at the point so
`toRiemannTensorOfLocallyConst_eq_flat` identifies it with the flat algebraic model. -/
noncomputable def toRiemannTensorOfLocallyConst {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) : RiemannTensor n :=
  C.toRiemannTensor x
    (fun i j k l => by simp [C.covariantRiemann_const x hg])
    (fun i j k l => by simp [C.covariantRiemann_const x hg])

/-- Component projection of `toRiemannTensorOfLocallyConst`. -/
@[simp]
lemma toRiemannTensorOfLocallyConst_comp {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (i j k l : Fin n) :
    (C.toRiemannTensorOfLocallyConst x hg).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- The algebraic Riemann tensor of a locally constant metric agrees with `RiemannTensor.flat`. -/
lemma toRiemannTensorOfLocallyConst_eq_flat {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorOfLocallyConst x hg = RiemannTensor.flat n := by
  ext i j k l
  rw [toRiemannTensorOfLocallyConst_comp, RiemannTensor.flat_comp, C.covariantRiemann_const x hg]

end CoordinateMetric

end GeneralRelativity
