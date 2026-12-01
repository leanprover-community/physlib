/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Covariant coordinate Riemann curvature

Lowering the first index of the coordinate Riemann tensor and deriving its full covariant symmetry
relations from metric regularity.

## i. Overview

Lowering the first index of the mixed coordinate curvature tensor `R^λ_{σμν}` with the covariant
metric `g_{ρλ}` yields the covariant curvature components `R_{ρσμν} = g_{ρλ} R^λ_{σμν}`. This
covariant tensor automatically satisfies antisymmetry in the last index pair `(μ, ν)` and the first
(algebraic) Bianchi identity. For a `C²` metric evaluated in the interior of the regular domain with
differentiable Christoffel symbols, Schwarz mixed-derivative symmetry of `∂_μ ∂_ν g_{ασ}` yields
antisymmetry in the first index pair, and the cyclic Bianchi identity then implies pair-exchange
symmetry `R_{ρσμν} = R_{μνρσ}`. For a locally constant metric, all covariant components vanish.

## ii. Key results

- `CoordinateMetric.covariantRiemann` : covariant coordinate Riemann components `R_{ρσμν}`.
- `CoordinateMetric.covariantRiemann_formula` : explicit metric-lowering contraction formula.
- `CoordinateMetric.covariantRiemann_skew_last` : antisymmetry in the last index pair.
- `CoordinateMetric.covariantRiemann_first_bianchi` : first (algebraic) Bianchi identity.
- `CoordinateMetric.covariantRiemann_const` : vanishing covariant components for a locally constant
  metric.
- `CoordinateMetric.covariantRiemann_add_swap_eq_comm` : relation between `R_{ασμν} + R_{σαμν}`
  and the commutator of second coordinate partial derivatives of `g_{ασ}`.
- `CoordinateMetric.covariantRiemann_skew_first`, `CoordinateMetric.covariantRiemann_pair_symm` :
  first-pair antisymmetry and pair-exchange symmetry for regular `C²` metrics.

## iii. Table of contents

- A. Covariant coordinate Riemann curvature
  - A.1. First-pair antisymmetry and pair symmetry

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
components `R_{ρσμν}`, directly inheriting last-pair antisymmetry and the first Bianchi identity.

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
lemma covariantRiemann_first_bianchi {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν + C.covariantRiemann x α μ ν σ +
      C.covariantRiemann x α ν σ μ = 0 := by
  rw [covariantRiemann_formula, covariantRiemann_formula, covariantRiemann_formula,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hb := C.riemann_first_bianchi x a σ μ ν
  have hmul : C.g x α a * (C.riemann x a σ μ ν + C.riemann x a μ ν σ +
      C.riemann x a ν σ μ) = 0 := by rw [hb, mul_zero]
  linarith

/-- A locally constant metric has vanishing covariant curvature components. -/
lemma covariantRiemann_const {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (ρ σ μ ν : Fin n) :
    C.covariantRiemann x ρ σ μ ν = 0 := by
  rw [covariantRiemann_formula]
  simp [C.riemann_const x hg]

/-!

### A.1. First-pair antisymmetry and pair symmetry

Differentiating the metric-compatibility relation once more expresses `∂_p ∂_q g_{ασ}` in terms of
Christoffel derivatives and quadratic products; the symmetric quadratic cross-terms cancel in
`∂_μ ∂_ν g_{ασ} - ∂_ν ∂_μ g_{ασ} = R_{ασμν} + R_{σαμν}`, so Schwarz symmetry yields first-pair
antisymmetry and pair-exchange symmetry follows from the algebraic first Bianchi identity.

-/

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
  rw [coordDeriv_congr_nhds p x (C.metric_compatibility_nhds hdom α σ q)]
  have h1 : DifferentiableAt ℝ (fun y => ∑ β, C.christoffel y β q α * C.g y β σ) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q α).mul (hgD β σ)
  have h2 : DifferentiableAt ℝ (fun y => ∑ β, C.christoffel y β q σ * C.g y α β) x :=
    DifferentiableAt.fun_sum fun β _ => (hΓD β q σ).mul (hgD α β)
  rw [coordDeriv_add p x (slice_differentiableAt p h1) (slice_differentiableAt p h2),
    coordDeriv_sum p (fun β y => C.christoffel y β q α * C.g y β σ) x
      (fun β => slice_differentiableAt p ((hΓD β q α).fun_mul (hgD β σ))),
    coordDeriv_sum p (fun β y => C.christoffel y β q σ * C.g y α β) x
      (fun β => slice_differentiableAt p ((hΓD β q σ).fun_mul (hgD α β)))]
  have hm : ∀ (β a b c : Fin n),
      coordDeriv p (fun y => C.christoffel y β q a * C.g y b c) x =
        coordDeriv p (fun y => C.christoffel y β q a) x * C.g x b c +
          C.christoffel x β q a * ((∑ γ, C.christoffel x γ p b * C.g x γ c) +
            ∑ γ, C.christoffel x γ p c * C.g x b γ) := fun β a b c => by
    rw [coordDeriv_mul p x (slice_differentiableAt p (hΓD β q a))
      (slice_differentiableAt p (hgD b c)), C.metric_compatibility (mem_of_mem_nhds hdom) p b c]
  simp_rw [hm, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  ring

/-- The symmetric sum `R_{ασμν} + R_{σαμν}` equals the commutator
`∂_μ ∂_ν g_{ασ} - ∂_ν ∂_μ g_{ασ}` of second coordinate partial derivatives of the metric. -/
lemma covariantRiemann_add_swap_eq_comm {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν + C.covariantRiemann x σ α μ ν =
      coordDeriv μ (coordDeriv ν (fun z => C.g z α σ)) x -
        coordDeriv ν (coordDeriv μ (fun z => C.g z α σ)) x := by
  have sum_swap : ∀ (w : Fin n → ℝ) (A B : Fin n → Fin n → ℝ),
      (∑ β, ∑ γ, A β γ * B γ β * w γ) = ∑ β, w β * ∑ γ, B β γ * A γ β := fun w A B => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  have sum_cross : ∀ (A B : Fin n → ℝ),
      (∑ β, ∑ γ, A β * B γ * C.g x β γ) = ∑ β, ∑ γ, B β * A γ * C.g x γ β := fun A B => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by
      rw [C.symm x γ β]; ring
  rw [coordDeriv_coordDeriv_g C hdom hgC2 hΓD α σ μ ν,
    coordDeriv_coordDeriv_g C hdom hgC2 hΓD α σ ν μ,
    sum_cross (fun β => C.christoffel x β ν α) (fun γ => C.christoffel x γ μ σ),
    sum_cross (fun β => C.christoffel x β μ α) (fun γ => C.christoffel x γ ν σ)]
  have hs_sym : ∀ γ, C.g x γ σ = C.g x σ γ := fun γ => C.symm x γ σ
  simp_rw [hs_sym]
  rw [sum_swap (fun β => C.g x σ β) (fun β γ => C.christoffel x β ν α)
    (fun γ β => C.christoffel x γ μ β),
    sum_swap (fun β => C.g x σ β) (fun β γ => C.christoffel x β μ α)
    (fun γ β => C.christoffel x γ ν β),
    sum_swap (fun β => C.g x α β) (fun β γ => C.christoffel x β ν σ)
    (fun γ β => C.christoffel x γ μ β),
    sum_swap (fun β => C.g x α β) (fun β γ => C.christoffel x β μ σ)
    (fun γ β => C.christoffel x γ ν β)]
  rw [covariantRiemann_formula, covariantRiemann_formula]
  simp_rw [C.riemann_formula, Finset.sum_sub_distrib, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hr : ∀ (u : Fin n) (f : Fin n → ℝ),
      (∑ β, C.g x u β * f β) = ∑ β, f β * C.g x u β := fun u f =>
    Finset.sum_congr rfl fun β _ => by ring
  simp_rw [hr σ (fun β => coordDeriv μ (fun y => C.christoffel y β ν α) x),
    hr σ (fun β => coordDeriv ν (fun y => C.christoffel y β μ α) x),
    hr α (fun β => coordDeriv μ (fun y => C.christoffel y β ν σ) x),
    hr α (fun β => coordDeriv ν (fun y => C.christoffel y β μ σ) x)]
  ring

/-- Antisymmetry of the covariant coordinate Riemann components in their first index pair
(`R_{ασμν} = -R_{σαμν}`), derived from Schwarz mixed-derivative symmetry on a `C²` metric field
in the interior of the regular domain. -/
lemma covariantRiemann_skew_first {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν = -C.covariantRiemann x σ α μ ν := by
  have hcomm : coordDeriv μ (coordDeriv ν (fun z => C.g z α σ)) x -
      coordDeriv ν (coordDeriv μ (fun z => C.g z α σ)) x = 0 := by
    rw [coordDeriv_comm μ ν (hgC2 α σ)]; ring
  linarith [C.covariantRiemann_add_swap_eq_comm hdom hgC2 hΓD α σ μ ν, hcomm]

/-- Pair-exchange symmetry `R_{ασμν} = R_{μνασ}` for the covariant coordinate Riemann tensor of a
`C²` metric in the interior of the regular domain. -/
lemma covariantRiemann_pair_symm {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν = C.covariantRiemann x μ ν α σ := by
  have hs1 := C.covariantRiemann_skew_first hdom hgC2 hΓD
  have hs2 := C.covariantRiemann_skew_last x
  have hb := C.covariantRiemann_first_bianchi x
  linarith [hb α σ μ ν, hb σ α μ ν, hb μ ν α σ, hb ν μ α σ,
    hs1 σ α μ ν, hs1 ν μ α σ, hs2 μ α σ ν, hs1 μ α ν σ,
    hs1 ν α σ μ, hs1 μ σ ν α, hs1 ν σ μ α, hs2 σ ν μ α]

end CoordinateMetric

end GeneralRelativity
