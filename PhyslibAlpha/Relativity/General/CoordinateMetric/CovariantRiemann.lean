/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
import PhyslibAlpha.Relativity.General.Riemann.Basic
import Mathlib.Tactic.Ring

/-!

# Covariant coordinate Riemann curvature

Lowering the first index of the coordinate Riemann tensor and deriving its full covariant symmetry
relations from metric regularity.

## i. Overview

Lowering the first index of the mixed coordinate curvature tensor `R^λ_{σμν}` with the covariant
metric `g_{ρλ}` yields the covariant curvature components `R_{ρσμν} = g_{ρλ} R^λ_{σμν}`. This
covariant tensor automatically satisfies antisymmetry in the last index pair `(μ, ν)` and the first
(algebraic) Bianchi identity. For a `C²` metric evaluated in the interior of the regular domain,
Schwarz mixed-derivative symmetry of `∂_μ ∂_ν g_{ασ}` yields antisymmetry in the first index
pair, and the cyclic Bianchi identity then implies pair-exchange symmetry `R_{ρσμν} = R_{μνρσ}`.
For a locally constant metric, all covariant components vanish.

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
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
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
  rw [← mul_add, ← mul_add, hb, mul_zero]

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

/-- The symmetric sum `R_{ασμν} + R_{σαμν}` equals the commutator
`∂_μ ∂_ν g_{ασ} - ∂_ν ∂_μ g_{ασ}` of second coordinate partial derivatives of the metric. -/
lemma covariantRiemann_add_swap_eq_comm {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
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
  rw [coordDeriv_coordDeriv_g C hdom hgC2 α σ μ ν,
    coordDeriv_coordDeriv_g C hdom hgC2 α σ ν μ,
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
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (C.g x _ _)]
  ring

/-- Antisymmetry of the covariant coordinate Riemann components in their first index pair
(`R_{ασμν} = -R_{σαμν}`), derived from Schwarz mixed-derivative symmetry on a `C²` metric field
in the interior of the regular domain. -/
lemma covariantRiemann_skew_first {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν = -C.covariantRiemann x σ α μ ν := by
  have hcomm : coordDeriv μ (coordDeriv ν (fun z => C.g z α σ)) x -
      coordDeriv ν (coordDeriv μ (fun z => C.g z α σ)) x = 0 := by
    rw [coordDeriv_comm μ ν (hgC2 α σ)]; ring
  have hadd := C.covariantRiemann_add_swap_eq_comm hdom hgC2 α σ μ ν
  rw [hcomm] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

/-- Pair-exchange symmetry `R_{ασμν} = R_{μνασ}` for the covariant coordinate Riemann tensor of a
`C²` metric in the interior of the regular domain. -/
lemma covariantRiemann_pair_symm {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (α σ μ ν : Fin n) :
    C.covariantRiemann x α σ μ ν = C.covariantRiemann x μ ν α σ :=
  RiemannTensor.pair_symm_of_skew (C.covariantRiemann x)
    (C.covariantRiemann_skew_first hdom hgC2)
    (C.covariantRiemann_skew_last x)
    (C.covariantRiemann_first_bianchi x) α σ μ ν

end CoordinateMetric

end GeneralRelativity
