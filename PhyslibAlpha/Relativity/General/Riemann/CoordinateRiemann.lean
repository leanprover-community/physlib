/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import PhyslibAlpha.Relativity.General.Riemann.Basic
public import PhyslibAlpha.Relativity.General.Riemann.Christoffel
import Mathlib.Tactic.Ring

/-!

# Coordinate Riemann curvature and algebraic bridge

Coordinate Riemann curvature tensor from Christoffel symbols, its evaluation from closed-form
connection coefficients, and metric lowering to the algebraic `RiemannTensor`.

## i. Overview

The coordinate Riemann curvature tensor uses the commutator convention
`[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`, giving
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`.
Lowering the first index with the metric (`R_{ρσμν} = g_{ρλ} R^λ_{σμν}`) matches the covariant
index convention of `RiemannTensor` in `Basic.lean`.

Two ways to evaluate curvature are provided:
- `riemannOfConnection` evaluates the curvature directly from supplied connection coefficients `G`
  and coordinate partial derivatives `dG`, useful when closed-form Christoffel symbols are simpler
  than differentiating the metric contraction.
- `CoordinateMetric.riemann` computes the curvature directly from `CoordinateMetric.christoffel`.

## ii. Key results

- `riemannOfConnection`, `riemannOfConnection_formula`, `riemannOfConnection_congr`,
  `riemannOfConnection_skew_last`, `riemannOfConnection_zero` : curvature from explicit connection
  coefficients and their partial derivatives.
- `CoordinateMetric.riemann`, `CoordinateMetric.riemann_formula`,
  `CoordinateMetric.riemann_skew_last` : coordinate Riemann tensor of a `CoordinateMetric`.
- `CoordinateMetric.riemann_eq_riemannOfConnection`, `CoordinateMetric.riemann_of_connection`,
  `CoordinateMetric.riemann_of_connection_eventuallyEq` : evaluation via closed-form connection
  expressions matching locally at the point.
- `CoordinateMetric.riemann_const` : vanishing curvature for a locally constant metric.
- `CoordinateMetric.loweredRiemann`, `CoordinateMetric.loweredRiemann_skew_last`,
  `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensorConst`,
  `CoordinateMetric.toRiemannTensorConst_eq_flat` : bridge to the covariant algebraic
  `RiemannTensor`.

## iii. Table of contents

- A. Curvature from explicit connection coefficients
- B. Coordinate Riemann curvature of a metric
  - B.1. Agreement with closed-form connection expressions
  - B.2. Locally constant metrics
- C. Bridge to the algebraic Riemann tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=72). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open CoordinateCurvature

/-!

## A. Curvature from explicit connection coefficients

Evaluating `R^ρ_{σμν}` directly from connection coefficients `G` and their partial derivatives
`dG` avoids differentiating sums of inverse-metric products when closed-form Christoffel symbols
are known.

-/

/-- The mixed-index Riemann curvature tensor evaluated from connection coefficients `G` and their
coordinate partial derivatives `dG` (`dG α x ρ ν σ = ∂_α Γ^ρ_{νσ}`):
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemannOfConnection {n : ℕ}
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) : ℝ :=
  dG μ x ρ ν σ - dG ν x ρ μ σ
    + ∑ l, (G x ρ μ l * G x l ν σ - G x ρ ν l * G x l μ σ)

/-- Explicit formula for `riemannOfConnection`. -/
lemma riemannOfConnection_formula {n : ℕ}
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemannOfConnection G dG x ρ σ μ ν =
      dG μ x ρ ν σ - dG ν x ρ μ σ
        + ∑ l, (G x ρ μ l * G x l ν σ - G x ρ ν l * G x l μ σ) :=
  rfl

/-- `riemannOfConnection` depends only on the connection coefficients at `x` and the two
partial derivatives `∂_μ Γ^ρ_{νσ}` and `∂_ν Γ^ρ_{μσ}` at `x`. -/
lemma riemannOfConnection_congr {n : ℕ}
    {G G' : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {dG dG' : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n)
    (hG : ∀ a b c, G x a b c = G' x a b c)
    (hd1 : dG μ x ρ ν σ = dG' μ x ρ ν σ) (hd2 : dG ν x ρ μ σ = dG' ν x ρ μ σ) :
    riemannOfConnection G dG x ρ σ μ ν = riemannOfConnection G' dG' x ρ σ μ ν := by
  simp only [riemannOfConnection, hG, hd1, hd2]

/-- `riemannOfConnection` is antisymmetric in the last two curvature indices `(μ, ν)`:
`R^ρ_{σμν} = -R^ρ_{σνμ}`. -/
lemma riemannOfConnection_skew_last {n : ℕ}
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemannOfConnection G dG x ρ σ μ ν = -riemannOfConnection G dG x ρ σ ν μ := by
  have hsum : (∑ l, (G x ρ μ l * G x l ν σ - G x ρ ν l * G x l μ σ)) =
      -(∑ l, (G x ρ ν l * G x l μ σ - G x ρ μ l * G x l ν σ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [riemannOfConnection_formula, riemannOfConnection_formula, hsum]
  ring

/-- Vanishing curvature when both connection coefficients and their derivatives vanish. -/
@[simp]
lemma riemannOfConnection_zero {n : ℕ} (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemannOfConnection (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0) x ρ σ μ ν = 0 := by
  simp [riemannOfConnection]

namespace CoordinateMetric

/-!

## B. Coordinate Riemann curvature of a metric

Differentiating `C.christoffel` gives the mixed-index Riemann tensor `R^ρ_{σμν}` of the
coordinate metric `C` in the commutator convention `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`.

-/

/-- Coordinate Riemann curvature tensor of a metric `C` in mixed-index form
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemann {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) : ℝ :=
  coordDeriv μ (fun y => C.christoffel y ρ ν σ) x
    - coordDeriv ν (fun y => C.christoffel y ρ μ σ) x
    + ∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
          - C.christoffel x ρ ν l * C.christoffel x l μ σ)

/-- Explicit coordinate-derivative formula for `C.riemann`. -/
lemma riemann_formula {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν =
      coordDeriv μ (fun y => C.christoffel y ρ ν σ) x
        - coordDeriv ν (fun y => C.christoffel y ρ μ σ) x
        + ∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
              - C.christoffel x ρ ν l * C.christoffel x l μ σ) :=
  rfl

/-- Expressing `C.riemann` directly as `riemannOfConnection` with the partial derivatives of
`C.christoffel`. -/
lemma riemann_eq_riemannOfConnection {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν =
      riemannOfConnection C.christoffel
        (fun α y a b c => coordDeriv α (fun z => C.christoffel z a b c) y)
        x ρ σ μ ν :=
  rfl

/-- Antisymmetry of `C.riemann` in its final index pair: `R^ρ_{σμν} = -R^ρ_{σνμ}`. -/
lemma riemann_skew_last {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν = -C.riemann x ρ σ ν μ := by
  rw [C.riemann_eq_riemannOfConnection, C.riemann_eq_riemannOfConnection]
  exact riemannOfConnection_skew_last _ _ x ρ σ μ ν

/-!

### B.1. Agreement with closed-form connection expressions

When the Christoffel symbols of `C` match closed-form expressions `G` at a point (or in a
neighborhood) and share the two required coordinate partial derivatives `∂_μ Γ^ρ_{νσ}` and
`∂_ν Γ^ρ_{μσ}` at that point, `C.riemann` agrees with `riemannOfConnection G dG`.

-/

/-- Evaluate `C.riemann` via `riemannOfConnection` given pointwise identification of the
connection coefficients at `x` and of the two partial derivatives `∂_μ Γ^ρ_{νσ}` and
`∂_ν Γ^ρ_{μσ}`. -/
lemma riemann_of_connection {n : ℕ} (C : CoordinateMetric n)
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n)
    (hG : ∀ a b c, C.christoffel x a b c = G x a b c)
    (hd1 : coordDeriv μ (fun y => C.christoffel y ρ ν σ) x = dG μ x ρ ν σ)
    (hd2 : coordDeriv ν (fun y => C.christoffel y ρ μ σ) x = dG ν x ρ μ σ) :
    C.riemann x ρ σ μ ν = riemannOfConnection G dG x ρ σ μ ν := by
  rw [C.riemann_eq_riemannOfConnection]
  exact riemannOfConnection_congr x ρ σ μ ν hG hd1 hd2

/-- Evaluate `C.riemann` via `riemannOfConnection` when `C.christoffel` agrees with `G` at `x`
and in a neighborhood for the differentiated components `(ρ, ν, σ)` and `(ρ, μ, σ)`, with
derivatives given by `dG`. -/
lemma riemann_of_connection_eventuallyEq {n : ℕ} (C : CoordinateMetric n)
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n)
    (hG : ∀ a b c, C.christoffel x a b c = G x a b c)
    (h1_eq : (fun y => C.christoffel y ρ ν σ) =ᶠ[nhds x] fun y => G y ρ ν σ)
    (h2_eq : (fun y => C.christoffel y ρ μ σ) =ᶠ[nhds x] fun y => G y ρ μ σ)
    (hd1 : coordDeriv μ (fun y => G y ρ ν σ) x = dG μ x ρ ν σ)
    (hd2 : coordDeriv ν (fun y => G y ρ μ σ) x = dG ν x ρ μ σ) :
    C.riemann x ρ σ μ ν = riemannOfConnection G dG x ρ σ μ ν :=
  C.riemann_of_connection G dG x ρ σ μ ν hG
    (by rw [coordDeriv_congr_nhds μ x h1_eq, hd1])
    (by rw [coordDeriv_congr_nhds ν x h2_eq, hd2])

/-!

### B.2. Locally constant metrics

A locally constant metric has identically zero Christoffel symbols in a neighborhood of the
point, so its coordinate Riemann curvature vanishes there.

-/

/-- A locally constant metric has zero coordinate Riemann curvature at that point. -/
lemma riemann_const {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν = 0 := by
  have hnhds : ∀ᶠ y in nhds x, C.g y = C.g x ∧ ∀ᶠ z in nhds y, C.g z = C.g x :=
    hg.and hg.eventually_nhds
  have hc : ∀ a b c, (fun y => C.christoffel y a b c) =ᶠ[nhds x] fun _ => 0 := fun a b c =>
    hnhds.mono fun y ⟨hy, hz⟩ =>
      C.christoffel_const y (hz.mono fun _ hzx => hzx.trans hy.symm) a b c
  rw [C.riemann_of_connection_eventuallyEq (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0)
    x ρ σ μ ν (fun a b c => (hc a b c).eq_of_nhds) (hc ρ ν σ) (hc ρ μ σ)
    (coordDeriv_const μ 0 x) (coordDeriv_const ν 0 x),
    riemannOfConnection_zero]

/-!

## C. Bridge to the algebraic Riemann tensor

Lowering the first index of `C.riemann` via `R_{ρσμν} = g_{ρλ} R^λ_{σμν}` produces covariant
components with last-pair antisymmetry; paired with pair symmetry and the first Bianchi identity,
these form a covariant `RiemannTensor n`.

-/

/-- Covariant coordinate Riemann curvature components obtained by lowering the first index with
the metric: `R_{ρσμν} = g_{ρλ} R^λ_{σμν}`. -/
noncomputable def loweredRiemann {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) : ℝ :=
  ∑ a, C.g x ρ a * C.riemann x a σ μ ν

/-- Covariant coordinate Riemann components are antisymmetric in the last index pair:
`R_{ρσμν} = -R_{ρσνμ}`. -/
lemma loweredRiemann_skew_last {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (ρ σ μ ν : Fin n) :
    C.loweredRiemann x ρ σ μ ν = -C.loweredRiemann x ρ σ ν μ := by
  simp only [loweredRiemann, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [C.riemann_skew_last]
  ring

/-- Algebraic `RiemannTensor n` formed from the lowered coordinate curvature at `x`, given pair
symmetry and the first Bianchi identity. -/
noncomputable def toRiemannTensor {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hpair : ∀ i j k l, C.loweredRiemann x i j k l = C.loweredRiemann x k l i j)
    (hbianchi : ∀ i j k l, C.loweredRiemann x i j k l + C.loweredRiemann x i k l j +
      C.loweredRiemann x i l j k = 0) : RiemannTensor n where
  comp := C.loweredRiemann x
  skew_last := fun i j k l => C.loweredRiemann_skew_last x i j k l
  pair_symm := hpair
  bianchi := hbianchi

/-- A locally constant metric has vanishing lowered curvature components. -/
lemma loweredRiemann_const {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (ρ σ μ ν : Fin n) :
    C.loweredRiemann x ρ σ μ ν = 0 := by
  simp [loweredRiemann, C.riemann_const x hg]

/-- Unconditional algebraic `RiemannTensor n` of a locally constant metric. -/
noncomputable def toRiemannTensorConst {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) : RiemannTensor n :=
  C.toRiemannTensor x
    (fun i j k l => by simp [C.loweredRiemann_const x hg])
    (fun i j k l => by simp [C.loweredRiemann_const x hg])

/-- The algebraic Riemann tensor of a locally constant metric is the flat curvature tensor. -/
lemma toRiemannTensorConst_eq_flat {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorConst x hg = RiemannTensor.flat n := by
  ext i j k l
  simp [toRiemannTensorConst, toRiemannTensor, C.loweredRiemann_const x hg]

end CoordinateMetric

end GeneralRelativity
