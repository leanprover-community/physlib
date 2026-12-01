/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!

# Riemann curvature from connection coefficients

The mixed-index Riemann curvature tensor evaluated directly from connection coefficients and their
coordinate partial derivatives.

## i. Overview

In the commutator convention `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`, the Riemann tensor of a linear
connection with coefficients `Γ^ρ_{νσ}` and partial derivatives `∂_μ Γ^ρ_{νσ}` is
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`.

## ii. Key results

- `riemannOfConnection` : Riemann curvature tensor from explicit connection coefficients and
  their coordinate partial derivatives.
- `riemannOfConnection_formula` : explicit component formula.
- `riemannOfConnection_congr` : congruence in the connection coefficients and required partial
  derivatives.
- `riemannOfConnection_skew_last` : antisymmetry in the last two curvature indices.
- `riemannOfConnection_zero` : vanishing curvature for vanishing connection data.

## iii. Table of contents

- A. Curvature from explicit connection coefficients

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

/-!

## A. Curvature from explicit connection coefficients

Evaluating `R^ρ_{σμν}` directly from closed-form connection coefficients and their partial
derivatives avoids differentiating sums of inverse-metric products when explicit Christoffel
formulas are known.

-/

/-- Mixed-index Riemann curvature tensor evaluated from connection coefficients and their
coordinate partial derivatives:
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`.
This auxiliary form separates the algebraic curvature assembly from metric-based differentiation so
spacetimes with closed-form Christoffel symbols do not need to re-differentiate the inverse-metric
contraction. -/
noncomputable def riemannOfConnection {n : ℕ}
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) : ℝ :=
  dG μ x ρ ν σ - dG ν x ρ μ σ
    + ∑ l, (G x ρ μ l * G x l ν σ - G x ρ ν l * G x l μ σ)

/-- Explicit component formula for `riemannOfConnection`. -/
lemma riemannOfConnection_formula {n : ℕ}
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemannOfConnection G dG x ρ σ μ ν =
      dG μ x ρ ν σ - dG ν x ρ μ σ
        + ∑ l, (G x ρ μ l * G x l ν σ - G x ρ ν l * G x l μ σ) :=
  rfl

/-- `riemannOfConnection` depends only on the connection coefficients at the evaluation point and
the two partial derivatives `∂_μ Γ^ρ_{νσ}` and `∂_ν Γ^ρ_{μσ}` there. -/
lemma riemannOfConnection_congr {n : ℕ}
    {G G' : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {dG dG' : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n)
    (hG : ∀ a b c, G x a b c = G' x a b c)
    (hd1 : dG μ x ρ ν σ = dG' μ x ρ ν σ) (hd2 : dG ν x ρ μ σ = dG' ν x ρ μ σ) :
    riemannOfConnection G dG x ρ σ μ ν = riemannOfConnection G' dG' x ρ σ μ ν := by
  rw [riemannOfConnection_formula, riemannOfConnection_formula, hd1, hd2]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hG ρ μ l, hG l ν σ, hG ρ ν l, hG l μ σ]

/-- Antisymmetry of `riemannOfConnection` in its last two curvature indices:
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

/-- Vanishing curvature when both the connection coefficients and their partial derivatives
vanish. -/
@[simp]
lemma riemannOfConnection_zero {n : ℕ} (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemannOfConnection (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0) x ρ σ μ ν = 0 := by
  rw [riemannOfConnection_formula]
  simp

end GeneralRelativity
