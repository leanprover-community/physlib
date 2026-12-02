/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.General.RiemannOfConnection

/-!

# Coordinate Riemann curvature

Mixed-index Riemann curvature tensor of a coordinate metric field.

## i. Overview

Using the commutator convention `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`, the coordinate Riemann
curvature tensor of a metric field is
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`.
In explicit spacetimes, Christoffel symbols and their analytic derivatives are often evaluated in
closed form rather than by differentiating the metric directly; whenever analytic connection
expressions match the metric's Christoffel symbols locally, `CoordinateMetric.riemann` reduces
directly to `riemannOfConnection`. For a locally constant metric, all curvature components vanish.

## ii. Key results

- `CoordinateMetric.riemann` : mixed-index Riemann curvature tensor of a coordinate metric.
- `CoordinateMetric.riemann_formula` : explicit coordinate-derivative expression.
- `CoordinateMetric.riemann_eq_riemannOfConnection` : identification with `riemannOfConnection`.
- `CoordinateMetric.riemann_skew_last` : antisymmetry in the last two curvature indices.
- `CoordinateMetric.riemann_first_bianchi` : first (algebraic) Bianchi identity from Christoffel
  symmetry.
- `CoordinateMetric.riemann_eq_riemannOfConnection_of_eq`,
  `CoordinateMetric.riemann_eq_riemannOfConnection_of_eventuallyEq` : agreement with analytic
  connection expressions.
- `CoordinateMetric.riemann_const` : vanishing curvature for a locally constant metric.

## iii. Table of contents

- A. Coordinate Riemann curvature of a metric
  - A.1. Agreement with closed-form connection expressions
  - A.2. Locally constant metrics

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=83). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open CoordinateCurvature

namespace CoordinateMetric

/-!

## A. Coordinate Riemann curvature of a metric

Differentiating the Levi-Civita Christoffel symbols gives the mixed-index Riemann tensor
`R^ρ_{σμν}` in the commutator convention `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`.

-/

/-- Coordinate Riemann curvature tensor of a metric in mixed-index form:
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemann {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) : ℝ :=
  coordDeriv μ (fun y => C.christoffel y ρ ν σ) x
    - coordDeriv ν (fun y => C.christoffel y ρ μ σ) x
    + ∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
          - C.christoffel x ρ ν l * C.christoffel x l μ σ)

/-- Explicit coordinate-derivative formula for the coordinate Riemann tensor. -/
lemma riemann_formula {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν =
      coordDeriv μ (fun y => C.christoffel y ρ ν σ) x
        - coordDeriv ν (fun y => C.christoffel y ρ μ σ) x
        + ∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
              - C.christoffel x ρ ν l * C.christoffel x l μ σ) :=
  rfl

/-- The coordinate Riemann tensor equals `riemannOfConnection` evaluated at the metric's
Christoffel symbols and their coordinate partial derivatives. -/
lemma riemann_eq_riemannOfConnection {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν =
      riemannOfConnection (C.christoffel x)
        (fun α a b c => coordDeriv α (fun z => C.christoffel z a b c) x)
        ρ σ μ ν :=
  rfl

/-- Antisymmetry of the coordinate Riemann tensor in its last two curvature indices:
`R^ρ_{σμν} = -R^ρ_{σνμ}`. -/
lemma riemann_skew_last {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν = -C.riemann x ρ σ ν μ := by
  rw [C.riemann_eq_riemannOfConnection, C.riemann_eq_riemannOfConnection]
  exact riemannOfConnection_skew_last _ _ ρ σ μ ν

/-- Algebraic first Bianchi identity for the coordinate Riemann tensor:
`R^ρ_{σμν} + R^ρ_{μνσ} + R^ρ_{νσμ} = 0`, following from symmetry of the Christoffel symbols in
their lower indices. -/
lemma riemann_first_bianchi {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν + C.riemann x ρ μ ν σ + C.riemann x ρ ν σ μ = 0 := by
  simp_rw [C.riemann_eq_riemannOfConnection]
  exact riemannOfConnection_first_bianchi (C.christoffel x)
    (fun α a b c => coordDeriv α (fun z => C.christoffel z a b c) x)
    ρ σ μ ν (fun k i j => C.christoffel_symm x k i j)
    (fun α k i j => coordDeriv_congr α x (fun y => C.christoffel_symm y k i j))

/-!

### A.1. Agreement with closed-form connection expressions

When the Christoffel symbols of a metric agree with closed-form connection expressions at or near
a coordinate point, the coordinate Riemann tensor can be evaluated directly from
`riemannOfConnection` using analytic derivatives rather than re-differentiating `g_{ij}`.

-/

/-- The coordinate Riemann tensor agrees with `riemannOfConnection` when the connection
coefficients match at the evaluation point and the two partial derivatives `∂_μ Γ^ρ_{νσ}` and
`∂_ν Γ^ρ_{μσ}` take the supplied values there. -/
lemma riemann_eq_riemannOfConnection_of_eq {n : ℕ} (C : CoordinateMetric n)
    (Γ : Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n)
    (hΓ : ∀ a b c, C.christoffel x a b c = Γ a b c)
    (hd1 : coordDeriv μ (fun y => C.christoffel y ρ ν σ) x = dΓ μ ρ ν σ)
    (hd2 : coordDeriv ν (fun y => C.christoffel y ρ μ σ) x = dΓ ν ρ μ σ) :
    C.riemann x ρ σ μ ν = riemannOfConnection Γ dΓ ρ σ μ ν := by
  rw [C.riemann_eq_riemannOfConnection]
  exact riemannOfConnection_congr ρ σ μ ν hΓ hd1 hd2

/-- The coordinate Riemann tensor agrees with `riemannOfConnection` when the connection
coefficients match at the evaluation point, the differentiated components agree in a neighborhood of
that point, and their partial derivatives equal the supplied values there. -/
lemma riemann_eq_riemannOfConnection_of_eventuallyEq {n : ℕ} (C : CoordinateMetric n)
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n)
    (hG : ∀ a b c, C.christoffel x a b c = G x a b c)
    (h1_eq : (fun y => C.christoffel y ρ ν σ) =ᶠ[nhds x] fun y => G y ρ ν σ)
    (h2_eq : (fun y => C.christoffel y ρ μ σ) =ᶠ[nhds x] fun y => G y ρ μ σ)
    (hd1 : coordDeriv μ (fun y => G y ρ ν σ) x = dΓ μ ρ ν σ)
    (hd2 : coordDeriv ν (fun y => G y ρ μ σ) x = dΓ ν ρ μ σ) :
    C.riemann x ρ σ μ ν = riemannOfConnection (G x) dΓ ρ σ μ ν :=
  C.riemann_eq_riemannOfConnection_of_eq (G x) dΓ x ρ σ μ ν hG
    (by rw [coordDeriv_congr_nhds μ x h1_eq, hd1])
    (by rw [coordDeriv_congr_nhds ν x h2_eq, hd2])

/-!

### A.2. Locally constant metrics

A locally constant metric has identically zero Christoffel symbols in a neighborhood of the
point, so its coordinate Riemann curvature vanishes there.

-/

/-- If the metric is constant in a neighborhood of a coordinate point, its coordinate Riemann
curvature vanishes there. -/
lemma riemann_const {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (ρ σ μ ν : Fin n) :
    C.riemann x ρ σ μ ν = 0 := by
  have hc := fun a b c => C.christoffel_eventuallyEq_zero_of_const x hg a b c
  rw [C.riemann_eq_riemannOfConnection_of_eventuallyEq (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
    x ρ σ μ ν (fun a b c => (hc a b c).eq_of_nhds) (hc ρ ν σ) (hc ρ μ σ)
    (coordDeriv_const μ 0 x) (coordDeriv_const ν 0 x),
    riemannOfConnection_zero]

end CoordinateMetric

end GeneralRelativity
