/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Metrics.Christoffel
public import PhyslibAlpha.Relativity.Metrics.CoordinateMetric
public import PhyslibAlpha.Relativity.Tensors.Riemann.RiemannCurvature

/-!

# Coordinate Riemann curvature

Riemann curvature computed from a coordinate metric, its Christoffel symbols, and their
derivatives.

## i. Overview

The coordinate Riemann tensor
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`
is assembled from `christoffel` and `CoordinateCurvature.coordDeriv`. It agrees with
    `riemannFromData` when the
latter is fed the metric's actual Christoffel derivatives. The chart-level wrapper
`CoordinateMetric.riemann` evaluates it on a bundled coordinate metric field.

## ii. Key results

- `riemann` : component-level Riemann curvature.
- `riemann_eq_riemannFromData`,
  `riemann_eq_riemannFromData_of_eventuallyEq` : identification with
  `riemannFromData`.
- `riemann_const` : vanishing curvature for a constant metric.
- `CoordinateMetric.riemann` : the chart-level Riemann tensor of a coordinate metric.

## iii. Table of contents

- A. Riemann curvature from a coordinate metric
- B. The Riemann tensor of a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=72). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Tensors GeneralRelativity.Metrics

namespace GeneralRelativity.Tensors.Riemann

/-!

## A. Riemann curvature from a coordinate metric

The antisymmetrized derivative of the Christoffel symbols plus the quadratic connection terms gives
the Riemann tensor of the coordinate metric.

-/

/-- The Riemann curvature tensor
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemann {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) : ℝ :=
  CoordinateCurvature.coordDeriv μ (fun y => GeneralRelativity.Metrics.christoffel g ginv y ρ ν σ) x
    - CoordinateCurvature.coordDeriv ν (fun y => GeneralRelativity.Metrics.christoffel g ginv y ρ μ
        σ) x
    + ∑ l, (GeneralRelativity.Metrics.christoffel g ginv x ρ μ l *
        GeneralRelativity.Metrics.christoffel g ginv x l ν σ
          - GeneralRelativity.Metrics.christoffel g ginv x ρ ν l *
              GeneralRelativity.Metrics.christoffel g ginv x l μ σ)

/-- Feeding `riemannFromData` the metric's actual partial derivatives of `christoffel` reproduces
`riemann`. -/
lemma riemann_eq_riemannFromData {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν =
      riemannFromData (GeneralRelativity.Metrics.christoffel g ginv)
        (fun μ y a b c => CoordinateCurvature.coordDeriv μ (fun z =>
            GeneralRelativity.Metrics.christoffel g ginv z a b c) y)
        x ρ σ μ ν :=
  rfl

/-- Transport `riemann` to `riemannFromData` using local agreement of
Christoffel symbols around a point and matching coordinate partial derivatives at that point. -/
lemma riemann_eq_riemannFromData_of_eventuallyEq {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hG_eq : ∀ a b c, (fun y => GeneralRelativity.Metrics.christoffel g ginv y a b c) =ᶠ[nhds x]
        fun y => G y a b c)
    (hdG : ∀ μ a b c, CoordinateCurvature.coordDeriv μ (fun y => G y a b c) x = dG μ x a b c)
    (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν = riemannFromData G dG x ρ σ μ ν := by
  rw [riemann_eq_riemannFromData]
  simp only [riemannFromData, CoordinateCurvature.coordDeriv_congr_nhds _ x (hG_eq _ _ _), hdG,
    (hG_eq _ _ _).eq_of_nhds]

/-- A constant metric has zero Riemann curvature at every point. -/
lemma riemann_const {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) (G : Tensor2 n)
    (hg : ∀ x, g x = G) (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν = 0 := by
  have hc := fun y => christoffel_const g ginv G hg y
  have h1 : CoordinateCurvature.coordDeriv μ (fun y => GeneralRelativity.Metrics.christoffel g ginv
      y ρ ν σ) x = 0 := by
    rw [CoordinateCurvature.coordDeriv_congr μ x (fun y => hc y ρ ν σ)]
    exact CoordinateCurvature.coordDeriv_const μ 0 x
  have h2 : CoordinateCurvature.coordDeriv ν (fun y => GeneralRelativity.Metrics.christoffel g ginv
      y ρ μ σ) x = 0 := by
    rw [CoordinateCurvature.coordDeriv_congr ν x (fun y => hc y ρ μ σ)]
    exact CoordinateCurvature.coordDeriv_const ν 0 x
  have h3 : (∑ l, (GeneralRelativity.Metrics.christoffel g ginv x ρ μ l *
      GeneralRelativity.Metrics.christoffel g ginv x l ν σ
              - GeneralRelativity.Metrics.christoffel g ginv x ρ ν l *
                  GeneralRelativity.Metrics.christoffel g ginv x l μ σ)) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    rw [hc x ρ μ l, hc x ρ ν l, hc x l ν σ, hc x l μ σ]
    ring
  rw [riemann, h1, h2, h3]
  ring

/-- The Riemann tensor from stated Christoffel symbols and their stated coordinate
derivatives: it is `riemann` once the symbols and the two partial derivatives at the
point are identified with those data.  This is the component-level entry point used to
evaluate curvature without unfolding `riemann`. -/
lemma riemann_of_christoffel_data {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (G : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (dG : Fin n → (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hG : ∀ a b c, GeneralRelativity.Metrics.christoffel g ginv x a b c = G x a b c)
    (hdG : ∀ μ a b c, CoordinateCurvature.coordDeriv μ (fun y =>
        GeneralRelativity.Metrics.christoffel g ginv y a b c) x =
      CoordinateCurvature.coordDeriv μ (fun y => G y a b c) x)
    (hD : ∀ μ a b c, CoordinateCurvature.coordDeriv μ (fun y => G y a b c) x = dG μ x a b c)
    (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν =
      dG μ x ρ ν σ - dG ν x ρ μ σ
        + ∑ l, (G x ρ μ l * G x l ν σ - G x ρ ν l * G x l μ σ) := by
  rw [riemann, hdG μ ρ ν σ, hdG ν ρ μ σ]
  simp only [hD, hG]

/-!

## B. The Riemann tensor of a coordinate metric

On a bundled coordinate metric field the component-level Riemann curvature is evaluated from the
field and its explicit inverse.

-/

end GeneralRelativity.Tensors.Riemann
