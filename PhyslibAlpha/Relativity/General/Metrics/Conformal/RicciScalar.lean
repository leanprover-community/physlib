/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Conformal.Ricci
public import PhyslibAlpha.Mathematics.ForMathlib.Finset

/-!
# The scalar curvature of a conformal rescaling

The scalar curvature of `φ² g` for an arbitrary base metric `g`.

## i. Overview

For a metric `φ² g` conformal to an arbitrary metric `g`, the scalar curvature is a second-order
operator on the conformal factor, with coefficients fixed by the dimension: writing `n = d + 1` for
the number of spacetime dimensions, tracing the conformal Ricci tensor gives

`R(φ² g) = φ⁻² (R - 2 d □φ / φ + d (3 - d) |∂φ|² / φ²)`,

where `R`, `□φ` and `|∂φ|²` are the scalar curvature, the d'Alembertian and the squared gradient of
`φ` with respect to the base metric `g`. In four dimensions the coefficient `d (3 - d)` of the
gradient term vanishes, leaving `R = -6 □φ / φ³`, the Einstein–Fokker identity used by Nordström's
scalar theory of gravity. With `g` flat this is the same identity that
`Metrics/Conformal/Ricci.lean` proves for `φ² η` by a direct computation.

The trace is carried out on the closed form of the conformal Ricci tensor: the derivative part,
the cross part and the quadratic part of the connection shift each contribute to the trace, and the
contracted Christoffel symbol `∑_{σν} g^{σν} Γ^l_{σν} = -∑_σ ∂_σ g^{lσ} - ∑_{λb} g^{lλ} Γ^b_{λb}`
turns the connection terms into the d'Alembertian and into the divergence of the inverse metric.
Section A evaluates the traces of the individual parts, and Section B assembles them.

## ii. Key results

- `ricciScalar_conformal_sq` : the scalar curvature of `φ² g` for an arbitrary base metric,
  `R(φ² g) = φ⁻² (R - 2 d □φ / φ + d (3 - d) |∂φ|² / φ²)`.
- `ricciScalar_conformal_sq_three` : the same identity in four dimensions, where the gradient term
  drops out: `R(φ² g) = φ⁻² (R - 6 □φ / φ)`.

## iii. Table of contents

- A. Traces of the parts of the conformal Ricci tensor
- B. The conformal scalar curvature

## iv. References

* R. M. Wald, *General Relativity* (1984), App. D, the conformal transformation of the scalar
  curvature and its flat case `R(φ² η) = -6 □φ / φ³`. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]

-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics.Conformal

open CoordinateMetric SpaceTime Filter

/-!

## A. Traces of the parts of the conformal Ricci tensor

Each part of the closed form of the conformal Ricci tensor is traced against the inverse metric of
the base metric: the derivative part, the cross part and the quadratic part of the connection shift
each contribute, together with the terms in the contracted connection.

-/

variable {d : ℕ}

/-- Reindexing: a raised gradient contracted with a covector. -/
lemma sum_raised_mul (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain)
    (Y Z : Fin 1 ⊕ Fin d → ℝ) :
    (∑ ρ, (∑ m, C.ginvComp x ρ m * Y m) * Z ρ)
      = ∑ m, Y m * (∑ ρ, C.ginvComp x m ρ * Z ρ) := by
  have h1 : (∑ ρ, (∑ m, C.ginvComp x ρ m * Y m) * Z ρ)
      = ∑ ρ, ∑ m, C.ginvComp x ρ m * Y m * Z ρ := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [C.ginvComp_symm hx m ρ]
  ring

/-- The derivative of the inverse metric against the metric in the direction of the summed index
vanishes: `∑_{σν} g^{σν} ∂_ν g_{ρσ} = -∑_{σν} ∂_ν g^{σν} g_{ρσ}`. -/
lemma sum_ginvComp_mul_deriv_gComp_self {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hdom : C.domain ∈ nhds x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x)
    (ρ : Fin 1 ⊕ Fin d) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x) =
      -∑ σ, ∑ ν, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hzero : ∀ ν : Fin 1 ⊕ Fin d,
      (∑ σ, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ)
        + (∑ σ, C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x) = 0 := by
    intro ν
    have hev : (fun y => ∑ σ, C.ginvComp y σ ν * C.gComp y ρ σ)
        =ᶠ[nhds x] fun _ => if ν = ρ then (1 : ℝ) else 0 := by
      filter_upwards [hdom] with y hy
      refine (Finset.sum_congr rfl fun σ _ => ?_).trans (C.sum_ginv_mul_g hy ν ρ)
      rw [C.ginvComp_symm hy σ ν, C.gComp_symm y ρ σ]
    have h0 : ∂_ ν (fun y => ∑ σ, C.ginvComp y σ ν * C.gComp y ρ σ) x = 0 := by
      rw [SpaceTime.deriv_eq_of_eventuallyEq ν hev, SpaceTime.deriv_const_apply]
    rw [SpaceTime.deriv_sum_apply ν Finset.univ (fun σ y => C.ginvComp y σ ν * C.gComp y ρ σ)
      (fun σ _ => (hgd σ ν).mul (hgD ρ σ)),
      Finset.sum_congr rfl (fun σ _ => SpaceTime.deriv_mul_apply ν (hgd σ ν) (hgD ρ σ)),
      Finset.sum_add_distrib] at h0
    exact h0
  have hν : (∑ ν, ∑ σ, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ)
      + (∑ ν, ∑ σ, C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun ν _ => hzero ν
  have hA : (∑ ν, ∑ σ, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ)
      = ∑ σ, ∑ ν, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ :=
    Finset.sum_comm
  have hB : (∑ ν, ∑ σ, C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x)
      = ∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x :=
    Finset.sum_comm
  rw [hA, hB] at hν
  linarith

/-- The trace of the second partial derivatives is the d'Alembertian plus the connection
contraction: `∑_{σν} g^{σν} ∂_σ∂_ν φ = □φ + ∑_ρ (∑_{σν} g^{σν} Γ^ρ_{σν}) ∂_ρ φ`. -/
lemma sum_ginvComp_deriv_deriv_eq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x) =
      C.covariantDalembertian φ x
        + ∑ ρ, (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x ρ σ ν) * ∂_ ρ φ x := by
  rw [covariantDalembertian_def]
  have hH : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν * C.covariantHessian φ x σ ν
        = C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x
          - ∑ ρ, C.ginvComp x σ ν * (C.christoffel x ρ σ ν * ∂_ ρ φ x) := by
    intro σ ν
    rw [covariantHessian_def, mul_sub, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hH σ ν))]
  simp only [Finset.sum_sub_distrib]
  have e1 : (∑ σ, ∑ ν, ∑ ρ, C.ginvComp x σ ν * (C.christoffel x ρ σ ν * ∂_ ρ φ x))
      = ∑ ρ, ∑ σ, ∑ ν, C.ginvComp x σ ν * (C.christoffel x ρ σ ν * ∂_ ρ φ x) := by
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
  have e2 : ∀ ρ : Fin 1 ⊕ Fin d,
      (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x ρ σ ν) * ∂_ ρ φ x
        = ∑ σ, ∑ ν, C.ginvComp x σ ν * (C.christoffel x ρ σ ν * ∂_ ρ φ x) := by
    intro ρ
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by ring
  have e3 : (∑ ρ, (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x ρ σ ν) * ∂_ ρ φ x)
      = ∑ ρ, ∑ σ, ∑ ν, C.ginvComp x σ ν * (C.christoffel x ρ σ ν * ∂_ ρ φ x) :=
    Finset.sum_congr rfl fun ρ _ => e2 ρ
  rw [e1, e3]
  linarith

/-- The raised gradient contracted with the derivative of the inverse metric collapses to the
divergence `∑_l (∂_l φ / φ) ∑_σ ∂_σ g^{σl}`. -/
lemma sum_raised_div_deriv_ginv {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x) :
    (∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (∑ σ, ∑ ν, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ))
      = ∑ l, ∑ σ, (∂_ l φ x / φ x) * ∂_ σ (fun y => C.ginvComp y σ l) x := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hZ : ∀ m : Fin 1 ⊕ Fin d,
      (∑ ρ, C.ginvComp x m ρ * (∑ σ, ∑ ν,
          ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ))
        = ∑ ν, ∂_ ν (fun y => C.ginvComp y m ν) x := by
    intro m
    have h1 : (∑ ρ, C.ginvComp x m ρ * (∑ σ, ∑ ν,
        ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ))
        = ∑ ρ, ∑ σ, ∑ ν, C.ginvComp x m ρ *
            (∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ) := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
    rw [h1]
    have h2 : (∑ ρ, ∑ σ, ∑ ν, C.ginvComp x m ρ *
        (∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ))
        = ∑ σ, ∑ ν, ∑ ρ, C.ginvComp x m ρ *
            (∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    rw [h2]
    have h3 : ∀ (σ ν : Fin 1 ⊕ Fin d),
        (∑ ρ, C.ginvComp x m ρ * (∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ))
          = ∂_ ν (fun y => C.ginvComp y σ ν) x * (if m = σ then (1 : ℝ) else 0) := by
      intro σ ν
      have hfac : (∑ ρ, C.ginvComp x m ρ * (∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ))
          = ∂_ ν (fun y => C.ginvComp y σ ν) x *
              (∑ ρ, C.ginvComp x m ρ * C.gComp x ρ σ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by ring
      rw [hfac, C.sum_ginv_mul_g hx m σ]
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => h3 σ ν))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      have h : ¬ (m = b) := fun hh => hb hh.symm
      simp [h]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hstep : ∀ m : Fin 1 ⊕ Fin d,
      ∂_ m φ x / φ x * (∑ ρ, C.ginvComp x m ρ * (∑ σ, ∑ ν,
          ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ))
        = ∑ ν, (∂_ m φ x / φ x) * ∂_ ν (fun y => C.ginvComp y ν m) x := by
    intro m
    rw [hZ m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [SpaceTime.deriv_eq_of_eventuallyEq ν (by
      filter_upwards [hdom] with y hy
      exact C.ginvComp_symm hy m ν)]
  rw [sum_raised_mul C hx]
  exact Finset.sum_congr rfl fun m _ => hstep m

/-- The metric traced against the inverse metric with a constant weight: `∑_{σν} g^{σν} g_{σν} Y`
`= (d + 1) Y`. -/
lemma sum_ginvComp_gComp_mul_const {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (Y : ℝ) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * (C.gComp x σ ν * Y)) = ((d : ℝ) + 1) * Y := by
  have h : (∑ σ, ∑ ν, C.ginvComp x σ ν * C.gComp x σ ν) * Y
      = ∑ σ, ∑ ν, C.ginvComp x σ ν * (C.gComp x σ ν * Y) := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [← h, C.sum_ginvComp_mul_gComp hx]

/-- The gradient of the factor traced against the inverse metric:
`∑_{σν} g^{σν} (∂_σ φ / φ)(∂_ν φ / φ) = (∑_{σν} g^{σν} ∂_σ φ ∂_ν φ) / φ²`. -/
lemma sum_ginvComp_grad_div {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * ((∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))) =
      (∑ σ, ∑ ν, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) / φ x ^ 2 := by
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν * ((∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))
        = C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2 := by
    intro σ ν
    field_simp
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  simp only [Finset.sum_div]

/-- The square of the log-gradient traced against the inverse metric:
`∑_ρ (∂_ρ φ / φ)(∑_m g^{ρm} ∂_m φ / φ) = (∑ g^{σν} ∂_σ φ ∂_ν φ) / φ²`. -/
lemma sum_grad_div_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    (∑ ρ, (∂_ ρ φ x / φ x) * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x))) =
      (∑ σ, ∑ ν, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) / φ x ^ 2 := by
  have hterm : ∀ ρ : Fin 1 ⊕ Fin d,
      (∂_ ρ φ x / φ x) * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x))
        = ∑ m, C.ginvComp x ρ m * (∂_ ρ φ x * ∂_ m φ x) / φ x ^ 2 := by
    intro ρ
    rw [Finset.mul_sum]
    field_simp
  rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ)]
  simp only [Finset.sum_div]

/-- The Hessian part of the shift traced against the inverse metric:
`∑_{ρl} g^{ρl} (∂_ρ∂_l φ · φ - ∂_l φ ∂_ρ φ) / φ² = (φ H - |∂φ|²) / φ²`. -/
lemma sum_ginvComp_hess_div {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    (∑ ρ, ∑ l, C.ginvComp x ρ l *
        ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2)) =
      (φ x * (∑ ρ, ∑ l, C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x)
          - ∑ ρ, ∑ l, C.ginvComp x ρ l * (∂_ ρ φ x * ∂_ l φ x)) / φ x ^ 2 := by
  have hterm : ∀ (ρ l : Fin 1 ⊕ Fin d),
      C.ginvComp x ρ l *
          ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2)
        = (φ x ^ 2)⁻¹ * (φ x * (C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x)
            - C.ginvComp x ρ l * (∂_ ρ φ x * ∂_ l φ x)) := by
    intro ρ l
    field_simp
  rw [Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun l _ => hterm ρ l))]
  have hconst : (∑ ρ, ∑ l, (φ x ^ 2)⁻¹ * (φ x * (C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x)
        - C.ginvComp x ρ l * (∂_ ρ φ x * ∂_ l φ x)))
      = (φ x ^ 2)⁻¹ * (∑ ρ, ∑ l, (φ x * (C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x)
        - C.ginvComp x ρ l * (∂_ ρ φ x * ∂_ l φ x))) := by
    simp only [Finset.mul_sum]
  rw [hconst]
  have hsplit : (∑ ρ, ∑ l, (φ x * (C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x)
        - C.ginvComp x ρ l * (∂_ ρ φ x * ∂_ l φ x)))
      = (∑ ρ, ∑ l, φ x * (C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x))
        - (∑ ρ, ∑ l, C.ginvComp x ρ l * (∂_ ρ φ x * ∂_ l φ x)) := by
    simp only [Finset.sum_sub_distrib]
  have hX : (∑ ρ, ∑ l, φ x * (C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x))
      = φ x * (∑ ρ, ∑ l, C.ginvComp x ρ l * ∂_ ρ (fun y => ∂_ l φ y) x) := by
    simp only [Finset.mul_sum]
  rw [hsplit, hX, div_eq_inv_mul]

/-- The trace of the second-derivative part of the conformal Ricci tensor. -/
lemma sum_ginvComp_conformal_hessian_part {d : ℕ} (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) (x : SpaceTime d) (hc2 : ContDiffAt ℝ 2 φ x) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        ((∂_ σ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ σ φ x) / φ x ^ 2
          - (d : ℝ) * ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2)))
      = (1 - (d : ℝ)) *
          ((φ x * (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x)
            - ∑ σ, ∑ ν, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) / φ x ^ 2) := by
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν *
        ((∂_ σ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ σ φ x) / φ x ^ 2
          - (d : ℝ) * ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2))
        = (1 - (d : ℝ)) * ((φ x * (C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x)
            - C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) / φ x ^ 2) := by
    intro σ ν
    rw [SpaceTime.deriv_commute_apply ν σ hc2]
    field_simp
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  have e1 : (∑ σ, ∑ ν, (1 - (d : ℝ)) * ((φ x * (C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x)
        - C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) / φ x ^ 2))
      = (1 - (d : ℝ)) * ((∑ σ, ∑ ν, (φ x * (C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x)
        - C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x))) / φ x ^ 2) := by
    simp only [Finset.mul_sum, Finset.sum_div]
  rw [e1]
  have e2 : (∑ σ, ∑ ν, (φ x * (C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x)
        - C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)))
      = φ x * (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x)
        - ∑ σ, ∑ ν, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x) := by
    have hsplit : (∑ σ, ∑ ν, (φ x * (C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x)
          - C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)))
        = (∑ σ, ∑ ν, φ x * (C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x))
          - (∑ σ, ∑ ν, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) := by
      simp only [Finset.sum_sub_distrib]
    have hX : (∑ σ, ∑ ν, φ x * (C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x))
        = φ x * (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x) := by
      simp only [Finset.mul_sum]
    rw [hsplit, hX]
  rw [e2]

/-- The derivative-of-the-metric part of the conformal Ricci tensor traced against the inverse
metric: `-∑_{σν} g^{σν} ∑_ρ ∂_ρ g_{σν} ∂^ρφ / φ` collapses to the contracted connection. -/
lemma sum_ginvComp_deriv_gComp_grad {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (-(∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.gComp y σ ν) x *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))))
      = -2 * (∑ l, (∂_ l φ x / φ x) *
          (∑ ρ, C.ginvComp x l ρ * (∑ a, C.christoffel x a ρ a))) := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have e1 : (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (-(∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.gComp y σ ν) x *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))))
      = -∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ ρ (fun y => C.gComp y σ ν) x) := by
    have h1 : ∀ (σ ν : Fin 1 ⊕ Fin d),
        C.ginvComp x σ ν *
            (-(∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.gComp y σ ν) x *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))))
          = -(∑ ρ : Fin 1 ⊕ Fin d, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
              (C.ginvComp x σ ν * ∂_ ρ (fun y => C.gComp y σ ν) x)) := by
      intro σ ν
      rw [mul_neg, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => h1 σ ν))]
    simp only [Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hρ : (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ ρ (fun y => C.gComp y σ ν) x)
        = ∑ σ, ∑ ν, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            (C.ginvComp x σ ν * ∂_ ρ (fun y => C.gComp y σ ν) x) := by
      simp only [Finset.mul_sum]
    exact hρ.symm
  rw [e1]
  have e2 : (∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ ρ (fun y => C.gComp y σ ν) x))
      = ∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (2 * (∑ a, C.christoffel x a ρ a)) :=
    Finset.sum_congr rfl fun ρ _ => by rw [C.sum_ginvComp_mul_deriv_gComp hx ρ]
  rw [e2, sum_raised_mul C hx (Y := fun m => ∂_ m φ x / φ x)
    (Z := fun ρ => 2 * (∑ a, C.christoffel x a ρ a))]
  have e4 : ∀ m : Fin 1 ⊕ Fin d,
      (∑ ρ, C.ginvComp x m ρ * (2 * (∑ a, C.christoffel x a ρ a)))
        = 2 * (∑ ρ, C.ginvComp x m ρ * (∑ a, C.christoffel x a ρ a)) := by
    intro m
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  simp only [e4]
  have e5 : (∑ m, (∂_ m φ x / φ x) *
        (2 * (∑ ρ, C.ginvComp x m ρ * (∑ a, C.christoffel x a ρ a))))
      = 2 * (∑ m, (∂_ m φ x / φ x) *
          (∑ ρ, C.ginvComp x m ρ * (∑ a, C.christoffel x a ρ a))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e5]
  ring

/-- The vertical part of the derivative of the shift traced against the inverse metric. -/
lemma sum_ginvComp_deriv_gComp_vec_grad {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.gComp y ρ σ) x *
          (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))))
      = -∑ ρ, ∑ l, ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x) := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hgd : ∀ a b, DifferentiableAt ℝ (fun y => C.ginvComp y a b) x := fun a b =>
    C.ginvComp_differentiableAt hdom (fun a b => (hgC2 a b).differentiableAt (by norm_num)) a b
  have e1 : (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.gComp y ρ σ) x *
          (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))))
      = ∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x) := by
    have h1 : ∀ (σ ν : Fin 1 ⊕ Fin d),
        C.ginvComp x σ ν *
            (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.gComp y ρ σ) x *
              (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
          = ∑ ρ : Fin 1 ⊕ Fin d, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
              (C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x) := by
      intro σ ν
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => h1 σ ν))]
    rw [Finset.sum3_comm23, Finset.sum3_comm12]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hρ : (∑ σ, ∑ ν, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x))
        = (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x) := by
      simp only [Finset.mul_sum]
    exact hρ
  rw [e1]
  have e2 : (∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ ν (fun y => C.gComp y ρ σ) x))
      = ∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (-∑ σ, ∑ ν, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ) :=
    Finset.sum_congr rfl fun ρ _ => by
      rw [sum_ginvComp_mul_deriv_gComp_self C x hdom
        (fun a b => (hgC2 a b).differentiableAt (by norm_num)) hgd ρ]
  rw [e2]
  have hneg : (∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        (-∑ σ, ∑ ν, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ))
      = -(∑ ρ, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          (∑ σ, ∑ ν, ∂_ ν (fun y => C.ginvComp y σ ν) x * C.gComp x ρ σ)) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [hneg, sum_raised_div_deriv_ginv C φ x hdom]
  have hAeq : (∑ l, ∑ σ, (∂_ l φ x / φ x) * ∂_ σ (fun y => C.ginvComp y σ l) x)
      = ∑ ρ, ∑ l, ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hAeq]

/-- The metric traced with a free index: `∑_{σν} g^{σν} g_{ρσ} F_ν = F_ρ`. -/
lemma sum_ginvComp_gComp_mixed {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (ρ : Fin 1 ⊕ Fin d) (F : Fin 1 ⊕ Fin d → ℝ) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * C.gComp x ρ σ * F ν) = F ρ := by
  have hδ : ∀ ν : Fin 1 ⊕ Fin d,
      (∑ σ, C.ginvComp x σ ν * C.gComp x ρ σ) = if ν = ρ then (1 : ℝ) else 0 := by
    intro ν
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans (C.sum_ginv_mul_g hx ν ρ)
    rw [C.ginvComp_symm hx σ ν, C.gComp_symm x ρ σ]
  have hstep : (∑ σ, ∑ ν, C.ginvComp x σ ν * C.gComp x ρ σ * F ν)
      = ∑ ν, (∑ σ, C.ginvComp x σ ν * C.gComp x ρ σ) * F ν := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => (Finset.sum_mul ..).symm
  rw [hstep, Finset.sum_congr rfl (fun ν _ => by rw [hδ ν])]
  have hite : ∀ ν : Fin 1 ⊕ Fin d,
      (if ν = ρ then (1 : ℝ) else 0) * F ν = if ν = ρ then F ν else 0 := by
    intro ν
    split_ifs <;> ring
  simp only [hite]
  rw [Finset.sum_ite_eq']
  simp

/-- The metric traced with the other free index: `∑_{σν} g^{σν} g_{νl} F_σ = F_l`. -/
lemma sum_ginvComp_gComp_mixed' {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (l : Fin 1 ⊕ Fin d) (F : Fin 1 ⊕ Fin d → ℝ) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * C.gComp x ν l * F σ) = F l := by
  have hstep : (∑ σ, ∑ ν, C.ginvComp x σ ν * C.gComp x ν l * F σ)
      = ∑ σ, (∑ ν, C.ginvComp x σ ν * C.gComp x ν l) * F σ := by
    exact Finset.sum_congr rfl fun σ _ => (Finset.sum_mul ..).symm
  rw [hstep, Finset.sum_congr rfl
    (fun σ _ => by rw [C.sum_ginv_mul_g hx σ l])]
  have hite : ∀ σ : Fin 1 ⊕ Fin d,
      (if σ = l then (1 : ℝ) else 0) * F σ = if σ = l then F σ else 0 := by
    intro σ
    split_ifs <;> ring
  simp only [hite]
  rw [Finset.sum_ite_eq']
  simp

/-- The metric traced against the inverse metric with a constant weight: `∑_{σν} g^{σν} g_{σν} Y`
`= (d + 1) Y`, in the sign convention of the conformal shift. -/
lemma sum_ginvComp_gComp_const_neg {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (Y : ℝ) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * (-C.gComp x σ ν * Y)) = -(((d : ℝ) + 1) * Y) := by
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν * (-C.gComp x σ ν * Y) = -(C.ginvComp x σ ν * (C.gComp x σ ν * Y)) :=
    fun σ ν => by ring
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  have hneg : (∑ σ, ∑ ν, -(C.ginvComp x σ ν * (C.gComp x σ ν * Y)))
      = -∑ σ, ∑ ν, C.ginvComp x σ ν * (C.gComp x σ ν * Y) := by
    simp only [Finset.sum_neg_distrib]
  rw [hneg, sum_ginvComp_gComp_mul_const C hx Y]

/-- The trace of the quadratic gradient part of the conformal Ricci tensor. -/
lemma sum_ginvComp_conformal_grad_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * (((d : ℝ) - 1) * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x)))
      = ((d : ℝ) - 1) *
          ((∑ σ, ∑ ν, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) / φ x ^ 2) := by
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν * (((d : ℝ) - 1) * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))
        = ((d : ℝ) - 1) * (C.ginvComp x σ ν * ((∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))) :=
    fun σ ν => by ring
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  have hcanon : (∑ σ, ∑ ν, ((d : ℝ) - 1) *
        (C.ginvComp x σ ν * ((∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))))
      = ((d : ℝ) - 1) * (∑ σ, ∑ ν,
          C.ginvComp x σ ν * ((∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))) := by
    simp only [Finset.mul_sum]
  rw [hcanon, sum_ginvComp_grad_div C φ x]

/-- The trace of the quadratic `g_{σν}` part of the conformal Ricci tensor. -/
lemma sum_ginvComp_gComp_grad_div {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (-((d : ℝ) - 1) * C.gComp x σ ν *
          (∑ ρ, (∂_ ρ φ x / φ x) * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)))))
      = -((d : ℝ) - 1) * (((d : ℝ) + 1) *
          ((∑ σ, ∑ ν, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x)) / φ x ^ 2)) := by
  set T : ℝ := ∑ ρ, (∂_ ρ φ x / φ x) * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) with hT
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν * (-((d : ℝ) - 1) * C.gComp x σ ν * T)
        = (-((d : ℝ) - 1) * T) * (C.ginvComp x σ ν * C.gComp x σ ν) := fun σ ν => by ring
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  have hpull : (∑ σ, ∑ ν, (-((d : ℝ) - 1) * T) * (C.ginvComp x σ ν * C.gComp x σ ν))
      = (-((d : ℝ) - 1) * T) * (∑ σ, ∑ ν, C.ginvComp x σ ν * C.gComp x σ ν) := by
    simp only [Finset.mul_sum]
  rw [hpull, C.sum_ginvComp_mul_gComp hx, hT, sum_grad_div_sq C φ x]
  ring

/-- The trace of the diagonal part of the connection shift. -/
lemma sum_ginvComp_conformal_christoffel {d : ℕ} (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) (x : SpaceTime d) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (((d : ℝ) - 1) * (∑ l, (∂_ l φ x / φ x) * C.christoffel x l ν σ)))
      = ((d : ℝ) - 1) * (∑ l, (∂_ l φ x / φ x) *
          (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x l σ ν)) := by
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν *
          (((d : ℝ) - 1) * (∑ l, (∂_ l φ x / φ x) * C.christoffel x l ν σ))
        = ((d : ℝ) - 1) *
            (∑ l, C.ginvComp x σ ν * ((∂_ l φ x / φ x) * C.christoffel x l σ ν)) := by
    intro σ ν
    have hs : (∑ l, (∂_ l φ x / φ x) * C.christoffel x l ν σ)
        = ∑ l, (∂_ l φ x / φ x) * C.christoffel x l σ ν :=
      Finset.sum_congr rfl fun l _ => by rw [C.christoffel_symm x l ν σ]
    rw [hs, show C.ginvComp x σ ν *
        (((d : ℝ) - 1) * (∑ l, (∂_ l φ x / φ x) * C.christoffel x l σ ν))
        = ((d : ℝ) - 1) *
            (C.ginvComp x σ ν * (∑ l, (∂_ l φ x / φ x) * C.christoffel x l σ ν)) from by ring]
    congr 1
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  have hc1 : (∑ σ, ∑ ν, ((d : ℝ) - 1) *
        (∑ l, C.ginvComp x σ ν * ((∂_ l φ x / φ x) * C.christoffel x l σ ν)))
      = ((d : ℝ) - 1) * (∑ σ, ∑ ν, ∑ l,
          C.ginvComp x σ ν * ((∂_ l φ x / φ x) * C.christoffel x l σ ν)) := by
    simp only [Finset.mul_sum]
  have hmain : (∑ σ, ∑ ν, ∑ l,
        C.ginvComp x σ ν * ((∂_ l φ x / φ x) * C.christoffel x l σ ν))
      = ∑ l, (∂_ l φ x / φ x) *
          (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x l σ ν) := by
    have hperm : (∑ σ, ∑ ν, ∑ l,
          C.ginvComp x σ ν * ((∂_ l φ x / φ x) * C.christoffel x l σ ν))
        = ∑ l, ∑ σ, ∑ ν,
            C.ginvComp x σ ν * ((∂_ l φ x / φ x) * C.christoffel x l σ ν) := by
      rw [Finset.sum3_comm23, Finset.sum3_comm12]
    rw [hperm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hterm2 : ∀ (σ ν : Fin 1 ⊕ Fin d),
        C.ginvComp x σ ν * ((∂_ l φ x / φ x) * C.christoffel x l σ ν)
          = (∂_ l φ x / φ x) * (C.ginvComp x σ ν * C.christoffel x l σ ν) :=
      fun σ ν => by ring
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm2 σ ν))]
    simp only [Finset.mul_sum]
  rw [hc1, hmain]

/-- The trace of the `g_{σν}` part of the diagonal connection shift. -/
lemma sum_ginvComp_gComp_christoffel {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (-C.gComp x ν σ * (∑ ρ, ∑ l, C.christoffel x ρ ρ l *
          (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)))))
      = -(((d : ℝ) + 1) * (∑ l, (∂_ l φ x / φ x) *
          (∑ ρ, C.ginvComp x l ρ * (∑ a, C.christoffel x a ρ a)))) := by
  have hS : (∑ ρ, ∑ l, C.christoffel x ρ ρ l *
        (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)))
      = ∑ l, (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)) *
          (∑ a, C.christoffel x a l a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [C.christoffel_symm x ρ ρ l]
    ring
  rw [hS]
  have hstep : (∑ σ, ∑ ν, C.ginvComp x σ ν * (-C.gComp x ν σ *
        (∑ l, (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)) *
          (∑ a, C.christoffel x a l a))))
      = -(∑ l, (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)) *
          (∑ a, C.christoffel x a l a)) *
          (∑ σ, ∑ ν, C.ginvComp x σ ν * C.gComp x σ ν) := by
    have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
        C.ginvComp x σ ν * (-C.gComp x ν σ *
          (∑ l, (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)) *
            (∑ a, C.christoffel x a l a)))
          = -(∑ l, (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)) *
              (∑ a, C.christoffel x a l a)) *
              (C.ginvComp x σ ν * C.gComp x σ ν) := by
      intro σ ν
      rw [C.gComp_symm x ν σ]
      ring
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
    simp only [Finset.mul_sum]
  rw [hstep, C.sum_ginvComp_mul_gComp hx, sum_raised_mul C hx
    (Y := fun m => ∂_ m φ x / φ x) (Z := fun l => ∑ a, C.christoffel x a l a)]
  ring

/-- The trace of the third connection term of the conformal Ricci tensor. -/
lemma sum_ginvComp_christoffel_vert {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (∑ ρ, ∑ l, C.christoffel x ρ ν l * C.gComp x ρ σ *
          (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x))))
      = ∑ l, (∂_ l φ x / φ x) *
          (∑ ρ, C.ginvComp x l ρ * (∑ a, C.christoffel x a ρ a)) := by
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν *
          (∑ ρ, ∑ l, C.christoffel x ρ ν l * C.gComp x ρ σ *
            (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)))
        = ∑ ρ, ∑ l, C.ginvComp x σ ν * (C.christoffel x ρ ν l * C.gComp x ρ σ *
            (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x))) := by
    intro σ ν
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  rw [Finset.sum4_comm23, Finset.sum4_comm12, Finset.sum4_comm34, Finset.sum4_comm23]
  have hinner : ∀ (ρ l : Fin 1 ⊕ Fin d),
      (∑ σ, ∑ ν, C.ginvComp x σ ν * (C.christoffel x ρ ν l * C.gComp x ρ σ *
          (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x))))
        = C.christoffel x ρ ρ l * (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)) := by
    intro ρ l
    have hrw : ∀ (σ ν : Fin 1 ⊕ Fin d),
        C.ginvComp x σ ν * (C.christoffel x ρ ν l * C.gComp x ρ σ *
          (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)))
          = C.ginvComp x σ ν * C.gComp x ρ σ *
              (C.christoffel x ρ ν l * (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x))) :=
      fun σ ν => by ring
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hrw σ ν))]
    rw [sum_ginvComp_gComp_mixed C hx ρ
      (fun ν => C.christoffel x ρ ν l * (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)))]
  rw [Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun l _ => hinner ρ l))]
  have hS : (∑ ρ, ∑ l, C.christoffel x ρ ρ l *
        (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)))
      = ∑ l, (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)) *
          (∑ a, C.christoffel x a l a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [C.christoffel_symm x ρ ρ l]
    ring
  rw [hS, sum_raised_mul C hx (Y := fun m => ∂_ m φ x / φ x)
    (Z := fun l => ∑ a, C.christoffel x a l a)]

/-- The trace of the fourth connection term of the conformal Ricci tensor. -/
lemma sum_ginvComp_christoffel_horiz {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (∑ ρ, ∑ l, C.gComp x ν l * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
          C.christoffel x l ρ σ))
      = ∑ l, (∂_ l φ x / φ x) *
          (∑ ρ, C.ginvComp x l ρ * (∑ a, C.christoffel x a ρ a)) := by
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν *
          (∑ ρ, ∑ l, C.gComp x ν l * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            C.christoffel x l ρ σ)
        = ∑ ρ, ∑ l, C.ginvComp x σ ν *
            (C.gComp x ν l * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
              C.christoffel x l ρ σ) := by
    intro σ ν
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  rw [Finset.sum4_comm23, Finset.sum4_comm12, Finset.sum4_comm34, Finset.sum4_comm23]
  have hinner : ∀ (ρ l : Fin 1 ⊕ Fin d),
      (∑ σ, ∑ ν, C.ginvComp x σ ν *
          (C.gComp x ν l * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
            C.christoffel x l ρ σ))
        = (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) * C.christoffel x l ρ l := by
    intro ρ l
    have hrw : ∀ (σ ν : Fin 1 ⊕ Fin d),
        C.ginvComp x σ ν *
            (C.gComp x ν l * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
              C.christoffel x l ρ σ)
          = C.ginvComp x σ ν * C.gComp x ν l *
              ((∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) * C.christoffel x l ρ σ) :=
      fun σ ν => by ring
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hrw σ ν))]
    rw [sum_ginvComp_gComp_mixed' C hx l
      (fun σ => (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) * C.christoffel x l ρ σ)]
  rw [Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun l _ => hinner ρ l))]
  have hcomm : (∑ ρ, ∑ l, (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) *
        C.christoffel x l ρ l)
      = ∑ l, (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)) *
          (∑ a, C.christoffel x a l a) := by
    simp only [Finset.mul_sum]
  rw [hcomm, sum_raised_mul C hx (Y := fun m => ∂_ m φ x / φ x)
    (Z := fun l => ∑ a, C.christoffel x a l a)]

/-- The fourth part of the derivative of the shift traced against the inverse metric. -/
lemma sum_ginvComp_shift_vert {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hx : x ∈ C.domain) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν *
        (∑ ρ, ∑ l, C.gComp x ρ σ *
          (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))))
      = ∑ ρ, ∑ l, ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x) := by
  have hterm : ∀ (σ ν : Fin 1 ⊕ Fin d),
      C.ginvComp x σ ν *
          (∑ ρ, ∑ l, C.gComp x ρ σ *
            (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)))
        = ∑ ρ, ∑ l, C.ginvComp x σ ν * (C.gComp x ρ σ *
            (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))) := by
    intro σ ν
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hterm σ ν))]
  rw [Finset.sum4_comm23, Finset.sum4_comm12, Finset.sum4_comm34, Finset.sum4_comm23]
  have hinner : ∀ (ρ l : Fin 1 ⊕ Fin d),
      (∑ σ, ∑ ν, C.ginvComp x σ ν * (C.gComp x ρ σ *
          (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))))
        = ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x) := by
    intro ρ l
    have hrw : ∀ (σ ν : Fin 1 ⊕ Fin d),
        C.ginvComp x σ ν * (C.gComp x ρ σ *
          (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)))
          = C.ginvComp x σ ν * C.gComp x ρ σ *
              (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)) :=
      fun σ ν => by ring
    rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ => hrw σ ν))]
    rw [sum_ginvComp_gComp_mixed C hx ρ
      (fun ν => ∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))]
  rw [Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun l _ => hinner ρ l))]

/-- The trace of the second partial derivatives is the d'Alembertian plus the raised connection
contraction. -/
lemma sum_ginvComp_deriv_deriv_eq_dalembertian {d : ℕ} (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) (x : SpaceTime d) (hφ : φ x ≠ 0) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x) =
      C.covariantDalembertian φ x
        + φ x * (∑ l, (∂_ l φ x / φ x) *
            (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x l σ ν)) := by
  have hfac : (∑ ρ, (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x ρ σ ν) * ∂_ ρ φ x)
      = φ x * (∑ l, (∂_ l φ x / φ x) *
          (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x l σ ν)) := by
    have hterm : ∀ ρ : Fin 1 ⊕ Fin d,
        (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x ρ σ ν) * ∂_ ρ φ x
          = φ x * ((∂_ ρ φ x / φ x) *
              (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x ρ σ ν)) := by
      intro ρ
      field_simp
    rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ), Finset.mul_sum]
  rw [sum_ginvComp_deriv_deriv_eq C φ x, hfac]

/-- The divergence of the inverse metric in either order of summation. -/
lemma sum_deriv_ginv_order {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    (∑ l, ∑ σ, (∂_ l φ x / φ x) * ∂_ σ (fun y => C.ginvComp y σ l) x)
      = ∑ ρ, ∑ l, ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ => by ring

/-- The summand of the trace of the conformal Ricci tensor over a base metric: `g^{σν}` times a
Ricci component of `φ² g` expands, by the closed form of that component, into the fourteen terms
whose sums are evaluated separately. -/
lemma summand_ginvComp_ricciComp_conformal_sq {d : ℕ} (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin d) :
    C.ginvComp x σ ν * (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν
      = C.ginvComp x σ ν * C.ricciComp x σ ν
        + C.ginvComp x σ ν * (((∂_ σ (fun y => ∂_ ν φ y) x * φ x - ∂_ ν φ x * ∂_ σ φ x) / φ x ^ 2
            - (d : ℝ) * ((∂_ ν (fun y => ∂_ σ φ y) x * φ x - ∂_ σ φ x * ∂_ ν φ x) / φ x ^ 2)))
        + C.ginvComp x σ ν * (-(∑ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (fun y => C.gComp y σ ν) x *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x))))
        + C.ginvComp x σ ν * (∑ ρ : Fin 1 ⊕ Fin d, ∂_ ν (fun y => C.gComp y ρ σ) x *
            (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x ρ m * (∂_ m φ x / φ x)))
        + C.ginvComp x σ ν * (-C.gComp x σ ν *
            (∑ ρ, ∑ l, ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)))
        + C.ginvComp x σ ν * (-C.gComp x σ ν * (∑ ρ, ∑ l, C.ginvComp x ρ l *
            ((∂_ ρ (fun y => ∂_ l φ y) x * φ x - ∂_ l φ x * ∂_ ρ φ x) / φ x ^ 2)))
        + C.ginvComp x σ ν * (∑ ρ, ∑ l, C.gComp x ρ σ *
            (∂_ ν (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x)))
        + C.ginvComp x σ ν * (((d : ℝ) - 1) *
            (∑ l, (∂_ l φ x / φ x) * C.christoffel x l ν σ))
        + C.ginvComp x σ ν * (-C.gComp x ν σ * (∑ ρ, ∑ l, C.christoffel x ρ ρ l *
            (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x))))
        + C.ginvComp x σ ν * (∑ ρ, ∑ l, C.christoffel x ρ ν l * C.gComp x ρ σ *
            (∑ m, C.ginvComp x l m * (∂_ m φ x / φ x)))
        + C.ginvComp x σ ν * (∑ ρ, ∑ l, C.gComp x ν l *
            (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)) * C.christoffel x l ρ σ)
        + C.ginvComp x σ ν * (((d : ℝ) - 1) * (∂_ σ φ x / φ x) * (∂_ ν φ x / φ x))
        + C.ginvComp x σ ν * (-((d : ℝ) - 1) * C.gComp x σ ν *
            (∑ ρ, (∂_ ρ φ x / φ x) * (∑ m, C.ginvComp x ρ m * (∂_ m φ x / φ x)))) := by
  rw [ricciComp_conformal_sq_closed C φ x hdom hgC2 hφ hc2 σ ν]
  ring


/-- The contracted Christoffel trace of the conformal Ricci scalar: `∑_l (∂_l φ / φ)` times the
trace `∑_{σν} g^{σν} Γ^l_{σν}` is minus the divergence of the inverse metric minus the trace
contracted with `g^{lρ} Γ^a_{ρa}`, the identity `∑_{σa} g^{σν} Γ^l_{σν} = -∂_σ g^{σl} -
g^{lρ} Γ^a_{ρa}` summed against the gradient. -/
lemma sum_grad_christoffel_trace {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x) :
    (∑ l, (∂_ l φ x / φ x) * (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x l σ ν))
      = - (∑ ρ, ∑ l, ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x))
        - ∑ l, (∂_ l φ x / φ x) * (∑ ρ, C.ginvComp x l ρ * (∑ a, C.christoffel x a ρ a)) := by
  have hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x :=
    fun a b => (hgC2 a b).differentiableAt (by norm_num)
  have hswap : ∀ (l σ : Fin 1 ⊕ Fin d),
      ∂_ σ (fun y => C.ginvComp y l σ) x = ∂_ σ (fun y => C.ginvComp y σ l) x := by
    intro l σ
    refine SpaceTime.deriv_eq_of_eventuallyEq σ ?_
    filter_upwards [hdom] with y hy
    exact C.ginvComp_symm hy l σ
  have hterm : ∀ l : Fin 1 ⊕ Fin d,
      (∂_ l φ x / φ x) * (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x l σ ν)
        = -((∂_ l φ x / φ x) * (∑ σ, ∂_ σ (fun y => C.ginvComp y l σ) x))
          - (∂_ l φ x / φ x) *
              (∑ b, C.ginvComp x l b * (∑ a, C.christoffel x a b a)) := by
    intro l
    rw [C.sum_ginvComp_mul_christoffel hdom hgD l]
    have hdist : (∑ b, ∑ a, C.ginvComp x l b * C.christoffel x a b a)
        = ∑ b, C.ginvComp x l b * (∑ a, C.christoffel x a b a) :=
      Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
    rw [hdist]
    ring
  rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_sub_distrib]
  have hstep1 : (∑ l, (∂_ l φ x / φ x) * (∑ σ, ∂_ σ (fun y => C.ginvComp y l σ) x))
      = ∑ l, ∑ σ, (∂_ l φ x / φ x) * ∂_ σ (fun y => C.ginvComp y σ l) x := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [hswap l σ]
  rw [Finset.sum_neg_distrib, hstep1, sum_deriv_ginv_order]

/-- The trace of the conformal Ricci tensor against the base inverse metric, in closed form. -/
lemma sum_ginvComp_ricciComp_conformal_sq {d : ℕ} (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) :
    (∑ σ, ∑ ν, C.ginvComp x σ ν * (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν)
      = C.ricciScalar x - 2 * (d : ℝ) * C.covariantDalembertian φ x / φ x
        + ((d : ℝ) * (3 - (d : ℝ))) *
            ((∑ μ, ∑ τ, C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2) := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x :=
    fun a b => (hgC2 a b).differentiableAt (by norm_num)
  set Aa : ℝ := ∑ ρ, ∑ l, ∂_ ρ (fun y => C.ginvComp y ρ l) x * (∂_ l φ x / φ x) with hAdef
  set Gt : ℝ := ∑ l, (∂_ l φ x / φ x) *
    (∑ ρ, C.ginvComp x l ρ * (∑ a, C.christoffel x a ρ a)) with hGt
  set Ht : ℝ := ∑ σ, ∑ ν, C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x with hHt
  set Sq : ℝ := ∑ σ, ∑ ν, C.ginvComp x σ ν * (∂_ σ φ x * ∂_ ν φ x) with hSq
  set Gm : ℝ := ∑ l, (∂_ l φ x / φ x) *
    (∑ σ, ∑ ν, C.ginvComp x σ ν * C.christoffel x l σ ν) with hGm
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ν _ =>
    summand_ginvComp_ricciComp_conformal_sq C φ x hdom hgC2 hφ hc2 σ ν))]
  simp only [Finset.sum_add_distrib]
  have hR : (∑ σ, ∑ ν, C.ginvComp x σ ν * C.ricciComp x σ ν) = C.ricciScalar x :=
    (CoordinateMetric.ricciScalar_def C x).symm
  rw [hR, sum_ginvComp_conformal_hessian_part C φ x hc2,
    sum_ginvComp_deriv_gComp_grad C φ x hdom,
    sum_ginvComp_deriv_gComp_vec_grad C φ x hdom hgC2,
    sum_ginvComp_gComp_const_neg C hx Aa, sum_ginvComp_gComp_const_neg C hx _,
    sum_ginvComp_shift_vert C φ x hx, sum_ginvComp_conformal_christoffel C φ x,
    sum_ginvComp_gComp_christoffel C φ x hx, sum_ginvComp_christoffel_vert C φ x hx,
    sum_ginvComp_christoffel_horiz C φ x hx, sum_ginvComp_conformal_grad_sq C φ x,
    sum_ginvComp_gComp_grad_div C φ x hx]
  rw [sum_ginvComp_hess_div C φ x]
  rw [← hAdef, ← hGt, ← hHt, ← hSq, ← hGm]
  have hswap : ∀ (l σ : Fin 1 ⊕ Fin d),
      ∂_ σ (fun y => C.ginvComp y l σ) x = ∂_ σ (fun y => C.ginvComp y σ l) x := by
    intro l σ
    refine SpaceTime.deriv_eq_of_eventuallyEq σ ?_
    filter_upwards [hdom] with y hy
    exact C.ginvComp_symm hy l σ
  have hGmrel : Gm = -Aa - Gt := by
    rw [hGm, hAdef, hGt]
    exact sum_grad_christoffel_trace C φ x hdom hgC2
  have hHrel : Ht = C.covariantDalembertian φ x + φ x * Gm := by
    rw [hHt, hGm]
    exact sum_ginvComp_deriv_deriv_eq_dalembertian C φ x hφ
  have hSq2 : Sq = ∑ μ, ∑ τ, C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x := by
    rw [hSq]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [hHrel, hGmrel, hSq2]
  field_simp
  ring

/-!

## B. The conformal scalar curvature

Summing the traces of the parts of the conformal Ricci tensor gives the scalar curvature of `φ² g`.
The contracted Christoffel symbols turn the connection terms into the d'Alembertian of `φ`, and
the gradient terms combine into the coefficient `d (3 - d)` of `|∂φ|² / φ²`.

-/

/-- The scalar curvature of `φ² g` for an arbitrary base metric in `d + 1` dimensions:
`R(φ² g) = φ⁻² (R - 2 d □φ / φ + d (3 - d) |∂φ|² / φ²)`. -/
lemma ricciScalar_conformal_sq {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) :
    (conformal C (fun y => φ y ^ 2)).ricciScalar x =
      (φ x ^ 2)⁻¹ * (C.ricciScalar x - 2 * (d : ℝ) * C.covariantDalembertian φ x / φ x
        + ((d : ℝ) * (3 - (d : ℝ))) *
            ((∑ μ, ∑ τ, C.ginvComp x μ τ * ∂_ μ φ x * ∂_ τ φ x) / φ x ^ 2)) := by
  have hfac : (∑ σ, ∑ ν, (φ x ^ 2)⁻¹ * C.ginvComp x σ ν *
      (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν)
      = (φ x ^ 2)⁻¹ * (∑ σ, ∑ ν, C.ginvComp x σ ν *
          (conformal C (fun y => φ y ^ 2)).ricciComp x σ ν) := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, mul_assoc]
  rw [CoordinateMetric.ricciScalar_def]
  simp only [conformal_ginvComp]
  rw [hfac, sum_ginvComp_ricciComp_conformal_sq C φ x hdom hgC2 hφ hc2]

/-- The Einstein–Fokker identity in four dimensions: the scalar curvature of `φ² g` is
`φ⁻² (R - 6 □φ / φ)`. -/
lemma ricciScalar_conformal_sq_three (C : CoordinateMetric 3) (φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ a b, ContDiffAt ℝ 2 (fun y => C.gComp y a b) x)
    (hφ : φ x ≠ 0) (hc2 : ContDiffAt ℝ 2 φ x) :
    (conformal C (fun y => φ y ^ 2)).ricciScalar x =
      (φ x ^ 2)⁻¹ * (C.ricciScalar x - 6 * C.covariantDalembertian φ x / φ x) := by
  rw [ricciScalar_conformal_sq C φ x hdom hgC2 hφ hc2]
  have hφ2 : φ x ^ 2 ≠ 0 := pow_ne_zero 2 hφ
  field_simp
  ring

end Metrics.Conformal

end GeneralRelativity
