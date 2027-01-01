/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import Physlib.SpaceAndTime.SpaceTime.Derivatives

/-!

# The covariant Hessian of a scalar field

The second covariant derivative of a scalar field and its contraction with the inverse metric, the
d'Alembertian

## i. Overview

The second partial derivatives of a scalar field are not components of a tensor, since the
connection contributes to how they change between charts. Their covariant version,
`∇_σ∇_ν φ = ∂_σ∂_ν φ - Γ^ρ_{σν} ∂_ρ φ`, is a tensor, symmetric because the connection is torsion
free and the partial derivatives commute. Contracting it with the inverse metric gives the
d'Alembertian `□φ = g^{σν} ∇_σ∇_ν φ`, the curved-space wave operator that appears in the conformal
Ricci tensor and, in the conformally flat case, in Nordström's field equation.

For a metric that is constant in a neighbourhood of the point the connection vanishes, so the
covariant Hessian is the matrix of second partial derivatives and the d'Alembertian is the flat
contraction. These are the forms used by `CoordinateMetric/MinkowskiDalembertian.lean`.

## ii. Key results

- `CoordinateMetric.covariantHessian` : the covariant Hessian `∇_σ∇_ν φ`, and
  `deriv_deriv_eq_covariantHessian_add` : its relation to the second partial derivatives.
- `CoordinateMetric.covariantHessian_symm` : symmetry in the two derivative indices.
- `CoordinateMetric.covariantDalembertian` : the d'Alembertian `g^{σν} ∇_σ∇_ν φ` of a scalar.
- `CoordinateMetric.covariantHessian_const`, `covariantDalembertian_const` : the second partial
  derivatives for a metric that is constant in a neighbourhood.

## iii. Table of contents

- A. The covariant Hessian
  - A.1. Definition and symmetry
  - A.2. The d'Alembertian
- B. Metrics constant near a point

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]

-/

@[expose] public section

namespace GeneralRelativity

namespace CoordinateMetric

open SpaceTime

/-!

## A. The covariant Hessian

The connection correction removes the chart dependence of the second partial derivatives, and the
inverse metric contracts the result into a scalar.

-/

/-!

### A.1. Definition and symmetry

The correction is the contraction of the connection with the gradient of the field, and the
symmetry of the covariant Hessian is the symmetry of the connection in its lower indices.

-/

/-- The covariant Hessian of a scalar field: `∇_σ∇_ν φ = ∂_σ∂_ν φ - Γ^ρ_{σν} ∂_ρ φ`, the second
partial derivatives corrected by the connection. -/
noncomputable def covariantHessian {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (σ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ σ (fun y => ∂_ ν φ y) x - ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ σ ν * ∂_ ρ φ x

/-- Component form of the covariant Hessian:
`∇_σ∇_ν φ = ∂_σ∂_ν φ - ∑ ρ, Γ^ρ_{σν} ∂_ρ φ`. -/
lemma covariantHessian_def {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (σ ν : Fin 1 ⊕ Fin d) :
    C.covariantHessian φ x σ ν =
      ∂_ σ (fun y => ∂_ ν φ y) x - ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ σ ν * ∂_ ρ φ x :=
  rfl

/-- The second partial derivatives as the covariant Hessian plus the connection correction:
`∂_σ∂_ν φ = ∇_σ∇_ν φ + ∑ ρ, Γ^ρ_{σν} ∂_ρ φ`. -/
lemma deriv_deriv_eq_covariantHessian_add {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (σ ν : Fin 1 ⊕ Fin d) :
    ∂_ σ (fun y => ∂_ ν φ y) x =
      C.covariantHessian φ x σ ν + ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ σ ν * ∂_ ρ φ x := by
  rw [covariantHessian_def]
  ring

/-- The covariant Hessian of a twice continuously differentiable scalar is symmetric in its two
derivative indices, by the symmetry of the connection and the commutation of the partial
derivatives. -/
lemma covariantHessian_symm {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    {x : SpaceTime d} (hφ : ContDiffAt ℝ 2 φ x) (σ ν : Fin 1 ⊕ Fin d) :
    C.covariantHessian φ x σ ν = C.covariantHessian φ x ν σ := by
  have hsum : (∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ σ ν * ∂_ ρ φ x)
      = ∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ ν σ * ∂_ ρ φ x :=
    Finset.sum_congr rfl fun ρ _ => by rw [C.christoffel_symm x ρ σ ν]
  rw [covariantHessian_def, covariantHessian_def, SpaceTime.deriv_commute_apply σ ν hφ, hsum]

/-!

### A.2. The d'Alembertian

The inverse metric contracts the covariant Hessian into the curved-space wave operator.

-/

/-- The d'Alembertian of a scalar field: the inverse metric contracted against the covariant
Hessian, `□φ = ∑ σ ν, g^{σν} ∇_σ∇_ν φ`. -/
noncomputable def covariantDalembertian {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) : ℝ :=
  ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d, C.ginvComp x σ ν * C.covariantHessian φ x σ ν

/-- Component form of the d'Alembertian: `□φ = ∑ σ ν, g^{σν} ∇_σ∇_ν φ`. -/
lemma covariantDalembertian_def {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) :
    C.covariantDalembertian φ x =
      ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * C.covariantHessian φ x σ ν :=
  rfl

/-!

## B. Metrics constant near a point

If the metric is constant in a neighbourhood of the point, the connection vanishes there, so the
covariant Hessian is the matrix of second partial derivatives.

-/

/-- For a metric that is constant in a neighbourhood of the point, the covariant Hessian is the
matrix of second partial derivatives. -/
lemma covariantHessian_const {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (σ ν : Fin 1 ⊕ Fin d) :
    C.covariantHessian φ x σ ν = ∂_ σ (fun y => ∂_ ν φ y) x := by
  rw [covariantHessian_def, show (∑ ρ : Fin 1 ⊕ Fin d, C.christoffel x ρ σ ν * ∂_ ρ φ x) = 0 from by
    simp [C.christoffel_const x hg], sub_zero]

/-- For a metric that is constant in a neighbourhood of the point, the d'Alembertian is the
inverse metric contracted against the second partial derivatives. -/
lemma covariantDalembertian_const {d : ℕ} (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.covariantDalembertian φ x =
      ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x := by
  simp only [covariantDalembertian_def, covariantHessian_const C φ x hg]

end CoordinateMetric

end GeneralRelativity
