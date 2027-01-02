/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.General.Riemann.Basic

/-!

# Kretschmann scalar

The fully contracted square of the Riemann tensor.

## i. Overview

Contracting `R_{ρσμν}` with its fully raised copy gives the Kretschmann scalar
`K = R_{ρσμν} R^{ρσμν}`, the curvature invariant of the Riemann tensor. It is the Riemann analogue
of the Ricci scalar of `Ricci/Scalar.lean`: a single scalar built from the curvature by contracting
every index against the inverse metric, quadratic in the curvature rather than linear. Writing the
raised copy as `g^{ρα} g^{σβ} g^{μγ} g^{νδ} R_{αβγδ}` keeps the definition at the level of the
covariant curvature and the contravariant metric components, so no further curvature data is
needed. Flat spacetime has vanishing curvature and hence a vanishing Kretschmann scalar. Being
built only from the curvature, the invariant cannot be removed by a change of coordinates, which
is why it is used to tell genuine curvature from a coordinate effect and to detect curvature
singularities, where it diverges.

## ii. Key results

- `kretschmannOfRiemann` : the Kretschmann scalar `K = ∑ ρ σ μ ν, R_{ρσμν} R^{ρσμν}`.
- `kretschmannOfRiemann_flat` : the flat Riemann tensor gives a vanishing Kretschmann scalar.

## iii. Table of contents

- A. The Kretschmann scalar

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. The Kretschmann scalar

Raising all four indices with the inverse metric and contracting turns the covariant curvature into
a scalar quadratic in `R`.

-/

/-- The Kretschmann scalar `K = R_{ρσμν} R^{ρσμν}`, the fully contracted square of the covariant
Riemann tensor against the contravariant metric components. -/
noncomputable def kretschmannOfRiemann {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (R : RiemannTensor d) : ℝ :=
  ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d, ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
    R.component ρ σ μ ν *
      ∑ α : Fin 1 ⊕ Fin d, ∑ β : Fin 1 ⊕ Fin d, ∑ γ : Fin 1 ⊕ Fin d, ∑ δ : Fin 1 ⊕ Fin d,
        ginv ρ α * ginv σ β * ginv μ γ * ginv ν δ * R.component α β γ δ

/-- The Kretschmann scalar is the contraction `∑ ρ σ μ ν, R_{ρσμν} R^{ρσμν}`, with every index of
the second copy raised by the inverse metric. -/
lemma kretschmannOfRiemann_def {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (R : RiemannTensor d) :
    kretschmannOfRiemann ginv R =
      ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d, ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        R.component ρ σ μ ν *
          ∑ α : Fin 1 ⊕ Fin d, ∑ β : Fin 1 ⊕ Fin d, ∑ γ : Fin 1 ⊕ Fin d,
            ∑ δ : Fin 1 ⊕ Fin d,
            ginv ρ α * ginv σ β * ginv μ γ * ginv ν δ * R.component α β γ δ := rfl

/-- The flat Riemann tensor gives a vanishing Kretschmann scalar. -/
@[simp]
lemma kretschmannOfRiemann_flat {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) :
    kretschmannOfRiemann ginv (RiemannTensor.flat d) = 0 := by
  simp [kretschmannOfRiemann_def]

end GeneralRelativity
