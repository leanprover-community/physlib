/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PhyslibAlpha.Cosmology.Inflation.Perturbations.Constraints

/-!
# Scalar sector of a quadratic cosmological action

Determine the lapse, shift and bulk action from one set of time-dependent coefficients.

## i. Overview

A scalar sector supplies the scale factor and four coefficients in cosmic time.
The dynamical input is one curvature history. For nonzero momentum k, stationarity
fixes the lapse and shift uniquely wherever the scale factor a and mixing
coefficient Θ are nonzero.
The boundary term, pump and sound speed all use the same coefficients.

## ii. Key results

- `stationary_iff` characterizes the unique auxiliary solution.
- `eliminate` splits the density into the physical bulk and a total derivative.

## iii. Table of contents

- A. Fields and coefficients
- B. Reduction in cosmic time
- C. Pump and sound speed

## iv. References

- Kobayashi, Yamaguchi and Yokoyama, [Generalized G-inflation](https://arxiv.org/pdf/1105.5723#page=9),
  Eqs. (4.24) and (4.29)–(4.33). [ref: kobayashi2011]
-/

@[expose] public noncomputable section
namespace Cosmology.Inflation.Perturbations

/-!
## A. Fields and coefficients
-/

/-- Coefficients of the unitary-gauge scalar action as functions of cosmic time. -/
structure ScalarSector where
  /-- Scale factor. -/
  a : ℝ → ℝ
  /-- Tensor kinetic coefficient Gₜ. -/
  tensorKinetic : ℝ → ℝ
  /-- Tensor gradient coefficient Fₜ. -/
  tensorGradient : ℝ → ℝ
  /-- Coefficient Σ of the squared lapse perturbation. -/
  sigma : ℝ → ℝ
  /-- Mixing coefficient Θ of the lapse and shift. -/
  theta : ℝ → ℝ

namespace ScalarSector

/-- Nondynamical variables of one real scalar mode at a fixed event. -/
@[ext] structure Auxiliary where
  /-- Lapse perturbation. -/
  lapse : ℝ
  /-- Scalar shift potential. -/
  shift : ℝ

variable (s : ScalarSector) (k : ℝ) (q : ℝ → ℝ) (t : ℝ)

/-- Unreduced density evaluated on the curvature history and auxiliary fields. -/
def raw (x : Auxiliary) : ℝ :=
  Constraints.raw (s.a t) (s.tensorKinetic t) (s.tensorGradient t) (s.sigma t)
    (s.theta t) k (q t) (deriv q t) x.lapse x.shift

/-- Variation at fixed curvature history in the two auxiliary directions. -/
def Stationary (x : Auxiliary) : Prop :=
  deriv (fun n => s.raw k q t { x with lapse := n }) x.lapse = 0 ∧
  deriv (fun b => s.raw k q t { x with shift := b }) x.shift = 0

/-- Solution of the two scalar constraints, using the Fourier inverse Laplacian. -/
def auxiliary : Auxiliary :=
  let n := s.tensorKinetic t * deriv q t / s.theta t
  ⟨n, -s.a t ^ 2 / (s.theta t * k ^ 2) * (s.sigma t * n +
    3 * s.theta t * deriv q t + s.tensorKinetic t * k ^ 2 / s.a t ^ 2 * q t)⟩

variable {s k t}

lemma stationary_iff (ha : s.a t ≠ 0) (hk : k ≠ 0) (hm : s.theta t ≠ 0) (x : Auxiliary) :
    s.Stationary k q t x ↔ x = s.auxiliary k q t := by
  rw [Auxiliary.ext_iff]
  exact Constraints.solve ha hk hm (s.tensorKinetic t) (s.tensorGradient t)
    (s.sigma t) (q t) (deriv q t) x.lapse x.shift

/-!
## B. Reduction in cosmic time
-/

variable (s k t)

/-- Coefficient of the surface term from integrating the mixed velocity term. -/
def mixing : ℝ := s.a t * s.tensorKinetic t ^ 2 / s.theta t

/-- Scalar kinetic coefficient Gₛ. -/
def kinetic : ℝ := Constraints.kinetic (s.tensorKinetic t) (s.sigma t) (s.theta t)

/-- Scalar gradient coefficient Fₛ. -/
def gradient : ℝ := Constraints.gradient (s.a t) (s.tensorGradient t) (deriv s.mixing t)

/-- Boundary contribution evaluated at a cosmic time endpoint. -/
def boundary : ℝ := s.mixing t * k ^ 2 * q t ^ 2

variable {s k q t}

/-- Substitution of the unique stationary pair leaves a total time derivative. -/
lemma eliminate (ha : s.a t ≠ 0) (hk : k ≠ 0) (hm : s.theta t ≠ 0)
    (hq : DifferentiableAt ℝ q t) (hb : DifferentiableAt ℝ s.mixing t) :
    s.raw k q t (s.auxiliary k q t) =
      s.a t ^ 3 * (s.kinetic t * deriv q t ^ 2 - s.gradient t * k ^ 2 / s.a t ^ 2 * q t ^ 2) +
      deriv (s.boundary k q) t := by
  have h := Constraints.eliminate ha hk hm hq.hasDerivAt hb.hasDerivAt
    (G := s.tensorKinetic t) (F := s.tensorGradient t) (S := s.sigma t)
    (n := (s.auxiliary k q t).lapse) (β := (s.auxiliary k q t).shift)
    rfl ((stationary_iff q ha hk hm (s.auxiliary k q t)).mpr rfl)
  unfold raw kinetic gradient boundary
  exact h

/-!
## C. Pump and sound speed
-/

/-- Positive branch of the curvature pump field, evaluated in cosmic time. -/
def pump (s : ScalarSector) (t : ℝ) := Real.sqrt (2 * s.a t ^ 2 * s.kinetic t)

/-- Nonnegative branch of the scalar propagation speed. -/
def soundSpeed (s : ScalarSector) (t : ℝ) := Real.sqrt (s.gradient t / s.kinetic t)

end ScalarSector
end Cosmology.Inflation.Perturbations
