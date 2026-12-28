/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Hessian
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!

# Galileon total-derivative structure and scalar-field shift symmetry

One-dimensional total-derivative structure and curved-spacetime scalar-field shift symmetry of
Galileon theories.

## i. Overview

Horndeski's theorem characterises the most general scalar–tensor theory yielding second-order
field equations. Its shift-symmetric subsector, the Galileon theories, remains second order
because higher-derivative interaction terms reduce to total derivatives under constant velocity
shifts `φ' ↦ φ' + c`, while exact Galileon shift symmetry forbids a scalar potential.

This module packages `CubicGalileon` and formalises the one-dimensional core and the
curved-spacetime scalar-field sector of those mechanisms:

- `C.density v a t = C.c3 * (φ')² φ''` is the total derivative `d/dt (C.c3 * (φ')³ / 3)`
  (`CubicGalileon.density_hasDerivAt`);
- shifting `φ' ↦ φ' + c` changes `(φ')² φ''` by a total derivative (`shift_total_derivative`);
- on a coordinate chart the squared gradient `gradientSq` and the second-derivative contraction
  `box` are invariant under constant shifts `φ ↦ φ + c`, and the covariant cubic Galileon density
  inherits that shift invariance.

## ii. Key results

- `CubicGalileon`, `CubicGalileon.density` : cubic Galileon model and 1D density `c₃ (φ')² φ''`.
- `cubic_total_derivative`, `CubicGalileon.density_hasDerivAt` : `(v t)² a t = d/dt (v³ / 3)`
  whenever `v' = a`.
- `shift_total_derivative` : shifting velocity by `c` preserves total-derivative structure.
- `shift`, `gradientSq`, `box` : constant shift `φ ↦ φ + c`, squared gradient
  `g^{μν} ∂_μ φ ∂_ν φ`, and second-derivative contraction `g^{μν} ∂_μ ∂_ν φ`.
- `gradientSq_shift`, `box_shift`, `covariantDalembertian_shift`,
  `CubicGalileon.covariantDensity_shift` : constant-shift invariance of the scalar-field
  invariants and the cubic Galileon density.
- `box_eq_covariantDalembertian_add`, `box_eq_covariantDalembertian_of_const` : the coordinate
  second-derivative contraction, the covariant d'Alembertian, and their agreement for metrics
  constant near the point.

## iii. Table of contents

- A. Cubic Galileon total derivative and shift symmetry
- B. Curved-spacetime scalar field and shift symmetry

## iv. References

* Alberto Nicolis, Riccardo Rattazzi, and Enrico Trincherini, *The Galileon as a Local Modification
  of Gravity*, *Physical Review D* (2009), Sec. II-III (https://arxiv.org/pdf/0811.2197#page=2).
  [ref: NicolisRattazziTrincherini2009]
* Gregory Walter Horndeski, *Second-Order Scalar-Tensor Field Equations in a Four-Dimensional
  Space*, *International Journal of Theoretical Physics* 10, pp. 363-384 (1974), Sec. 2-4.
  [ref: Horndeski1974]
* Cédric Deffayet, Stanley Deser, and Gilles Esposito-Farèse, *Generalized Galileons: All Scalar
  Models Whose Curved Background Extensions Maintain Second-Order Field Equations and
  Stress-Tensors*, *Physical Review D* (2009), Sec. II (https://arxiv.org/pdf/0906.1967#page=2).
  [ref: DeffayetDeserEspositoFarese2009]
* Cédric Deffayet et al., *From k-essence to Generalised Galileons*, *Physical Review D* (2011),
  Sec. II-III (https://arxiv.org/pdf/1103.3260#page=2). [ref: DeffayetGaoSteerZahariade2011]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace Galileon

open CoordinateMetric SpaceTime
open scoped SpaceTime

/-!

## A. Cubic Galileon total derivative and shift symmetry

Expressing the cubic Galileon 1D density as an exact total time derivative guarantees second-order
equations of motion, while shift symmetry eliminates any non-constant potential.

-/

/-- Cubic Galileon scalar–tensor theory parameterized by its cubic interaction coupling `c₃`. -/
structure CubicGalileon where
  /-- Dimensionless cubic Galileon self-interaction coupling `c₃`. -/
  c3 : ℝ

/-- Scaled 1D cubic Galileon density `c₃ (φ')² φ''` for a `CubicGalileon` model, with velocity
`v = φ'` and acceleration `a = φ''`. -/
def CubicGalileon.density (C : CubicGalileon) (v a : ℝ → ℝ) (t : ℝ) : ℝ :=
  C.c3 * (v t ^ 2 * a t)

/-- In one dimension, `(φ')² φ''` is the total derivative `d/dt ((φ')³ / 3)`. -/
lemma cubic_total_derivative (v a : ℝ → ℝ) (t : ℝ) (hv : HasDerivAt v (a t) t) :
    HasDerivAt (fun s => v s ^ 3 / 3) (v t ^ 2 * a t) t := by
  have h := (hv.pow 3).div_const 3
  convert h using 1
  ring

/-- The scaled cubic Galileon density `C.density v a t` is the exact total derivative
`d/dt (C.c3 * v(t)³ / 3)`. -/
lemma CubicGalileon.density_hasDerivAt (C : CubicGalileon) (v a : ℝ → ℝ) (t : ℝ)
    (hv : HasDerivAt v (a t) t) :
    HasDerivAt (fun s => C.c3 * (v s ^ 3 / 3)) (C.density v a t) t :=
  (cubic_total_derivative v a t hv).const_mul C.c3

/-- Shifting velocity by a constant `c` preserves the total-derivative structure of the cubic
Galileon density. -/
lemma shift_total_derivative (v a : ℝ → ℝ) (t c : ℝ) (hv : HasDerivAt v (a t) t) :
    HasDerivAt (fun s => (v s + c) ^ 3 / 3) ((v t + c) ^ 2 * a t) t :=
  cubic_total_derivative (fun s => v s + c) a t (hv.add_const c)

/-!

## B. Curved-spacetime scalar field and shift symmetry

On a coordinate chart the scalar field `φ : SpaceTime d → ℝ` has squared gradient
`(∂φ)² = g^{μν} ∂_μ φ ∂_ν φ` and second-derivative contraction `g^{μν} ∂_μ ∂_ν φ`. A constant
shift `φ ↦ φ + c` changes neither first nor second partial derivatives, so both invariants and the
cubic Galileon density are shift invariant. The coordinate contraction differs from the covariant
d'Alembertian by the contracted Christoffel term and agrees with it when the metric is constant
near the point.

-/

variable {d : ℕ}

/-- Shift a scalar field by a constant: `φ ↦ φ + c`. -/
def shift (φ : SpaceTime d → ℝ) (c : ℝ) : SpaceTime d → ℝ :=
  fun x => φ x + c

@[simp] lemma shift_apply (φ : SpaceTime d → ℝ) (c : ℝ) (x : SpaceTime d) :
    shift φ c x = φ x + c :=
  rfl

/-- A constant shift leaves all first partial derivatives unchanged. -/
@[simp] lemma deriv_shift (μ : Fin 1 ⊕ Fin d) (φ : SpaceTime d → ℝ) (c : ℝ)
    (hφ : Differentiable ℝ φ) :
    ∂_ μ (shift φ c) = ∂_ μ φ := by
  funext x
  show ∂_ μ (fun y : SpaceTime d => φ y + c) x = ∂_ μ φ x
  simpa [SpaceTime.deriv_const_at] using
    SpaceTime.deriv_add_at μ (hφ x) (differentiableAt_const c)

/-- A constant shift leaves all second partial derivatives unchanged. -/
lemma deriv_deriv_shift (σ ν : Fin 1 ⊕ Fin d) (φ : SpaceTime d → ℝ) (c : ℝ)
    (hφ : Differentiable ℝ φ) :
    ∂_ σ (fun y => ∂_ ν (shift φ c) y) = ∂_ σ (fun y => ∂_ ν φ y) := by
  rw [deriv_shift ν φ c hφ]

/-- Squared gradient `(∂φ)² = ∑ μ ν, g^{μν} ∂_ μ φ ∂_ ν φ` of a scalar field. -/
noncomputable def gradientSq (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
    C.ginvComp x μ ν * ∂_ μ φ x * ∂_ ν φ x

/-- Second-derivative contraction `∑ μ ν, g^{μν} ∂_ μ ∂_ ν φ` of a scalar field. -/
noncomputable def box (C : CoordinateMetric d) (φ : SpaceTime d → ℝ)
    (x : SpaceTime d) : ℝ :=
  ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
    C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x

/-- A constant shift leaves the squared gradient unchanged. -/
lemma gradientSq_shift (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (c : ℝ)
    (hφ : Differentiable ℝ φ) (x : SpaceTime d) :
    gradientSq C (shift φ c) x = gradientSq C φ x := by
  simp only [gradientSq]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [deriv_shift μ φ c hφ, deriv_shift ν φ c hφ]

/-- A constant shift leaves the second-derivative contraction unchanged. -/
lemma box_shift (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (c : ℝ)
    (hφ : Differentiable ℝ φ) (x : SpaceTime d) :
    box C (shift φ c) x = box C φ x := by
  simp only [box]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [deriv_deriv_shift σ ν φ c hφ]

/-- The coordinate second-derivative contraction is the covariant d'Alembertian plus the
contracted connection term:
`∑ σ ν, g^{σν} ∂_σ ∂_ν φ = □φ + ∑ ρ, (∑ σ ν, g^{σν} Γ^ρ_{σν}) ∂_ ρ φ`. -/
lemma box_eq_covariantDalembertian_add (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) (x : SpaceTime d) :
    box C φ x = C.covariantDalembertian φ x +
      ∑ ρ : Fin 1 ⊕ Fin d,
        (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          C.ginvComp x σ ν * C.christoffel x ρ σ ν) * ∂_ ρ φ x := by
  simp only [box]
  rw [CoordinateMetric.covariantDalembertian_def]
  have hterm : ∀ σ ν : Fin 1 ⊕ Fin d,
      C.ginvComp x σ ν * ∂_ σ (fun y => ∂_ ν φ y) x =
        C.ginvComp x σ ν * C.covariantHessian φ x σ ν +
          ∑ ρ : Fin 1 ⊕ Fin d,
            C.ginvComp x σ ν * (C.christoffel x ρ σ ν * ∂_ ρ φ x) := by
    intro σ ν
    rw [CoordinateMetric.deriv_deriv_eq_covariantHessian_add, mul_add, Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  calc
    (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d, ∑ ρ : Fin 1 ⊕ Fin d,
        C.ginvComp x σ ν * (C.christoffel x ρ σ ν * ∂_ ρ φ x))
      = ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d, ∑ ρ : Fin 1 ⊕ Fin d,
          C.ginvComp x σ ν * C.christoffel x ρ σ ν * ∂_ ρ φ x := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
          refine Finset.sum_congr rfl fun ρ _ => ?_
          ring
    _ = ∑ σ : Fin 1 ⊕ Fin d, ∑ ρ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          C.ginvComp x σ ν * C.christoffel x ρ σ ν * ∂_ ρ φ x := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          exact Finset.sum_comm
    _ = ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
          C.ginvComp x σ ν * C.christoffel x ρ σ ν * ∂_ ρ φ x := Finset.sum_comm
    _ = ∑ ρ : Fin 1 ⊕ Fin d,
          (∑ σ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
            C.ginvComp x σ ν * C.christoffel x ρ σ ν) * ∂_ ρ φ x := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_mul]

/-- For a metric constant near the point, the coordinate second-derivative contraction is the
covariant d'Alembertian. -/
lemma box_eq_covariantDalembertian_of_const (C : CoordinateMetric d)
    (φ : SpaceTime d → ℝ) (x : SpaceTime d)
    (hconst : ∀ᶠ y in nhds x, C.g y = C.g x) :
    box C φ x = C.covariantDalembertian φ x :=
  (C.covariantDalembertian_const φ x hconst).symm

/-- A constant shift leaves the covariant d'Alembertian unchanged. -/
lemma covariantDalembertian_shift (C : CoordinateMetric d) (φ : SpaceTime d → ℝ) (c : ℝ)
    (hφ : Differentiable ℝ φ) (x : SpaceTime d) :
    C.covariantDalembertian (shift φ c) x = C.covariantDalembertian φ x := by
  have hbox := box_shift C φ c hφ x
  have hshift := box_eq_covariantDalembertian_add C (shift φ c) x
  have hφbox := box_eq_covariantDalembertian_add C φ x
  have hderiv : ∀ ρ : Fin 1 ⊕ Fin d, ∂_ ρ (shift φ c) x = ∂_ ρ φ x :=
    fun ρ => congrFun (deriv_shift ρ φ c hφ) x
  simp only [hderiv] at hshift
  linarith

/-- Covariant cubic Galileon density `c₃ (∂φ)² □φ` at a spacetime point, where `□` is the
covariant d'Alembertian of the coordinate metric. -/
noncomputable def CubicGalileon.covariantDensity (C : CubicGalileon)
    (M : CoordinateMetric d) (φ : SpaceTime d → ℝ) (x : SpaceTime d) : ℝ :=
  C.c3 * gradientSq M φ x * M.covariantDalembertian φ x

/-- The covariant cubic Galileon density is invariant under constant shifts of the scalar field. -/
lemma CubicGalileon.covariantDensity_shift (C : CubicGalileon)
    (M : CoordinateMetric d) (φ : SpaceTime d → ℝ) (c : ℝ)
    (hφ : Differentiable ℝ φ) (x : SpaceTime d) :
    C.covariantDensity M (shift φ c) x = C.covariantDensity M φ x := by
  simp [CubicGalileon.covariantDensity, gradientSq_shift M φ c hφ x,
    covariantDalembertian_shift M φ c hφ x]

end Galileon

end GeneralRelativity.Modified
