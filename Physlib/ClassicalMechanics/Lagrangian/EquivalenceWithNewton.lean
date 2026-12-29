/-
Copyright (c) 2026 Gustavo Claassen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author(s): Gustavo Claassen
-/
module
 
import Physlib.SpaceAndTime.Time.Derivatives
import Physlib.SpaceAndTime.Space.Module
import Physlib.Mathematics.Calculus.Gradient
import Mathlib.Analysis.InnerProductSpace.Basic
import Physlib.Meta.TODO.Basic
import Physlib.ClassicalMechanics.EulerLagrange
 
/-!
 
# The Equivalence between Newton's Second Law and the Euler-Lagrange Equation
 
## i. Introduction
 
Differently from Newton's law, the Euler-Lagrange equation
is not limited to cartesian coordinates. This is useful for
some systems where it is easier to use a more fitting coordinate
system.
 
## ii. Key results
 
- Proof that from the Euler-Lagrange equation we can get Newton's second law
  (`eulerLagrange_imp_newton`).
- Proof that from Newton's second law we can get the Euler-Lagrange equation (TODO).
 
## iii. Table of contents
 
TODO: Add table of contents
 
## iv. References
* Marion & Thornton, Classical Dynamics of Particles and Systems, section 7.6, 5th Edition
-/
 
open scoped Time
open RealInnerProductSpace
 
structure System where
  /- The mass of the system -/
  m : ℝ
  /- The mass must be positive -/
  m_pos : 0 < m
  /- Potential energy-/
  V : Space → ℝ
 
namespace EquivalenceWithNewton
 
variable (S : System)
 
/-- Defining kinetic and potential energies for any system-/
noncomputable def kineticEnergy (xₜ : Time → Space) :
Time → ℝ := fun t =>
  (1 / (2 : ℝ)) * S.m * ⟪∂ₜ xₜ t, ∂ₜ xₜ t⟫
 
/-- Defining the Lagrangian for any system and proving L = T - V -/
noncomputable def lagrangian (t : Time) (x : Space)
(v : Space)
 : ℝ :=
  1 / (2 : ℝ) * S.m * ⟪v, v⟫ - S.V x
 
lemma lagrangian_eq_kinetic_minus_potential (t : Time)
(xₜ : Time → Space) :
  lagrangian S t (xₜ t) (∂ₜ xₜ t) =
  kineticEnergy S xₜ t - S.V (xₜ t) := by
  rfl
 
/-- Defining a conservative force -/
noncomputable def force (x : Space)
(V : Space → ℝ) : Space :=
  -gradient V x
 
TODO "Have h_eq, h_sq, h1, h2 as local lemmas"
 
/-- Proving ∂L/∂x = F -/
lemma gradient_lagrangian_position_eq (t : Time)
    (x v : Space) :
    gradient (fun x => lagrangian S t x v) x = force x S.V := by
  have h_eq : (fun y : Space =>
  lagrangian S t y v)
      = fun y => 1 / (2 : ℝ) * S.m * ⟪v, v⟫ - S.V y := by
    funext y; rw[lagrangian]
  rw [h_eq, force]
  /- ∂L/∂x = F → ∂(T - V)/∂x = -∂V/∂x
  Since ∂T/∂x = 0:-/
  simp only [gradient, fderiv_const_sub, map_neg]
 
/-- Proving ∂L/∂v = p -/
lemma gradient_lagrangian_velocity_eq (t : Time)
    (x v : Space) :
    gradient (fun v => lagrangian S t x v) v = S.m • v := by
    have h_eq : (fun y : Space =>
    lagrangian S t x y) =
      fun y => 1 / (2 : ℝ) * S.m * ⟪y, y⟫ - S.V x := by
      funext y; rw[lagrangian]
    rw [h_eq]
    /- ∂(T - V)/∂v = m • v-/
    have h_sq : (fun y : Space => 1 / (2 : ℝ) * S.m * ⟪y, y⟫ - S.V x)
    = fun y => (1 / (2 : ℝ) * S.m) * ‖y‖ ^ 2 - S.V x := by
      funext y; rw [real_inner_self_eq_norm_sq]
    rw [h_sq]
    /- Just having ⟪v, v⟫ be ‖v‖ ^ 2-/
    have h1 : HasFDerivAt (fun y : Space => ‖y‖ ^ 2)
        (2 • innerSL ℝ v) v := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    have h2 := (h1.const_mul (1 / (2 : ℝ) * S.m)).sub_const (S.V x)
    rw [gradient, h2.fderiv]
    apply (InnerProductSpace.toDual ℝ _).injective
    ext w
    simp [innerSL_apply_apply]
    ring
    /- ∂(T - V)/∂v → ∂T/∂v → m • v-/
 
/-- Time derivative of a constant multiple of a differentiable curve.
`Time.deriv_smul` in Physlib is stated only for `EuclideanSpace`, so we need this
version for a general normed space (in particular for `Space 3`). -/
lemma time_deriv_const_smul {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Time → M) (k : ℝ) (hf : Differentiable ℝ f) (t : Time) :
    ∂ₜ (fun s => k • f s) t = k • ∂ₜ f t := by
  simp only [Time.deriv_eq]
  rw [fderiv_const_smul (hf t) k]
  rfl
 
/-- Using previous lemma to prove ∂ₜ(∂L/∂v) = ∂ₜ(p) = m • a along a trajectory -/
lemma deriv_gradient_lagrangian_velocity_eq
    (xₜ : Time → Space) (hx : ContDiff ℝ 2 xₜ) (t : Time) :
    ∂ₜ (fun s => gradient (lagrangian S s (xₜ s) ·) (∂ₜ xₜ s)) t
      = S.m • ∂ₜ (∂ₜ xₜ) t := by
  have h : (fun s => gradient (lagrangian S s (xₜ s) ·) (∂ₜ xₜ s))
      = fun s => S.m • ∂ₜ xₜ s := by
    funext s
    exact gradient_lagrangian_velocity_eq S s (xₜ s) (∂ₜ xₜ s)
  rw [h]
  exact time_deriv_const_smul (∂ₜ xₜ) S.m
    (Time.deriv_differentiable_of_contDiff_two xₜ hx) t
 
/-- The Euler-Lagrange operator `∂L/∂x - ∂ₜ(∂L/∂v)` of the Lagrangian `T - V`
is `F - m • a` along any `C²` trajectory. -/
lemma eulerLagrangeOp_lagrangian_eq
    (xₜ : Time → Space) (hx : ContDiff ℝ 2 xₜ) :
    ClassicalMechanics.eulerLagrangeOp (lagrangian S) xₜ
      = fun t => force (xₜ t) S.V - S.m • ∂ₜ (∂ₜ xₜ) t := by
  funext t
  rw [ClassicalMechanics.eulerLagrangeOp_eq,
    gradient_lagrangian_position_eq S t (xₜ t) (∂ₜ xₜ t),
    deriv_gradient_lagrangian_velocity_eq S xₜ hx t]
 
/-- Proving key result using previous lemmas:
if a `C²` trajectory `xₜ` satisfies the Euler-Lagrange equation
`∂L/∂x - ∂ₜ(∂L/∂v) = 0` (with `v = ∂ₜ xₜ`) at every time, then it satisfies
Newton's second law `m • ∂ₜ(∂ₜ xₜ) = F`. -/
theorem eulerLagrange_imp_newton
    (xₜ : Time → Space) (hx : ContDiff ℝ 2 xₜ)
    (hEL : ∀ t, ClassicalMechanics.eulerLagrangeOp (lagrangian S) xₜ t = 0) :
    ∀ t, S.m • ∂ₜ (∂ₜ xₜ) t = force (xₜ t) S.V := by
  intro t
  have h := hEL t
  rw [show ClassicalMechanics.eulerLagrangeOp (lagrangian S) xₜ t
      = force (xₜ t) S.V - S.m • ∂ₜ (∂ₜ xₜ) t from
    congrFun (eulerLagrangeOp_lagrangian_eq S xₜ hx) t] at h
  exact (sub_eq_zero.mp h).symm
 
TODO "Get the Euler-Lagrange equation from Newton's second law"
 
end EquivalenceWithNewton