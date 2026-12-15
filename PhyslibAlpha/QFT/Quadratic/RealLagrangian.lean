/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Physlib.ClassicalMechanics.EulerLagrange
public import PhyslibAlpha.QFT.Quadratic.OneMode

/-!
# Real mechanics of a complex Fourier mode

Identify the complex mode equation with two real Euler–Lagrange equations.

## i. Overview

Each real component has a Lagrangian with kinetic weight K and squared frequency F.
The velocity must be the derivative of the trajectory near the evaluation time.
The weighted velocity need only be differentiable at that time. This allows
coefficients singular at the endpoint of an open time interval.

## ii. Key results

- `realLagrangian` restricts the single-mode density to real positions and velocities.
- `eulerLagrangeOp_component` evaluates the operator on a real linear projection.
- `solves_iff_eulerLagrangeOp` recovers the mode equation from both components.

## iii. Table of contents

- A. Real Lagrangian and gradients
- B. Equations for the components

## iv. References

- Baumann, [TASI Lectures on Inflation](https://arxiv.org/pdf/0907.5424#page=57),
  Sec. 12.2. [ref: baumann2009]
-/

open ClassicalMechanics Complex Filter
open scoped Time Topology
@[expose] public noncomputable section
namespace QFT.Quadratic.OneMode

/-!
## A. Real Lagrangian and gradients
-/

/-- Lagrangian for one real component in the time coordinate of the Fourier action. -/
def realLagrangian (K F : ℝ → ℝ) (t : Time) (x v : ℝ) : ℝ :=
  K t.val / 2 * (v ^ 2 - F t.val * x ^ 2)

lemma density_ofReal (K F : ℝ → ℝ) (t : Time) (x v : ℝ) :
    density (action K F) t.val (fun _ => x) (fun _ => v) = realLagrangian K F t x v := by
  rw [lagrangian, realLagrangian]
  push_cast
  rfl

lemma realLagrangian_gradients (K F : ℝ → ℝ) (t : Time) (x v : ℝ) :
    gradient (fun y => realLagrangian K F t y v) x = -K t.val * F t.val * x ∧
    gradient (realLagrangian K F t x) v = K t.val * v := by
  simp only [gradient_eq_deriv', realLagrangian]
  constructor
  · refine ((((hasDerivAt_id' x).pow 2).const_mul (F t.val) |>.const_sub (v ^ 2)
      |>.const_mul (K t.val / 2)).deriv.trans ?_)
    ring
  · refine ((((hasDerivAt_id' v).pow 2).sub_const (F t.val * x ^ 2)
      |>.const_mul (K t.val / 2)).deriv.trans ?_)
    ring

/-!
## B. Equations for the components
-/

variable {K F : ℝ → ℝ} {q v : ℝ → ℂ} {τ : ℝ}

/-- The operator on a real component is the projected force minus the rate of momentum. -/
lemma eulerLagrangeOp_component (F : ℝ → ℝ) (p : ℂ →L[ℝ] ℝ)
    (hq : ∀ᶠ s in 𝓝 τ, HasDerivAt q (v s) s)
    (hp : DifferentiableAt ℝ (fun s => (K s : ℂ) * v s) τ) :
    eulerLagrangeOp (realLagrangian K F) (fun t => p (q t.val)) ⟨τ⟩ =
      p (-(K τ : ℂ) * F τ * q τ - deriv (fun s => (K s : ℂ) * v s) τ) := by
  simp only [eulerLagrangeOp_eq, (realLagrangian_gradients _ _ _ _ _).1,
    (realLagrangian_gradients _ _ _ _ _).2]
  rw [map_sub, ← ofReal_neg, ← ofReal_mul, ← real_smul, map_smul, smul_eq_mul]
  congr 1
  apply Time.deriv_eq_of_hasDerivAt
  apply (p.hasFDerivAt.comp_hasDerivAt τ hp.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [hq] with s hs
  rw [Function.comp_apply, ← real_smul, map_smul, smul_eq_mul]
  exact congrArg (K s * ·) (Time.deriv_eq_of_hasDerivAt
    (p.hasFDerivAt.comp_hasDerivAt s hs))

/-- A complex solution supplies a real mechanical trajectory for every phase choice. -/
lemma eulerLagrangeOp_eq_zero (p : ℂ →L[ℝ] ℝ)
    (h : ∀ᶠ s in 𝓝 τ, Solves K F q v s) :
    eulerLagrangeOp (realLagrangian K F) (fun t => p (q t.val)) ⟨τ⟩ = 0 := by
  simp only [equation_iff] at h
  have hp := h.self_of_nhds.2
  rw [eulerLagrangeOp_component F p (h.mono fun _ hs => hs.1) hp.differentiableAt,
    hp.deriv, sub_self, map_zero]

/-- The real and imaginary parts together detect the full complex Euler equation. -/
lemma solves_iff_eulerLagrangeOp (F : ℝ → ℝ)
    (hq : ∀ᶠ s in 𝓝 τ, HasDerivAt q (v s) s)
    (hp : DifferentiableAt ℝ (fun s => (K s : ℂ) * v s) τ) :
    Solves K F q v τ ↔
      eulerLagrangeOp (realLagrangian K F) (fun t => (q t.val).re) ⟨τ⟩ = 0 ∧
      eulerLagrangeOp (realLagrangian K F) (fun t => (q t.val).im) ⟨τ⟩ = 0 := by
  rw [equation_iff, and_iff_right hq.self_of_nhds]
  have hr := eulerLagrangeOp_component F reCLM hq hp
  have hi := eulerLagrangeOp_component F imCLM hq hp
  simp only [reCLM_apply, imCLM_apply] at hr hi
  rw [hr, hi]
  constructor
  · intro h
    simp [h.deriv]
  · rintro ⟨hr', hi'⟩
    exact hp.hasDerivAt.congr_deriv (sub_eq_zero.mp (Complex.ext hr' hi')).symm

end QFT.Quadratic.OneMode
