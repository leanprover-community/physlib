/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Quadratic.ModeMatrix

/-!
# A single bosonic degree of freedom

Specialize the quadratic action to one coordinate with a time-dependent weight.

## i. Overview

The weight is the square of the pump field for a curvature perturbation.
The frequency can depend on time. Conformal time need only range over a
regular interval.

## ii. Key results

- `action` gives the single-field density, and `Solves` specifies its equation of motion.
- `flux` is the weighted Wronskian with the second solution conjugated.
- `equation_iff` gives the divergence form of the mode equation.
- `conserved` gives the sesquilinear pairing between two complex solutions.

## iii. Table of contents

- A. One coordinate
- B. Conserved product

## iv. References

- Baumann, [TASI Lectures on Inflation](https://arxiv.org/pdf/0907.5424#page=57),
  Sec. 12.2. [ref: baumann2009]
-/

open Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.Quadratic.OneMode

/-!
## A. One coordinate
-/

/-- Fourier action with kinetic weight K and squared frequency F. -/
def action (K F : ℝ → ℝ) : Action Unit where
  K := fun t _ _ => K t
  B := fun _ _ _ => 0
  Ω := fun t _ _ => (K t : ℂ) * F t
  kin := by intros; rfl
  pot := by intros; rfl

/-- Represent the Fourier amplitude q as the sole field in a quadratic trajectory. -/
def lift (q : ℝ → ℂ) : Path Unit := fun t _ => q t

/-- Euler equation for a mode and its velocity. -/
def Solves (K F : ℝ → ℝ) (q v : ℝ → ℂ) (t : ℝ) :=
  Euler (action K F) (lift q) (lift v) t

lemma lagrangian (K F : ℝ → ℝ) (t : ℝ) (x y : ℂ) :
    density (action K F) t (fun _ => x) (fun _ => y) =
      K t / (2:ℂ) * (y^2 - F t * x^2) := by
  simp [density, form, action]
  ring

lemma equation_iff (K F : ℝ → ℝ) (q v : ℝ → ℂ) (t : ℝ) :
    Solves K F q v t ↔ HasDerivAt q (v t) t ∧
    HasDerivAt (fun x => (K x : ℂ) * v x) (-(K t : ℂ) * F t * q t) t := by
  simp [Solves, euler_iff, momentum, force, action, lift, neg_mul]

/-!
## B. Conserved product
-/

/-- Sesquilinear flux, with the position of the first solution on the left. -/
def flux (K : ℝ → ℝ) (q v r w : ℝ → ℂ) (t : ℝ) :=
  (K t : ℂ) * (q t * conj (w t) - v t * conj (r t))

lemma flux_eq_wronskian (K F : ℝ → ℝ) (q v r w : ℝ → ℂ) (t : ℝ) :
    flux K q v r w t =
      wronskian (action K F) (lift q) (lift v) (bar (lift r)) (bar (lift w)) t := by
  simp [flux, wronskian, momentum, action, lift, bar]
  ring

lemma conserved {K F : ℝ → ℝ} {q v r w : ℝ → ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (h : ∀ t ∈ s, Solves K F q v t) (g : ∀ t ∈ s, Solves K F r w t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    flux K q v r w a = flux K q v r w b := by
  have hr (x : ℝ) : RealAt (action K F) x := by simp [RealAt, action]
  rw [flux_eq_wronskian K F, flux_eq_wronskian K F]
  exact wronskian_eq hs h
    (fun t ht => euler_bar (Filter.Eventually.of_forall hr) (g t ht)) ha hb

lemma canonical_iff (K F : ℝ → ℝ) (q v : ℝ → ℂ) (t : ℝ) :
    Canonical (action K F) (fun _ => lift q) (fun _ => lift v) t ↔ flux K q v q v t = I := by
  simp [Canonical, amplitudes, Wightman.modeSum, LinearHamiltonianSystem.J, lift, momentum,
    action, flux, Sum.forall]
  constructor <;> intro h
  · linear_combination h.1
  · exact ⟨by linear_combination h, by linear_combination -h⟩

end QFT.Quadratic.OneMode
