/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic

/-!
# Global conformal Ward identities for scalar primaries

Scalar correlators with complex scaling dimensions in Euclidean space satisfy a product rule.

## i. Overview

A scalar correlator is a complex function of `n` labeled points in Euclidean dimension `d`.
We use Cartesian coordinates `Fin d → ℝ`, related to Physlib's `Space d` by `Space.equivPi d`.
The Euclidean inner product in these coordinates is `dotProduct`.
We impose the equations only at pairwise distinct points. Differentiability is over the reals
and is part of the Ward system because Lean assigns a default derivative at singular points.

Each generator moves all the insertion points and acts on the fields by a local rescaling.
Under multiplication the scaling dimensions add at each insertion. In particular, multiplying
by a solution of opposite dimensions removes the weight terms, even at zeros of the correlator.
This gives the infinitesimal identities for a correlator with its conformal prefactor removed.

## ii. Key results

- `WardAt` collects the infinitesimal identities for scalar primary insertions.
- `WardOnSeparated.mul` adds scaling dimensions at each insertion.
- `WardOnSeparated.mul_neg` reduces opposite weights to zero.

## iii. Table of contents

- A. Configurations and infinitesimal generators
- B. Scalar Ward identities
- C. Products of scalar correlators

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Eq. (54)](https://arxiv.org/pdf/1602.07982#page=21) and
  [Eq. (60)](https://arxiv.org/pdf/1602.07982#page=22).
  [ref: SimmonsDuffin:2016gjk]
-/

@[expose] public section

noncomputable section

namespace ConformalFieldTheory.ScalarWard

/-!
## A. Configurations and infinitesimal generators
-/

variable {n d : ℕ}

/-- Infinitesimal variation for a velocity `v` and logarithmic weight derivative `w`. -/
def action (G : (Fin n → Fin d → ℝ) → ℂ) (x v : Fin n → Fin d → ℝ) (w : ℂ) : ℂ :=
  fderiv ℝ G x v + w * G x

variable {G H : (Fin n → Fin d → ℝ) → ℂ} {x : Fin n → Fin d → ℝ}

/-- The logarithmic weights of two factors add for a common infinitesimal motion. -/
lemma action_mul (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x)
    (v : Fin n → Fin d → ℝ) (p q : ℂ) :
    action (G * H) x v (p + q) = action G x v p * H x + G x * action H x v q := by
  simp only [action, fderiv_mul hG hH, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-- Simultaneous rotation in the oriented coordinate plane spanned by axes `i` and `j`. -/
def rotationVelocity (i j : Fin d) (x : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun a l => (if l = j then x a i else 0) - (if l = i then x a j else 0)

/-- Special conformal velocity with parameter `b` at every insertion. -/
def specialConformalVelocity (b : Fin d → ℝ) (x : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun a i => 2 * dotProduct b (x a) * x a i - dotProduct (x a) (x a) * b i

/-- Local rescalings induced by a special conformal transformation on scalar primaries. -/
def specialConformalWeight (Δ : Fin n → ℂ) (b : Fin d → ℝ) (x : Fin n → Fin d → ℝ) : ℂ :=
  ∑ a, 2 * Δ a * Complex.ofReal (dotProduct b (x a))

/-!
## B. Scalar Ward identities
-/

/-- Pointwise global conformal Ward identities for scalar fields of dimensions `Δ`.
The dilation convention takes the infinitesimal velocity to be `-x`. -/
structure WardAt (Δ : Fin n → ℂ) (G : (Fin n → Fin d → ℝ) → ℂ) (x : Fin n → Fin d → ℝ) : Prop where
  /-- Joint real Fréchet differentiability at the chosen configuration. -/
  regular : DifferentiableAt ℝ G x
  /-- Simultaneous translations have zero weight. -/
  translation (b : Fin d → ℝ) : action G x (fun _ => b) 0 = 0
  /-- Scalar insertions carry no spin term under rotations. -/
  rotation (i j : Fin d) : i ≠ j → action G x (rotationVelocity i j x) 0 = 0
  /-- Uniform dilation acts with the sum of the scaling dimensions. -/
  dilation : action G x (-x) (-(∑ a, Δ a)) = 0
  /-- Special conformal transformations have a position-dependent weight. -/
  specialConformal (b : Fin d → ℝ) :
    action G x (specialConformalVelocity b x) (specialConformalWeight Δ b x) = 0

/-- The Ward identities on the open set of pairwise distinct insertions. -/
def WardOnSeparated (Δ : Fin n → ℂ) (G : (Fin n → Fin d → ℝ) → ℂ) : Prop :=
  ∀ x : Fin n → Fin d → ℝ, Function.Injective x → WardAt Δ G x

/-!
## C. Products of scalar correlators
-/

variable {Δ Γ : Fin n → ℂ}

/-- Products of scalar solutions add their scaling dimensions pointwise. -/
lemma WardAt.mul (hG : WardAt Δ G x) (hH : WardAt Γ H x) :
    WardAt (Δ + Γ) (G * H) x := by
  have aux {v : Fin n → Fin d → ℝ} {p q r : ℂ} (hg : action G x v p = 0)
      (hh : action H x v q = 0) (hr : r = p + q) : action (G * H) x v r = 0 := by
    rw [hr, action_mul hG.regular hH.regular, hg, hh, zero_mul, mul_zero, add_zero]
  refine ⟨hG.regular.mul hH.regular, fun b => ?_, fun i j hij => ?_, ?_, fun b => ?_⟩
  · exact aux (hG.translation b) (hH.translation b) (by simp)
  · exact aux (hG.rotation i j hij) (hH.rotation i j hij) (by simp)
  · exact aux hG.dilation hH.dilation (by simp [Finset.sum_add_distrib, add_comm])
  · exact aux (hG.specialConformal b) (hH.specialConformal b)
      (by simp [specialConformalWeight, mul_add, add_mul, Finset.sum_add_distrib])

/-- At distinct points, the product of two scalar Ward solutions has the sum of their
scaling dimensions at each insertion. -/
lemma WardOnSeparated.mul (hG : WardOnSeparated Δ G) (hH : WardOnSeparated Γ H) :
    WardOnSeparated (Δ + Γ) (G * H) :=
  fun x hx => (hG x hx).mul (hH x hx)

/-- The product of solutions with opposite dimensions satisfies the zero-weight Ward identities. -/
lemma WardOnSeparated.mul_neg (hG : WardOnSeparated Δ G) (hH : WardOnSeparated (-Δ) H) :
    WardOnSeparated 0 (G * H) := by
  simpa only [add_neg_cancel] using hG.mul hH

end ConformalFieldTheory.ScalarWard

end
