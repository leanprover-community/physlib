/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Global conformal Ward identities for scalar primaries

Scalar Ward identities imply a product rule and a selection rule for two-point functions.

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

At two distinct points, the special conformal motion along their separation can be
reproduced by a translation, a dilation and a rotation. The difference in their actions
on the fields forces the correlator to vanish for unequal scaling dimensions.

## ii. Key results

- `WardAt` collects the infinitesimal identities for scalar primary insertions.
- `WardOnSeparated.mul` adds scaling dimensions at each insertion.
- `WardOnSeparated.mul_neg` reduces opposite weights to zero.
- `WardAt.twoPoint_eq_zero_of_ne` gives the two-point selection rule at a single pair.

## iii. Table of contents

- A. Configurations and infinitesimal generators
- B. Scalar Ward identities
- C. Products of scalar correlators
- D. Two-point selection rule

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Eq. (54)](https://arxiv.org/pdf/1602.07982#page=21) and
  [Eqs. (60), (63) and Exercise 5.2](https://arxiv.org/pdf/1602.07982#page=22).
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

/-- The rotation Ward identity holds for the generator formed from any two vectors. -/
lemma WardAt.fderiv_rotation_eq_zero {Δ : Fin n → ℂ} (h : WardAt Δ G x) (u v : Fin d → ℝ) :
    fderiv ℝ G x (fun a => dotProduct u (x a) • v - dotProduct v (x a) • u) = 0 := by
  have hexpand : (fun a => dotProduct u (x a) • v - dotProduct v (x a) • u) =
      ∑ i, ∑ j, (u i * v j) • rotationVelocity i j x := by
    funext a l
    simp [rotationVelocity, Finset.sum_apply, mul_sub, mul_ite, Finset.sum_sub_distrib,
      dotProduct, Finset.sum_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have hrot (i j : Fin d) : fderiv ℝ G x (rotationVelocity i j x) = 0 := by
    by_cases hij : i = j
    · have hz : rotationVelocity i j x = 0 := by funext a l; simp [rotationVelocity, hij]
      rw [hz, map_zero]
    simpa only [action, zero_mul, add_zero] using h.rotation i j hij
  rw [hexpand]
  simp only [map_sum, map_smul, hrot, smul_zero, Finset.sum_const_zero]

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

/-!
## D. Two-point selection rule
-/

variable {δ : Fin 2 → ℂ} {F : (Fin 2 → Fin d → ℝ) → ℂ} {y : Fin 2 → Fin d → ℝ}

/-- At two insertions the special conformal motion along their separation is a sum of
a translation, a dilation and a rotation. -/
lemma specialConformalVelocity_twoPoint (y : Fin 2 → Fin d → ℝ) :
    specialConformalVelocity (y 0 - y 1) y =
      (fun _ => dotProduct (y 1) (y 1) • y 0 - dotProduct (y 0) (y 0) • y 1) +
      (dotProduct (y 0) (y 0) - dotProduct (y 1) (y 1)) • y +
      (2 : ℝ) • (fun a => dotProduct (y 0) (y a) • y 1 - dotProduct (y 1) (y a) • y 0) := by
  apply funext
  rw [Fin.forall_fin_two]
  constructor <;> funext i <;>
    simp only [specialConformalVelocity, sub_dotProduct, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, dotProduct_comm (y 1) (y 0)] <;> ring

/-- The Ward identities at a single separated pair force a scalar two-point function
to vanish when the scaling dimensions differ. -/
lemma WardAt.twoPoint_eq_zero_of_ne (h : WardAt δ F y) (hy : y 0 ≠ y 1)
    (hδ : δ 0 ≠ δ 1) : F y = 0 := by
  have ht (b : Fin d → ℝ) : fderiv ℝ F y (fun _ => b) = 0 := by
    simpa only [action, zero_mul, add_zero] using h.translation b
  have hd : fderiv ℝ F y y = -((δ 0 + δ 1) * F y) := by
    simpa only [action, map_neg, Fin.sum_univ_two, neg_mul, neg_add_eq_zero] using h.dilation
  have hs := h.specialConformal (y 0 - y 1)
  rw [action, specialConformalVelocity_twoPoint, map_add, map_add, ht, map_smul, hd,
    map_smul, h.fderiv_rotation_eq_zero, smul_zero, zero_add, add_zero, Complex.real_smul] at hs
  have hr : dotProduct (y 0 - y 1) (y 0 - y 1) ≠ 0 :=
    mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hy)
  apply mul_left_cancel₀ (sub_ne_zero.mpr hδ)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr)
  rw [mul_zero, mul_zero]
  simp only [specialConformalWeight, Fin.sum_univ_two, sub_dotProduct, dotProduct_sub,
    dotProduct_comm (y 1) (y 0), Complex.ofReal_sub] at hs ⊢
  convert hs using 1
  ring

/-- Two scalar primaries of unequal scaling dimensions have zero correlator at distinct points. -/
lemma WardOnSeparated.twoPoint_eq_zero_of_ne (h : WardOnSeparated δ F)
    (hy : Function.Injective y) (hδ : δ 0 ≠ δ 1) : F y = 0 :=
  (h y hy).twoPoint_eq_zero_of_ne (hy.ne (by decide)) hδ

end ConformalFieldTheory.ScalarWard

end
