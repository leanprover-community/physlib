/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Kepler invariants and the second focus
A fixed sum of focal distances for negative-energy motion in an inverse-square field.

## i. Overview

The gravitational parameter `μ` for the relative motion of a binary is the product of
the gravitational constant and the sum of the masses. All energies and angular momenta
below are per unit reduced mass. The Laplace-Runge-Lenz vector is scaled so that its
norm is `μ` times the eccentricity. Its expression uses inner products instead of a
three-dimensional cross product.

On a collision-free interval both invariants are constant. For negative energy the second
focus is the Runge-Lenz vector divided by the specific energy. Nonzero angular momentum
makes the focal separation strictly smaller than the sum of distances. A circular orbit
has coincident foci. No assumption about the shape of the orbit is needed.

## ii. Key results

- `Kepler.specificEnergy_eq` gives conservation of the specific energy.
- `Kepler.rungeLenz_eq` gives conservation of the Laplace-Runge-Lenz vector.
- `Kepler.sum_distances_eq` identifies the major axis length from the specific energy.
- `Kepler.exists_second_focus` constructs a fixed focus for a nonradial bound trajectory.

## iii. Table of contents

- A. Kepler invariants
- B. The second focus

## iv. References

* Goldstein, Poole and Safko, Classical Mechanics, 3rd ed., Chapter 3.
  [ref: goldstein_classicalmechanics]
-/

@[expose] public noncomputable section

open scoped RealInnerProductSpace
open Set

namespace ClassicalMechanics.Kepler

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-!
## A. Kepler invariants
-/

/-- Specific mechanical energy at displacement `x` and velocity `v`. -/
def specificEnergy (μ : ℝ) (x v : V) : ℝ := ‖v‖ ^ 2 / 2 - μ / ‖x‖

/-- Squared specific angular momentum, given by the Gram determinant of position and velocity. -/
def specificAngularMomentumSq (q w : V) : ℝ := ‖q‖ ^ 2 * ‖w‖ ^ 2 - ⟪q, w⟫ ^ 2

/-- The Laplace-Runge-Lenz vector at displacement `x` and velocity `v`. -/
def rungeLenz (μ : ℝ) (x v : V) : V :=
  (‖v‖ ^ 2 - μ / ‖x‖) • x - ⟪x, v⟫ • v

variable {μ t : ℝ} {x v : ℝ → V}

private lemma hasDerivAt_const_div_norm (hx : HasDerivAt x (v t) t) (hne : x t ≠ 0) :
    HasDerivAt (fun s => μ / ‖x s‖) (-(μ / ‖x t‖ ^ 3) * ⟪x t, v t⟫) t := by
  have hn := norm_ne_zero_iff.mpr hne
  have hr := hx.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  convert (hasDerivAt_const t μ).div hr hn using 1
  field_simp
  ring

/-- Specific energy has zero derivative under inverse-square acceleration. -/
lemma hasDerivAt_specificEnergy (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-(μ / ‖x t‖ ^ 3) • x t) t) (hne : x t ≠ 0) :
    HasDerivAt (fun s => specificEnergy μ (x s) (v s)) 0 t := by
  convert! (hv.norm_sq.div_const 2).sub (hasDerivAt_const_div_norm (μ := μ) hx hne) using 1
  rw [real_inner_smul_right, real_inner_comm (x t)]
  ring

/-- The Laplace-Runge-Lenz vector has zero derivative under inverse-square acceleration. -/
lemma hasDerivAt_rungeLenz (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-(μ / ‖x t‖ ^ 3) • x t) t) (hne : x t ≠ 0) :
    HasDerivAt (fun s => rungeLenz μ (x s) (v s)) 0 t := by
  have hn := norm_ne_zero_iff.mpr hne
  have hc := hv.norm_sq.sub (hasDerivAt_const_div_norm (μ := μ) hx hne)
  convert! (hc.smul hx).sub ((hx.inner ℝ hv).smul hv) using 1
  simp only [Pi.sub_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (x t) (v t)]
  match_scalars <;> field_simp <;> ring

section Conservation

variable {a b : ℝ}
  (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t)
  (hv : ∀ t ∈ Icc a b, HasDerivAt v (-(μ / ‖x t‖ ^ 3) • x t) t)
  (hne : ∀ t ∈ Icc a b, x t ≠ 0)

include hx hv hne

/-- Specific energy is conserved along a collision-free Kepler trajectory. -/
lemma specificEnergy_eq {s : ℝ} (hs : s ∈ Icc a b) :
    specificEnergy μ (x s) (v s) = specificEnergy μ (x a) (v a) := by
  have hd (u : ℝ) (hu : u ∈ Icc a b) :=
    hasDerivAt_specificEnergy (hx u hu) (hv u hu) (hne u hu)
  exact constant_of_has_deriv_right_zero
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) s hs

/-- The Runge-Lenz vector is conserved along a collision-free Kepler trajectory. -/
lemma rungeLenz_eq {s : ℝ} (hs : s ∈ Icc a b) :
    rungeLenz μ (x s) (v s) = rungeLenz μ (x a) (v a) := by
  have hd (u : ℝ) (hu : u ∈ Icc a b) :=
    hasDerivAt_rungeLenz (hx u hu) (hv u hu) (hne u hu)
  exact constant_of_has_deriv_right_zero
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) s hs

end Conservation

/-!
## B. The second focus
-/

variable {q w : V}

/-- The squared norm of the Runge-Lenz vector in terms of the specific energy and the
squared specific angular momentum, written as the Gram determinant of `q` and `w`. -/
lemma norm_rungeLenz_sq (μ : ℝ) (q w : V) (hne : q ≠ 0) :
    ‖rungeLenz μ q w‖ ^ 2 = μ ^ 2 +
      2 * specificEnergy μ q w * specificAngularMomentumSq q w := by
  have hn := norm_ne_zero_iff.mpr hne
  rw [← real_inner_self_eq_norm_sq]
  simp only [rungeLenz, specificEnergy, specificAngularMomentumSq, inner_sub_left,
    inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq w,
    real_inner_comm q w]
  field_simp
  ring

/-- For negative specific energy and nonzero angular momentum the eccentricity is below one,
expressed without division by the gravitational parameter. -/
lemma norm_rungeLenz_lt (hμ : 0 < μ) (hne : q ≠ 0) (hE : specificEnergy μ q w < 0)
    (hL : 0 < specificAngularMomentumSq q w) : ‖rungeLenz μ q w‖ < μ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) hμ.le, norm_rungeLenz_sq μ q w hne]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hE) hL)

/-- For negative specific energy this is the scaled distance to the second focus.
The vector inside the norm is a scaled reflection of the displacement. -/
lemma norm_specificEnergy_smul_sub_rungeLenz (μ : ℝ) (q w : V) :
    ‖specificEnergy μ q w • q - rungeLenz μ q w‖ = ‖w‖ ^ 2 / 2 * ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq]
  simp only [rungeLenz, specificEnergy, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq w,
    real_inner_comm q w]
  ring

/-- With the force center at zero and negative specific energy `E`, the two distances
to zero and to the second focus `E⁻¹ • A` sum to the major axis length `μ / (-E)`. -/
lemma sum_distances_eq {E : ℝ} {A : V} (hne : q ≠ 0) (hE : E < 0)
    (he : specificEnergy μ q w = E) (hA : rungeLenz μ q w = A) :
    ‖q‖ + ‖q - E⁻¹ • A‖ = μ / (-E) := by
  have hn := norm_ne_zero_iff.mpr hne
  have hd : -E * ‖q - E⁻¹ • A‖ = ‖w‖ ^ 2 / 2 * ‖q‖ := by
    rw [← norm_specificEnergy_smul_sub_rungeLenz μ q w, he, hA,
      ← abs_of_neg hE, ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_inv_smul₀ hE.ne]
  apply mul_left_cancel₀ (neg_ne_zero.mpr hE.ne)
  rw [mul_add, hd, mul_div_cancel₀ _ (neg_ne_zero.mpr hE.ne), ← he, specificEnergy]
  field_simp
  ring

/-- Along an inverse-square trajectory of negative initial energy and positive squared
angular momentum, one fixed second focus gives a constant sum of distances. -/
lemma exists_second_focus {a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (-(μ / ‖x t‖ ^ 3) • x t) t)
    (hne : ∀ t ∈ Icc a b, x t ≠ 0) (hE : specificEnergy μ (x a) (v a) < 0)
    (hL : 0 < specificAngularMomentumSq (x a) (v a)) :
    ∃ F : V, ‖F‖ < μ / (-specificEnergy μ (x a) (v a)) ∧
      ∀ t ∈ Icc a b, ‖x t‖ + ‖x t - F‖ = μ / (-specificEnergy μ (x a) (v a)) := by
  refine ⟨(specificEnergy μ (x a) (v a))⁻¹ • rungeLenz μ (x a) (v a), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_neg hE, inv_mul_eq_div]
    exact div_lt_div_of_pos_right (norm_rungeLenz_lt hμ (hne a (left_mem_Icc.mpr hab)) hE hL)
      (neg_pos.mpr hE)
  intro s hs
  exact sum_distances_eq (hne s hs) hE (specificEnergy_eq hx hv hne hs)
    (rungeLenz_eq hx hv hne hs)

end ClassicalMechanics.Kepler
