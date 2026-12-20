/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module

public import PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.BinaryStar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-!
# Kepler's first law
Bound nonradial relative motion of a planar Newtonian binary lies on an ellipse.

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

- `Kepler.hasDerivAt_specificEnergy` gives the rate of change of the specific energy.
- `Kepler.hasDerivAt_rungeLenz` gives the rate of change of the Laplace-Runge-Lenz vector.
- `Kepler.sum_distances_eq` identifies the major axis length from the specific energy.
- `binary_first_law` places the relative displacement on a fixed ellipse.

## iii. Table of contents

- A. Kepler invariants
- B. The second focus
- C. Planar binary motion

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

/-- The Laplace-Runge-Lenz vector at displacement `x` and velocity `v`. -/
def rungeLenz (μ : ℝ) (x v : V) : V :=
  (‖v‖ ^ 2 - μ / ‖x‖) • x - ⟪x, v⟫ • v

variable {μ t : ℝ} {x v : ℝ → V}

private lemma hasDerivAt_gravityTerm (hx : HasDerivAt x (v t) t) (hne : x t ≠ 0) :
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
  convert! (hv.norm_sq.div_const 2).sub (hasDerivAt_gravityTerm (μ := μ) hx hne) using 1
  rw [real_inner_smul_right, real_inner_comm (x t)]
  ring

/-- The Laplace-Runge-Lenz vector has zero derivative under inverse-square acceleration. -/
lemma hasDerivAt_rungeLenz (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-(μ / ‖x t‖ ^ 3) • x t) t) (hne : x t ≠ 0) :
    HasDerivAt (fun s => rungeLenz μ (x s) (v s)) 0 t := by
  have hn := norm_ne_zero_iff.mpr hne
  have hc := hv.norm_sq.sub (hasDerivAt_gravityTerm (μ := μ) hx hne)
  convert! (hc.smul hx).sub ((hx.inner ℝ hv).smul hv) using 1
  simp only [Pi.sub_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (x t) (v t)]
  match_scalars <;> field_simp <;> ring

/-!
## B. The second focus
-/

variable {q w : V}

/-- The squared norm of the Runge-Lenz vector in terms of the specific energy and the
squared specific angular momentum, written as the Gram determinant of `q` and `w`. -/
lemma norm_rungeLenz_sq (μ : ℝ) (q w : V) (hne : q ≠ 0) :
    ‖rungeLenz μ q w‖ ^ 2 = μ ^ 2 +
      2 * specificEnergy μ q w * (‖q‖ ^ 2 * ‖w‖ ^ 2 - ⟪q, w⟫ ^ 2) := by
  have hn := norm_ne_zero_iff.mpr hne
  rw [← real_inner_self_eq_norm_sq]
  simp only [rungeLenz, specificEnergy, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq q, real_inner_self_eq_norm_sq w,
    real_inner_comm q w]
  field_simp
  ring

/-- For negative specific energy and nonzero angular momentum the eccentricity is below one,
expressed without division by the gravitational parameter. -/
lemma norm_rungeLenz_lt (hμ : 0 < μ) (hne : q ≠ 0) (hE : specificEnergy μ q w < 0)
    (hL : 0 < ‖q‖ ^ 2 * ‖w‖ ^ 2 - ⟪q, w⟫ ^ 2) : ‖rungeLenz μ q w‖ < μ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) hμ.le, norm_rungeLenz_sq μ q w hne]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hE) hL)

/-- The distance to the second focus, scaled by the magnitude of the specific energy.
The vector inside the norm is a scaled reflection of the displacement. -/
lemma norm_energy_smul_sub_rungeLenz (μ : ℝ) (q w : V) :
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
    rw [← norm_energy_smul_sub_rungeLenz μ q w, he, hA,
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
    (hL : 0 < ‖x a‖ ^ 2 * ‖v a‖ ^ 2 - ⟪x a, v a⟫ ^ 2) :
    ∃ F : V, ‖F‖ < μ / (-specificEnergy μ (x a) (v a)) ∧
      ∀ t ∈ Icc a b, ‖x t‖ + ‖x t - F‖ = μ / (-specificEnergy μ (x a) (v a)) := by
  have he (s : ℝ) (hs : s ∈ Icc a b) :=
    hasDerivAt_specificEnergy (hx s hs) (hv s hs) (hne s hs)
  have hA (s : ℝ) (hs : s ∈ Icc a b) :=
    hasDerivAt_rungeLenz (hx s hs) (hv s hs) (hne s hs)
  refine ⟨(specificEnergy μ (x a) (v a))⁻¹ • rungeLenz μ (x a) (v a), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_neg hE, inv_mul_eq_div]
    exact div_lt_div_of_pos_right (norm_rungeLenz_lt hμ (hne a (left_mem_Icc.mpr hab)) hE hL)
      (neg_pos.mpr hE)
  intro s hs
  apply sum_distances_eq (w := v s) (hne s hs) hE
  · exact constant_of_has_deriv_right_zero
      (fun t ht => (he t ht).continuousAt.continuousWithinAt)
      (fun t ht => (he t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) s hs
  · exact constant_of_has_deriv_right_zero
      (fun t ht => (hA t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hA t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) s hs

end ClassicalMechanics.Kepler

/-!
## C. Planar binary motion
-/

namespace ClassicalMechanics.PointParticle.NewtonianSystem

open ReferenceFrame

variable (system : NewtonianSystem 2) (e : Fin 2 ≃ system.Particle)

/-- Specific energy of the relative displacement in the gravitational field of the total mass. -/
def binarySpecificEnergy (G t : ℝ) : ℝ :=
  let r := fun s => (e 1).pos s - (e 0).pos s
  Kepler.specificEnergy (G * ((e 0).mass.val + (e 1).mass.val)) (r t) (deriv r t)

/-- The square of the signed specific angular momentum is the Gram determinant of the
relative position and velocity. -/
lemma binarySpecificAngularMomentum_sq (t : ℝ) :
    let r := fun s => (e 1).pos s - (e 0).pos s
    system.binarySpecificAngularMomentum e t ^ 2 =
      ‖r t‖ ^ 2 * ‖deriv r t‖ ^ 2 - ⟪r t, deriv r t⟫ ^ 2 := by
  let r := fun s => (e 1).pos s - (e 0).pos s
  let T := Vector.dispIsometry (frame := system.frame) 0
  change (T (r t) 0 * T (deriv r t) 1 - T (r t) 1 * T (deriv r t) 0) ^ 2 =
    ‖r t‖ ^ 2 * ‖deriv r t‖ ^ 2 - ⟪r t, deriv r t⟫ ^ 2
  rw [← T.norm_map (r t), ← T.norm_map (deriv r t), ← T.inner_map_map (r t) (deriv r t)]
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring

/-- Kepler's first law for a planar Newtonian binary. On a collision-free interval,
negative initial specific energy and nonzero initial angular momentum place the relative
displacement on a fixed ellipse with one focus at zero. The distance between the foci is
strictly less than the major axis length, excluding a degenerate line segment. -/
theorem binary_first_law (G : ℝ) (hG : 0 < G)
    (hi : system.internalForces = gravityForces G system.particles)
    (he : system.externalForces = 0) {a b : ℝ} (hab : a ≤ b)
    (hsep : ∀ t ∈ Icc a b, (e 1).pos t ≠ (e 0).pos t)
    (hbound : system.binarySpecificEnergy e G a < 0)
    (hnr : system.binarySpecificAngularMomentum e a ≠ 0) :
    let r := fun s => (e 1).pos s - (e 0).pos s
    let μ := G * ((e 0).mass.val + (e 1).mass.val)
    let D := μ / (-system.binarySpecificEnergy e G a)
    ∃ F : system.Vector, ‖F‖ < D ∧ ∀ t ∈ Icc a b, ‖r t‖ + ‖r t - F‖ = D := by
  let r := fun s => (e 1).pos s - (e 0).pos s
  have hr (t : ℝ) : DifferentiableAt ℝ r t :=
    ((e 1).1.pos_twice_differentiable.1 t).sub ((e 0).1.pos_twice_differentiable.1 t)
  have hμ := mul_pos hG (add_pos (e 0).mass.property (e 1).mass.property)
  refine Kepler.exists_second_focus (x := r) (v := deriv r) hab hμ
    (fun t _ => (hr t).hasDerivAt)
    (fun t ht => system.hasDerivAt_deriv_relativePosition_of_gravity e G hi he (hsep t ht))
    (fun t ht => sub_ne_zero.mpr (hsep t ht)) hbound ?_
  exact (system.binarySpecificAngularMomentum_sq e a) ▸ sq_pos_of_ne_zero hnr

end ClassicalMechanics.PointParticle.NewtonianSystem
