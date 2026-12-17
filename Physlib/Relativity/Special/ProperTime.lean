/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Nikolai Kashcheev, Joseph Tooby-Smith
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import Physlib.Relativity.Causality.LightLike
public import Physlib.Relativity.Causality.TimeLike
/-!
# Proper time in Minkowski spacetime

Elapsed time recorded by a clock along its worldline.

## i. Overview

In units with `c = 1`, integrating the Minkowski length of the tangent gives elapsed clock time.
For a straight worldline, the integral depends only on the two endpoint events.

## ii. Key results

- `SpaceTime.properTime` gives the elapsed time along a worldline.
- `SpaceTime.properTime_reparametrization` preserves proper time on a C¹ worldline under a
  nondecreasing C¹ change of parameter with distinct endpoint values.
- `SpaceTime.properTimeBetween_eq_sqrt` gives the endpoint formula for a straight segment.

## iii. Table of contents

- A. Proper time along a worldline
- B. Proper time along a straight segment

## iv. References

* None.
-/

@[expose] public section

noncomputable section

namespace SpaceTime

open Real Lorentz Vector Set

/-!
## A. Proper time along a worldline
-/

/-- The proper time gained per unit of curve parameter for a timelike tangent in units
with `c = 1`. Lightlike and spacelike tangents give zero. -/
def properTimeRate {d : ℕ} (v : SpaceTime d) : ℝ :=
  √⟪v, v⟫ₘ

lemma continuous_properTimeRate {d : ℕ} : Continuous (properTimeRate (d := d)) :=
  Real.continuous_sqrt.comp (minkowskiProduct.continuous.clm_apply continuous_id)

/-- Integrate the proper-time rate on `[a, b]`. For a C¹ future-directed timelike worldline
with `a ≤ b`, this gives the elapsed time in units with `c = 1`.
Reversed bounds or a nonintegrable rate give zero. -/
def properTime {d : ℕ} (γ : ℝ → SpaceTime d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, properTimeRate (derivWithin γ (Icc a b) t)

/-- Use a supplied derivative of the worldline with respect to its parameter in the integral. -/
lemma properTime_eq_integral {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t) :
    properTime γ a b = ∫ t in a..b, properTimeRate (v t) := by
  rw [properTime]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  exact congrArg properTimeRate ((hγ t ht).derivWithin (uniqueDiffOn_Icc hab t ht))

/-- A C¹ worldline has the same proper time under a nondecreasing C¹ change of parameter with
distinct endpoint values. -/
lemma properTime_reparametrization {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d} {φ w : ℝ → ℝ}
    (hab : a < b) (hφab : φ a < φ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (w t) (Icc a b) t)
    (hw : ContinuousOn w (Icc a b)) (hw₀ : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hγ : ∀ s ∈ Icc (φ a) (φ b), HasDerivWithinAt γ (v s) (Icc (φ a) (φ b)) s)
    (hv : ContinuousOn v (Icc (φ a) (φ b))) :
    properTime (γ ∘ φ) a b = properTime γ (φ a) (φ b) := by
  have hc : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousWithinAt
  have hm : MonotoneOn φ (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
      (fun t ht => (hφ t (interior_subset ht)).mono interior_subset)
      (fun t ht => hw₀ t (interior_subset ht))
  have hmap : MapsTo φ (Icc a b) (Icc (φ a) (φ b)) := fun t ht =>
    ⟨hm ⟨le_rfl, hab.le⟩ ht ht.1, hm ht ⟨hab.le, le_rfl⟩ ht.2⟩
  rw [properTime_eq_integral hab (v := fun t => w t • v (φ t))
      (fun t ht => (hγ (φ t) (hmap ht)).scomp t (hφ t ht) hmap),
    properTime_eq_integral hφab hγ]
  calc
    _ = ∫ t in a..b, (properTimeRate ∘ v ∘ φ) t * w t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro t ht
      simp only [Function.comp_apply, properTimeRate,
        sqrt_minkowskiProduct_smul_self (hw₀ t ht), _root_.mul_comm]
    _ = _ := by
      refine intervalIntegral.integral_comp_mul_deriv'' (f := φ) (f' := w)
        (g := fun t => properTimeRate (v t)) ?_ ?_ ?_ ?_
      · simpa only [uIcc_of_le hab.le] using hc
      · intro t ht
        rw [min_eq_left hab.le, max_eq_right hab.le] at ht
        exact ((hφ t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
      · simpa only [uIcc_of_le hab.le] using hw
      · rw [uIcc_of_le hab.le]
        exact (continuous_properTimeRate.comp_continuousOn hv).mono (image_subset_iff.mpr hmap)

TODO "Prove additivity of `properTime` for piecewise C¹ worldlines."

/-!
## B. Proper time along a straight segment
-/

/-- Proper time in units with `c = 1` along the straight segment from event `p` to event `q`.
Lightlike and spacelike separations give zero. -/
def properTimeBetween {d : ℕ} (p q : SpaceTime d) : ℝ :=
  properTime (fun t => p + t • (q - p)) 0 1

/-- Along a straight segment, proper time is the Minkowski length of the displacement. -/
lemma properTimeBetween_eq_sqrt {d : ℕ} (p q : SpaceTime d) :
    properTimeBetween p q = √⟪q - p, q - p⟫ₘ := by
  have hpath (t : ℝ) :
      HasDerivWithinAt (fun x : ℝ => p + x • (q - p)) (q - p) (Icc 0 1) t := by
    simpa only [id, one_smul] using
      (((hasDerivAt_id t).smul_const (q - p)).const_add p).hasDerivWithinAt
  rw [properTimeBetween, properTime_eq_integral zero_lt_one (fun t _ => hpath t),
    intervalIntegral.integral_const]
  simp [properTimeRate]

/-- An affine parametrization of the straight segment gives the same proper time on any
nondegenerate ordered interval. -/
lemma properTime_affine {d : ℕ} {a b : ℝ} (hab : a < b) (p q : SpaceTime d) :
    properTime (fun t => p + ((t - a) / (b - a)) • (q - p)) a b = properTimeBetween p q := by
  have hder (t : ℝ) :
      HasDerivAt (fun x => (x - a) / (b - a)) (b - a)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const a).mul_const ((b - a)⁻¹)
  have hpath (t : ℝ) :
      HasDerivWithinAt (fun x => p + ((x - a) / (b - a)) • (q - p))
        ((b - a)⁻¹ • (q - p)) (Icc a b) t := by
    exact (((hder t).smul_const (q - p)).const_add p).hasDerivWithinAt
  rw [properTime_eq_integral hab (fun t _ => hpath t), intervalIntegral.integral_const,
    properTimeRate, sqrt_minkowskiProduct_smul_self (by positivity), smul_eq_mul,
    ← _root_.mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_mul,
    properTimeBetween_eq_sqrt]

lemma properTimeBetween_pos_ofTimeLike {d : ℕ} (p q : SpaceTime d)
    (h : causalCharacter (q - p) = .timeLike) : 0 < properTimeBetween p q := by
  rw [properTimeBetween_eq_sqrt]
  exact sqrt_pos_of_pos ((timeLike_iff_norm_sq_pos (q - p)).mp h)

lemma properTimeBetween_zero_ofLightLike {d : ℕ} (p q : SpaceTime d)
    (h : causalCharacter (q - p) = .lightLike) : properTimeBetween p q = 0 := by
  rw [properTimeBetween_eq_sqrt, (lightLike_iff_norm_sq_zero _).mp h, sqrt_zero]

lemma properTimeBetween_zero_ofSpaceLike {d : ℕ} (p q : SpaceTime d)
    (h : causalCharacter (q - p) = .spaceLike) : properTimeBetween p q = 0 := by
  rw [properTimeBetween_eq_sqrt]
  exact sqrt_eq_zero'.mpr (le_of_lt ((spaceLike_iff_norm_sq_neg _).mp h))

end SpaceTime

end
