/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Nikolai Kashcheev, Joseph Tooby-Smith
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import Physlib.Relativity.Causality.CausallyFollows
/-!
# Proper time in Minkowski spacetime

Elapsed time recorded by a clock along its worldline.

## i. Overview

With time coordinate `ct`, the Minkowski length of a timelike tangent divided by `c`
gives the clock rate. Integrating the rate gives elapsed proper time.
Between timelike-separated events, the inertial worldline maximizes this time among
future-directed causal C¹ worldlines.

## ii. Key results

- `SpaceTime.properTime` gives the elapsed time along a worldline.
- `SpaceTime.properTime_reparametrization` preserves proper time on a C¹ worldline under a
  nondecreasing C¹ change of parameter with distinct endpoint values.
- `SpaceTime.properTimeBetween_eq_sqrt` gives the endpoint formula for a straight segment.
- `SpaceTime.properTime_le_properTimeBetween` gives the maximum for future-directed causal C¹
  worldlines with timelike-separated endpoints. Equality holds exactly when the worldline
  traverses the straight segment in order (`SpaceTime.properTime_eq_properTimeBetween_iff`).

## iii. Table of contents

- A. Proper time along a worldline
- B. Proper time along a straight segment
- C. Proper time maximization

## iv. References

* None.
-/

@[expose] public section

noncomputable section

namespace SpaceTime

open Real Lorentz Vector Set MeasureTheory

/-!
## A. Proper time along a worldline
-/

/-- The proper time gained per unit of curve parameter for a timelike tangent.
It vanishes on lightlike tangents and is extended by zero to spacelike tangents. -/
def properTimeRate {d : ℕ} (c : SpeedOfLight) (v : SpaceTime d) : ℝ :=
  √⟪v, v⟫ₘ / (c : ℝ)

/-- The proper-time rate is strictly positive for a timelike tangent. -/
lemma properTimeRate_pos_ofTimeLike {d : ℕ} (c : SpeedOfLight) (v : SpaceTime d)
    (h : causalCharacter v = .timeLike) : 0 < properTimeRate c v :=
  div_pos (sqrt_pos_of_pos ((timeLike_iff_norm_sq_pos v).mp h)) c.val_pos

lemma continuous_properTimeRate {d : ℕ} (c : SpeedOfLight) :
    Continuous (properTimeRate (d := d) c) :=
  (Real.continuous_sqrt.comp (minkowskiProduct.continuous.clm_apply continuous_id)).div_const c

/-- Integrate the proper-time rate on `[a, b]`. For a C¹ future-directed timelike worldline
with `a ≤ b`, this gives the elapsed clock time.
Reversed bounds or a nonintegrable rate give zero. -/
def properTime {d : ℕ} (c : SpeedOfLight) (γ : ℝ → SpaceTime d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, properTimeRate c (derivWithin γ (Icc a b) t)

/-- For fixed spacetime coordinates, divide the Minkowski length of the worldline by `c` to
obtain its proper time. -/
lemma properTime_eq_properTime_one_div {d : ℕ} (c : SpeedOfLight)
    (γ : ℝ → SpaceTime d) (a b : ℝ) :
    properTime c γ a b = properTime 1 γ a b / (c : ℝ) := by
  simp only [properTime, properTimeRate, SpeedOfLight.val_one, div_one,
    intervalIntegral.integral_div]

/-- Use a supplied derivative of the worldline with respect to its parameter in the integral. -/
lemma properTime_eq_integral {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (c : SpeedOfLight) (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t) :
    properTime c γ a b = ∫ t in a..b, properTimeRate c (v t) := by
  rw [properTime]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  exact congrArg (properTimeRate c) ((hγ t ht).derivWithin (uniqueDiffOn_Icc hab t ht))

/-- A C¹ worldline has the same proper time under a nondecreasing C¹ change of parameter with
distinct endpoint values. -/
lemma properTime_reparametrization {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d} {φ w : ℝ → ℝ}
    (c : SpeedOfLight) (hab : a < b) (hφab : φ a < φ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (w t) (Icc a b) t)
    (hw : ContinuousOn w (Icc a b)) (hw₀ : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hγ : ∀ s ∈ Icc (φ a) (φ b), HasDerivWithinAt γ (v s) (Icc (φ a) (φ b)) s)
    (hv : ContinuousOn v (Icc (φ a) (φ b))) :
    properTime c (γ ∘ φ) a b = properTime c γ (φ a) (φ b) := by
  have hc : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousWithinAt
  have hm : MonotoneOn φ (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
      (fun t ht => (hφ t (interior_subset ht)).mono interior_subset)
      (fun t ht => hw₀ t (interior_subset ht))
  have hmap : MapsTo φ (Icc a b) (Icc (φ a) (φ b)) := fun t ht =>
    ⟨hm ⟨le_rfl, hab.le⟩ ht ht.1, hm ht ⟨hab.le, le_rfl⟩ ht.2⟩
  rw [properTime_eq_integral c hab (v := fun t => w t • v (φ t))
      (fun t ht => (hγ (φ t) (hmap ht)).scomp t (hφ t ht) hmap),
    properTime_eq_integral c hφab hγ]
  calc
    _ = ∫ t in a..b, (properTimeRate c ∘ v ∘ φ) t * w t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro t ht
      simp only [Function.comp_apply, properTimeRate,
        sqrt_minkowskiProduct_smul_self (hw₀ t ht)]
      ring
    _ = _ := by
      refine intervalIntegral.integral_comp_mul_deriv'' (f := φ) (f' := w)
        (g := fun t => properTimeRate c (v t)) ?_ ?_ ?_ ?_
      · simpa only [uIcc_of_le hab.le] using hc
      · intro t ht
        rw [min_eq_left hab.le, max_eq_right hab.le] at ht
        exact ((hφ t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
      · simpa only [uIcc_of_le hab.le] using hw
      · rw [uIcc_of_le hab.le]
        exact ((continuous_properTimeRate c).comp_continuousOn hv).mono (image_subset_iff.mpr hmap)

TODO "Prove additivity of `properTime` for piecewise C¹ worldlines."

/-!
## B. Proper time along a straight segment
-/

/-- Proper time along the straight segment from event `p` to event `q`.
It vanishes for lightlike separation and is defined as zero for spacelike separation. -/
def properTimeBetween {d : ℕ} (c : SpeedOfLight) (p q : SpaceTime d) : ℝ :=
  properTime c (fun t => p + t • (q - p)) 0 1

/-- Along a straight segment, proper time is the Minkowski length of the displacement
divided by `c`. -/
lemma properTimeBetween_eq_sqrt {d : ℕ} (c : SpeedOfLight) (p q : SpaceTime d) :
    properTimeBetween c p q = √⟪q - p, q - p⟫ₘ / (c : ℝ) := by
  have hpath (t : ℝ) :
      HasDerivWithinAt (fun x : ℝ => p + x • (q - p)) (q - p) (Icc 0 1) t := by
    simpa only [id, one_smul] using
      (((hasDerivAt_id t).smul_const (q - p)).const_add p).hasDerivWithinAt
  rw [properTimeBetween, properTime_eq_integral c zero_lt_one (fun t _ => hpath t),
    intervalIntegral.integral_const]
  simp [properTimeRate]

/-- An affine parametrization of the straight segment gives the same proper time on any
nondegenerate ordered interval. -/
lemma properTime_affine {d : ℕ} {a b : ℝ} (c : SpeedOfLight) (hab : a < b) (p q : SpaceTime d) :
    properTime c (fun t => p + ((t - a) / (b - a)) • (q - p)) a b = properTimeBetween c p q := by
  have hder (t : ℝ) :
      HasDerivAt (fun x => (x - a) / (b - a)) (b - a)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const a).mul_const ((b - a)⁻¹)
  have hpath (t : ℝ) :
      HasDerivWithinAt (fun x => p + ((x - a) / (b - a)) • (q - p))
        ((b - a)⁻¹ • (q - p)) (Icc a b) t := by
    exact (((hder t).smul_const (q - p)).const_add p).hasDerivWithinAt
  rw [properTime_eq_integral c hab (fun t _ => hpath t), intervalIntegral.integral_const,
    properTimeRate, sqrt_minkowskiProduct_smul_self (by positivity), smul_eq_mul,
    properTimeBetween_eq_sqrt]
  field_simp [sub_ne_zero.mpr hab.ne', c.val_ne_zero]

lemma properTimeBetween_pos_ofTimeLike {d : ℕ} (c : SpeedOfLight) (p q : SpaceTime d)
    (h : causalCharacter (q - p) = .timeLike) : 0 < properTimeBetween c p q := by
  simpa only [properTimeBetween_eq_sqrt, properTimeRate] using
    properTimeRate_pos_ofTimeLike c (q - p) h

lemma properTimeBetween_zero_ofLightLike {d : ℕ} (c : SpeedOfLight) (p q : SpaceTime d)
    (h : causalCharacter (q - p) = .lightLike) : properTimeBetween c p q = 0 := by
  rw [properTimeBetween_eq_sqrt, (lightLike_iff_norm_sq_zero _).mp h, sqrt_zero, zero_div]

lemma properTimeBetween_zero_ofSpaceLike {d : ℕ} (c : SpeedOfLight) (p q : SpaceTime d)
    (h : causalCharacter (q - p) = .spaceLike) : properTimeBetween c p q = 0 := by
  rw [properTimeBetween_eq_sqrt]
  rw [sqrt_eq_zero'.mpr (le_of_lt ((spaceLike_iff_norm_sq_neg _).mp h)), zero_div]

/-!
## C. Proper time maximization

The timelike endpoint displacement sets the time axis of the inertial rest frame.
Minkowski projection onto this axis, normalized by the total separation, gives the elapsed
rest-frame time as a fraction of the inertial trip.
-/

/-- The inertial worldline maximizes proper time among continuously differentiable
future-directed causal curves with the same timelike-separated endpoints. -/
lemma properTime_le_properTimeBetween {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (c : SpeedOfLight) (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hfuture : ∀ t ∈ Icc a b, causallyFollows 0 (v t))
    (hend : γ b ∈ interiorFutureLightCone (γ a)) :
    properTime c γ a b ≤ properTimeBetween c (γ a) (γ b) :=
  (comparison c hab hγ hv hfuture hend).1
where
  minkowskiProduct_eq_iff_nonneg_smul {d : ℕ} {u v : SpaceTime d}
      (hu : causallyFollows 0 u) (hune : u ≠ 0) (hv : causallyFollows 0 v) :
      minkowskiProduct u v = properTimeRate 1 u * properTimeRate 1 v ↔
        ∃ r : ℝ, 0 ≤ r ∧ v = r • u := by
    simp only [properTimeRate, SpeedOfLight.val_one, div_one,
      minkowskiProduct_eq_iff_of_causallyFollows hu hv]
    constructor
    · rintro ⟨r, hr, h | h⟩
      · exact ⟨r, hr, h⟩
      · have hrne : r ≠ 0 := fun hz => hune (by simpa [hz] using h)
        refine ⟨r⁻¹, inv_nonneg.mpr hr, ?_⟩
        rw [h, smul_smul, inv_mul_cancel₀ hrne, one_smul]
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, Or.inl h⟩

  integral_properTime_gap {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
      (hab : a ≤ b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
      (hv : ContinuousOn v (Icc a b))
      (hD : 0 ≤ minkowskiProduct (γ b - γ a) (γ b - γ a)) :
      let D := γ b - γ a
      (∫ t in a..b, minkowskiProduct D (v t) - properTimeRate 1 D * properTimeRate 1 (v t)) =
        properTimeRate 1 D * (properTimeRate 1 D - ∫ t in a..b, properTimeRate 1 (v t)) := by
    let D := γ b - γ a
    have hdisplacement : (∫ t in a..b, v t) = D :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (fun t ht => (hγ t ht).continuousWithinAt)
        (fun t ht => (hγ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (hv.intervalIntegrable_of_Icc hab)
    have hsq : properTimeRate 1 D * properTimeRate 1 D = minkowskiProduct D D := by
      simpa only [properTimeRate, SpeedOfLight.val_one, div_one] using Real.mul_self_sqrt hD
    have hM : IntervalIntegrable (fun t => minkowskiProduct D (v t)) volume a b :=
      ((minkowskiProduct D).continuous.comp_continuousOn hv).intervalIntegrable_of_Icc hab
    have hV := (continuous_properTimeRate 1).comp_continuousOn hv
    have hτ : IntervalIntegrable (fun t => properTimeRate 1 D * properTimeRate 1 (v t))
        volume a b :=
      (continuousOn_const.mul hV).intervalIntegrable_of_Icc hab
    calc
      _ = (∫ t in a..b, minkowskiProduct D (v t)) -
          (∫ t in a..b, properTimeRate 1 D * properTimeRate 1 (v t)) :=
            intervalIntegral.integral_sub hM hτ
      _ = _ := by
        rw [(minkowskiProduct D).intervalIntegral_comp_comm (hv.intervalIntegrable_of_Icc hab),
          hdisplacement, intervalIntegral.integral_const_mul, mul_sub, hsq]

  comparison {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
      (c : SpeedOfLight) (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
      (hv : ContinuousOn v (Icc a b)) (hfuture : ∀ t ∈ Icc a b, causallyFollows 0 (v t))
      (hend : γ b ∈ interiorFutureLightCone (γ a)) :
      properTime c γ a b ≤ properTimeBetween c (γ a) (γ b) ∧
      (properTime c γ a b = properTimeBetween c (γ a) (γ b) ↔
        ∀ t ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧ v t = r • (γ b - γ a)) := by
    let D := γ b - γ a
    let gap : ℝ → ℝ := fun t =>
      minkowskiProduct D (v t) - properTimeRate 1 D * properTimeRate 1 (v t)
    have hD := causallyFollows_zero_sub (Or.inl hend)
    have hDpos := (timeLike_iff_norm_sq_pos D).mp hend.1
    have hDne : D ≠ 0 := by
      intro h
      simp [h] at hDpos
    have hpos : 0 < properTimeRate 1 D := properTimeRate_pos_ofTimeLike 1 D hend.1
    have hτ : properTimeBetween c (γ a) (γ b) = properTimeRate 1 D / (c : ℝ) := by
      simp [properTimeBetween_eq_sqrt, properTimeRate, D]
    have hV := (continuous_properTimeRate 1).comp_continuousOn hv
    have hM := (minkowskiProduct D).continuous.comp_continuousOn hv
    have hgc : ContinuousOn gap (Icc a b) := hM.sub (continuousOn_const.mul hV)
    have hgn : ∀ t ∈ Icc a b, 0 ≤ gap t := fun t ht => sub_nonneg.mpr (by
      simpa only [properTimeRate, SpeedOfLight.val_one, div_one] using
        sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hD (hfuture t ht))
    have hG : (∫ t in a..b, gap t) =
        properTimeRate 1 D * (properTimeRate 1 D - ∫ t in a..b, properTimeRate 1 (v t)) :=
      integral_properTime_gap hab.le hγ hv hDpos.le
    -- Convert the geometric comparison to clock times using the positive factor 1 / c.
    rw [properTime_eq_properTime_one_div, hτ, div_le_div_iff_of_pos_right c.val_pos,
      div_left_inj₀ c.val_ne_zero, properTime_eq_integral 1 hab hγ]
    refine ⟨?_, ?_⟩
    · have hg := intervalIntegral.integral_nonneg (μ := volume) hab.le hgn
      rw [hG] at hg
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hg hpos)
    · have heq : (∫ t in a..b, properTimeRate 1 (v t)) = properTimeRate 1 D ↔
          (∫ t in a..b, gap t) = 0 := by
        rw [hG, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero, eq_comm]
      rw [heq]
      constructor
      · intro hz t ht
        have htzero : gap t = 0 := by
          by_contra hne
          have hp := intervalIntegral.integral_pos hab hgc
            (fun x hx => hgn x (Ioc_subset_Icc_self hx))
            ⟨t, ht, lt_of_le_of_ne (hgn t ht) (fun h => hne h.symm)⟩
          exact hp.ne' hz
        exact (minkowskiProduct_eq_iff_nonneg_smul hD hDne (hfuture t ht)).mp
          (sub_eq_zero.mp htzero)
      · intro hray
        rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := ℝ)]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        intro t ht
        exact sub_eq_zero.mpr ((minkowskiProduct_eq_iff_nonneg_smul hD hDne (hfuture t ht)).mpr
          (hray t ht))

/-- Equality holds exactly when every tangent is a nonnegative multiple of the endpoint
displacement, allowing the parameter to trace the straight worldline at a varying rate. -/
lemma properTime_eq_properTimeBetween_iff_tangent {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (c : SpeedOfLight) (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hfuture : ∀ t ∈ Icc a b, causallyFollows 0 (v t))
    (hend : γ b ∈ interiorFutureLightCone (γ a)) :
    properTime c γ a b = properTimeBetween c (γ a) (γ b) ↔
      ∀ t ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧ v t = r • (γ b - γ a) :=
  (properTime_le_properTimeBetween.comparison c hab hγ hv hfuture hend).2

/-- Equality holds exactly when the worldline traverses the straight segment in order,
including non-affine parametrizations. -/
lemma properTime_eq_properTimeBetween_iff {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (c : SpeedOfLight) (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hfuture : ∀ t ∈ Icc a b, causallyFollows 0 (v t))
    (hend : γ b ∈ interiorFutureLightCone (γ a)) :
    properTime c γ a b = properTimeBetween c (γ a) (γ b) ↔
      ∃ s : ℝ → ℝ, MonotoneOn s (Icc a b) ∧ s a = 0 ∧ s b = 1 ∧
        EqOn γ (fun t => γ a + s t • (γ b - γ a)) (Icc a b) := by
  rw [properTime_eq_properTimeBetween_iff_tangent c hab hγ hv hfuture hend]
  let D := γ b - γ a
  let L : SpaceTime d →L[ℝ] ℝ := (minkowskiProduct D D)⁻¹ • minkowskiProduct D
  let s (t : ℝ) := L (γ t - γ a)
  let line (t : ℝ) := γ a + s t • D
  have hD := causallyFollows_zero_sub (Or.inl hend)
  have hDpos := (timeLike_iff_norm_sq_pos D).mp hend.1
  have hL : L D = 1 := by
    simp [L, inv_mul_cancel₀ hDpos.ne']
  have hsStart : s a = 0 := by simp [s]
  have hs t ht : HasDerivWithinAt s (L (v t)) (Icc a b) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t ((hγ t ht).sub_const (γ a))
  have hl (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt line (L (v t) • D) (Icc a b) t := by
    exact ((hs t ht).smul_const D).const_add (γ a)
  have hn (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ L (v t) :=
    mul_nonneg (inv_nonneg.mpr hDpos.le)
      ((mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
        (sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hD (hfuture t ht)))
  constructor
  · intro hray
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hs t ht).continuousWithinAt)
      (fun t ht => (hs t (interior_subset ht)).mono interior_subset)
      (fun t ht => hn t (interior_subset ht))
    refine ⟨s, hm, hsStart, hL, (convex_Icc a b).eqOn_of_fderivWithin_eq
      (fun t ht => (hγ t ht).differentiableWithinAt) (fun t ht => (hl t ht).differentiableWithinAt)
      (uniqueDiffOn_Icc hab) ?_ ⟨le_rfl, hab.le⟩ (by simp [hsStart])⟩
    intro t ht
    have heq : v t = L (v t) • D := by
      obtain ⟨r, _, hr⟩ := hray t ht
      rw [hr, map_smul, hL, smul_eq_mul, mul_one]
    have huniq := uniqueDiffOn_Icc hab t ht
    rw [(hγ t ht).hasFDerivWithinAt.fderivWithin huniq,
      (hl t ht).hasFDerivWithinAt.fderivWithin huniq, ← heq]
  · rintro ⟨u, _, _, _, hline⟩ t ht
    have hOn : EqOn γ line (Icc a b) := fun x hx => by
      have hΔ : γ x - γ a = u x • D := by rw [hline hx, add_sub_cancel_left]
      have hsu : s x = u x := by
        show L (γ x - γ a) = u x
        rw [hΔ, map_smul, hL, smul_eq_mul, mul_one]
      simpa only [line, hsu] using hline hx
    have huniq := uniqueDiffOn_Icc hab t ht
    exact ⟨L (v t), hn t ht, ((hγ t ht).derivWithin huniq).symm.trans
      (((hl t ht).congr_of_mem (fun x hx => hOn hx) ht).derivWithin huniq)⟩

end SpaceTime

end
