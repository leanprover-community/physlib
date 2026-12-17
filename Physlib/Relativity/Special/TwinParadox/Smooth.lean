/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Physlib.Relativity.Special.ProperTime
public import Physlib.Relativity.Causality.CausallyFollows
/-!
# Twin paradox with smooth acceleration

Proper time maximization and its equality case for smooth worldlines in Minkowski spacetime.

## i. Overview

At reunion, the inertial twin's clock records at least as much time as the travelling twin's.
The two readings agree exactly when both twins follow the same straight worldline
between departure and reunion.

## ii. Key results

- `SpaceTime.properTime_le_properTimeBetween` bounds proper time on C¹ future-directed causal
  curves by the time on the straight segment between their timelike-separated endpoints.
- `SpaceTime.properTime_eq_properTimeBetween_iff` gives equality exactly when the curve traverses
  that segment in order.
- `SpecialRelativity.smoothTwinWorldline_properTime_lt` gives strict inequality
  in a smooth out-and-back trip.

## iii. Table of contents

- A. Proper time maximization
- B. Smooth out-and-back trip

## iv. References

* None.
-/

@[expose] public section

open Set MeasureTheory Lorentz Vector
open scoped ContDiff

noncomputable section

/-!
## A. Proper time maximization

The displacement from departure to reunion sets the time axis of the inertial twin.
Minkowski projection onto this axis gives the time in that twin's rest frame.
Scaling departure to 0 and reunion to 1 expresses that time as a fraction of the trip.
-/

namespace SpaceTime

/-- The inertial worldline maximizes proper time among continuously differentiable
future-directed causal curves with the same timelike-separated endpoints. -/
lemma properTime_le_properTimeBetween {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hfuture : ∀ t ∈ Icc a b, causallyFollows 0 (v t))
    (hend : γ b ∈ interiorFutureLightCone (γ a)) :
    properTime γ a b ≤ properTimeBetween (γ a) (γ b) :=
  (comparison hab hγ hv hfuture hend).1
where
  minkowskiProduct_eq_iff_nonneg_smul {d : ℕ} {u v : SpaceTime d}
      (hu : causallyFollows 0 u) (hune : u ≠ 0) (hv : causallyFollows 0 v) :
      minkowskiProduct u v = properTimeRate u * properTimeRate v ↔
        ∃ r : ℝ, 0 ≤ r ∧ v = r • u := by
    simp only [properTimeRate, minkowskiProduct_eq_iff_of_causallyFollows hu hv]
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
      (∫ t in a..b, minkowskiProduct D (v t) - properTimeRate D * properTimeRate (v t)) =
        properTimeRate D * (properTimeRate D - ∫ t in a..b, properTimeRate (v t)) := by
    let D := γ b - γ a
    have hdisplacement : (∫ t in a..b, v t) = D :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (fun t ht => (hγ t ht).continuousWithinAt)
        (fun t ht => (hγ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (hv.intervalIntegrable_of_Icc hab)
    have hsq : properTimeRate D * properTimeRate D = minkowskiProduct D D := by
      simpa only [properTimeRate] using Real.mul_self_sqrt hD
    have hM : IntervalIntegrable (fun t => minkowskiProduct D (v t)) volume a b :=
      ((minkowskiProduct D).continuous.comp_continuousOn hv).intervalIntegrable_of_Icc hab
    have hV := continuous_properTimeRate.comp_continuousOn hv
    have hτ : IntervalIntegrable (fun t => properTimeRate D * properTimeRate (v t)) volume a b :=
      (continuousOn_const.mul hV).intervalIntegrable_of_Icc hab
    calc
      _ = (∫ t in a..b, minkowskiProduct D (v t)) -
          (∫ t in a..b, properTimeRate D * properTimeRate (v t)) :=
            intervalIntegral.integral_sub hM hτ
      _ = _ := by
        rw [(minkowskiProduct D).intervalIntegral_comp_comm (hv.intervalIntegrable_of_Icc hab),
          hdisplacement, intervalIntegral.integral_const_mul, mul_sub, hsq]

  comparison {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
      (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
      (hv : ContinuousOn v (Icc a b)) (hfuture : ∀ t ∈ Icc a b, causallyFollows 0 (v t))
      (hend : γ b ∈ interiorFutureLightCone (γ a)) :
      properTime γ a b ≤ properTimeBetween (γ a) (γ b) ∧
      (properTime γ a b = properTimeBetween (γ a) (γ b) ↔
        ∀ t ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧ v t = r • (γ b - γ a)) := by
    let D := γ b - γ a
    let gap : ℝ → ℝ := fun t => minkowskiProduct D (v t) - properTimeRate D * properTimeRate (v t)
    have hD := causallyFollows_zero_sub (Or.inl hend)
    have hDpos := (timeLike_iff_norm_sq_pos D).mp hend.1
    have hDne : D ≠ 0 := by
      intro h
      simp [h] at hDpos
    have hpos : 0 < properTimeRate D := Real.sqrt_pos_of_pos hDpos
    have hτ : properTimeRate D = properTimeBetween (γ a) (γ b) :=
      (properTimeBetween_eq_sqrt (γ a) (γ b)).symm
    have hV := continuous_properTimeRate.comp_continuousOn hv
    have hM := (minkowskiProduct D).continuous.comp_continuousOn hv
    have hgc : ContinuousOn gap (Icc a b) := hM.sub (continuousOn_const.mul hV)
    have hgn : ∀ t ∈ Icc a b, 0 ≤ gap t := fun t ht => sub_nonneg.mpr (by
      simpa only [properTimeRate] using
        sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hD (hfuture t ht))
    have hG : (∫ t in a..b, gap t) =
        properTimeRate D * (properTimeRate D - ∫ t in a..b, properTimeRate (v t)) :=
      integral_properTime_gap hab.le hγ hv hDpos.le
    rw [properTime_eq_integral hab hγ, ← hτ]
    refine ⟨?_, ?_⟩
    · have hg := intervalIntegral.integral_nonneg (μ := volume) hab.le hgn
      rw [hG] at hg
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hg hpos)
    · have heq : (∫ t in a..b, properTimeRate (v t)) = properTimeRate D ↔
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

/-- Equality holds exactly when each tangent lies on the future ray of the endpoint displacement.
This allows the rate at which the parameter traces the straight worldline to vary. -/
lemma properTime_eq_properTimeBetween_iff_tangent {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hfuture : ∀ t ∈ Icc a b, causallyFollows 0 (v t))
    (hend : γ b ∈ interiorFutureLightCone (γ a)) :
    properTime γ a b = properTimeBetween (γ a) (γ b) ↔
      ∀ t ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧ v t = r • (γ b - γ a) :=
  (properTime_le_properTimeBetween.comparison hab hγ hv hfuture hend).2

/-- Equality holds exactly when the worldline traverses the straight segment in order.
A clock can follow the inertial worldline even when its parameter is not affine. -/
lemma properTime_eq_properTimeBetween_iff {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hfuture : ∀ t ∈ Icc a b, causallyFollows 0 (v t))
    (hend : γ b ∈ interiorFutureLightCone (γ a)) :
    properTime γ a b = properTimeBetween (γ a) (γ b) ↔
      ∃ s : ℝ → ℝ, MonotoneOn s (Icc a b) ∧ s a = 0 ∧ s b = 1 ∧
        EqOn γ (fun t => γ a + s t • (γ b - γ a)) (Icc a b) := by
  rw [properTime_eq_properTimeBetween_iff_tangent hab hγ hv hfuture hend]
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

/-!
## B. Smooth out-and-back trip

In coordinates with `c = 1`, the inertial twin stays at the spatial origin. During `0 ≤ t ≤ 1`,
the travelling twin moves along one spatial axis, turns halfway through and returns to the origin.
-/

namespace SpecialRelativity

open SpaceTime

/-- The travelling twin has time coordinate `t` and position `t * (1 - t) / 2` along axis `i`. -/
def smoothTwinWorldline {d : ℕ} (i : Fin d) (t : ℝ) : SpaceTime d :=
  t • Lorentz.Vector.basis (Sum.inl 0) + (t * (1 - t) / 2) • Lorentz.Vector.basis (Sum.inr i)

/-- The out-and-back trip is smooth, including through its turnaround. -/
lemma contDiff_smoothTwinWorldline {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (smoothTwinWorldline i) := by
  unfold smoothTwinWorldline
  fun_prop

/-- The derivative of the travelling twin's worldline with respect to inertial coordinate time. -/
private def smoothTwinVelocity {d : ℕ} (i : Fin d) (t : ℝ) : SpaceTime d :=
  Lorentz.Vector.basis (Sum.inl 0) + ((1 - 2 * t) / 2) • Lorentz.Vector.basis (Sum.inr i)

private lemma hasDerivAt_smoothTwinWorldline {d : ℕ} (i : Fin d) (t : ℝ) :
    HasDerivAt (smoothTwinWorldline i) (smoothTwinVelocity i t) t := by
  have h : HasDerivAt (fun x : ℝ => x * (1 - x) / 2) ((1 - 2 * t) / 2) t := by
    convert ((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub
      (hasDerivAt_id t))).div_const 2 using 1 <;> simp [id]; ring
  have hpath : smoothTwinWorldline i = (fun s : ℝ => s • Lorentz.Vector.basis (Sum.inl 0)) +
      (fun s : ℝ => (s * (1 - s) / 2) • Lorentz.Vector.basis (Sum.inr i)) := by
    funext s
    simp only [smoothTwinWorldline, Pi.add_apply]
  rw [hpath]
  simpa only [smoothTwinVelocity, id, one_smul] using
    ((hasDerivAt_id t).smul_const (Lorentz.Vector.basis (Sum.inl 0))).add
      (h.smul_const (Lorentz.Vector.basis (Sum.inr i)))

private lemma smoothTwinVelocity_mem_interiorFutureLightCone {d : ℕ} (i : Fin d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : smoothTwinVelocity i t ∈ interiorFutureLightCone 0 := by
  have hs : |(1 - 2 * t) / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsq : ((1 - 2 * t) / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    exact sq_le_sq.mpr (by simpa using hs)
  rw [interiorFutureLightCone, mem_ofPred_eq, sub_zero, timeLike_iff_norm_sq_pos]
  constructor
  · rw [minkowskiProduct_toCoord]
    simp [smoothTwinVelocity, Lorentz.Vector.basis_apply, mul_ite, ite_mul]
    nlinarith
  · simp [smoothTwinVelocity, Lorentz.Vector.basis_apply]

private lemma smoothTwinWorldline_displacement {d : ℕ} (i : Fin d) :
    smoothTwinWorldline i 1 - smoothTwinWorldline i 0 = Lorentz.Vector.basis (Sum.inl 0) := by
  simp [smoothTwinWorldline]

/-- The travelling twin's clock records less elapsed time than the clock at rest. -/
lemma smoothTwinWorldline_properTime_lt {d : ℕ} (i : Fin d) :
    properTime (smoothTwinWorldline i) 0 1 <
      properTimeBetween (smoothTwinWorldline i 0) (smoothTwinWorldline i 1) := by
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (smoothTwinWorldline i) (smoothTwinVelocity i t) (Icc 0 1) t :=
    fun t _ => (hasDerivAt_smoothTwinWorldline i t).hasDerivWithinAt
  have hv : ContinuousOn (smoothTwinVelocity i) (Icc 0 1) := by
    unfold smoothTwinVelocity
    fun_prop
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, causallyFollows 0 (smoothTwinVelocity i t) :=
    fun _ ht => Or.inl (smoothTwinVelocity_mem_interiorFutureLightCone i ht)
  have hend : smoothTwinWorldline i 1 ∈ interiorFutureLightCone (smoothTwinWorldline i 0) := by
    rw [interiorFutureLightCone, mem_ofPred_eq, smoothTwinWorldline_displacement]
    simp [timeLike_iff_norm_sq_pos, minkowskiProduct_toCoord,
      Lorentz.Vector.basis_apply]
  apply lt_of_le_of_ne (properTime_le_properTimeBetween hab hγ hv hf hend)
  intro heq
  obtain ⟨r, _, hr⟩ := (properTime_eq_properTimeBetween_iff_tangent hab hγ hv hf hend).mp heq 0
    ⟨le_rfl, hab.le⟩
  rw [smoothTwinWorldline_displacement] at hr
  have hc := congrArg (fun v : SpaceTime d => v (Sum.inr i)) hr
  norm_num [smoothTwinVelocity, Lorentz.Vector.basis_apply] at hc

end SpecialRelativity

end
