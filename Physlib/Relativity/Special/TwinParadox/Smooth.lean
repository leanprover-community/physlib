/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Physlib.Relativity.Special.ProperTime
/-!
# Twin paradox with smooth acceleration

A smooth out-and-back trip in Minkowski spacetime with unequal elapsed clock times.

## i. Overview

At reunion, the twin at rest has recorded more elapsed time than the twin who made
the smooth out-and-back trip.

## ii. Key results

- `SpecialRelativity.smoothTwinWorldline_properTime_lt` proves the strict proper time inequality.

## iii. Table of contents

- A. Smooth out-and-back trip

## iv. References

* None.
-/

@[expose] public section

open Set Lorentz Vector
open scoped ContDiff

noncomputable section

/-!
## A. Smooth out-and-back trip

The inertial twin stays at the spatial origin. During `0 ≤ t ≤ 1`, the travelling twin moves
along one spatial axis, turns halfway through and returns. Here `t` is the Lorentz time coordinate,
so the elapsed coordinate time is `t / c`.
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

/-- The tangent to the travelling twin's worldline, parametrized by the Lorentz time coordinate. -/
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
lemma smoothTwinWorldline_properTime_lt {d : ℕ} (c : SpeedOfLight) (i : Fin d) :
    properTime c (smoothTwinWorldline i) 0 1 <
      properTimeBetween c (smoothTwinWorldline i 0) (smoothTwinWorldline i 1) := by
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
  apply lt_of_le_of_ne (properTime_le_properTimeBetween c hab hγ hv hf hend)
  intro heq
  obtain ⟨r, _, hr⟩ := (properTime_eq_properTimeBetween_iff_tangent c hab hγ hv hf hend).mp heq 0
    ⟨le_rfl, hab.le⟩
  rw [smoothTwinWorldline_displacement] at hr
  have hc := congrArg (fun v : SpaceTime d => v (Sum.inr i)) hr
  norm_num [smoothTwinVelocity, Lorentz.Vector.basis_apply] at hc

end SpecialRelativity

end
