/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
/-!

# Trapping in a magnetic mirror

The condition for the reflection of a particle by a strong magnetic field.

## i. Overview

A particle moves along a magnetic field line with the arclength `l` and the parallel velocity `u`.
There is no electric field. In the guiding-center approximation the magnetic moment `μ` is an
adiabatic invariant, and the motion along the line obeys `m du/dt = -μ dB/dl`, so that the
energy `ℰ = m u² / 2 + μ B(l)` is constant. This module takes the constant magnetic moment and
energy as its model of the motion; it does not derive them from the motion in three dimensions.
The field strength has the value `B_max` at both ends of a well and is smaller between them.

The angle `θ₀` between the velocity and the magnetic field at a point with field strength `B₀`
determines the fate of the particle. The energy of the motion across the field is `ℰ sin² θ₀`, so at
this point `μ B₀ = ℰ sin² θ₀`. The particle is trapped in the well if `sin² θ₀ > B₀ / B_max`. It
leaves the well if `sin² θ₀ < B₀ / B_max`. In the case of equality the parallel velocity vanishes
only at the ends of the well, and the particle does not turn back between them.

## ii. Key results

- `ClassicalMechanics.MirrorOrbit` : The motion of a particle along a field line.
- `ClassicalMechanics.MirrorOrbit.mem_Ioo_of_lt` : Trapping.
- `ClassicalMechanics.MirrorOrbit.exists_notMem_Icc_of_lt` : Escape.
- `ClassicalMechanics.MirrorOrbit.trapped_iff` : The criterion in terms of the pitch angle.
- `ClassicalMechanics.MirrorOrbit.velocity_ne_zero_of_eq` : The marginal case.

## iii. Table of contents

- A. The motion along a field line
- B. Trapping and escape
- C. The marginal case

## iv. References

* T. G. Northrop, The Adiabatic Motion of Charged Particles, Interscience, 1963, Chapter 1: the
  energy `m v∥² / 2 + M B` of the guiding-center motion on page 23, and the mirror force
  `-M ∂B/∂s` in the parallel equation of motion (1.20) on pages 26 and 27. [ref: northrop_1963]
* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 3.4: the parallel motion and its energy, equations (3.4.17) to
  (3.4.19) on page 42, and the pitch angle `sin² α = B / B_m` and the loss cone
  `sin² α₀ = B₀ / B_max`, equations (3.4.21) to (3.4.23) on page 43.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace ClassicalMechanics

open Set

/-!

## A. The motion along a field line

-/

/-- The motion of a particle of mass `m` with the magnetic moment `μ` along a field line with the
field strength `B`. The energy `ℰ` is constant. -/
structure MirrorOrbit (B : ℝ → ℝ) (m μ ℰ : ℝ) where
  /-- The arclength as a function of time. -/
  position : ℝ → ℝ
  /-- The parallel velocity as a function of time. -/
  velocity : ℝ → ℝ
  /-- The velocity is the derivative of the position. -/
  hasDerivAt_position : ∀ t, HasDerivAt position (velocity t) t
  /-- The velocity is continuous. -/
  continuous_velocity : Continuous velocity
  /-- The energy is constant. -/
  energy_eq : ∀ t, m * velocity t ^ 2 / 2 + μ * B (position t) = ℰ

namespace MirrorOrbit

variable {B : ℝ → ℝ} {m μ ℰ a b Bmax B₀ θ₀ : ℝ} (o : MirrorOrbit B m μ ℰ)

/-- The position is a continuous function of time. -/
lemma continuous_position : Continuous o.position :=
  continuous_iff_continuousAt.mpr fun t => (o.hasDerivAt_position t).continuousAt

include o in
/-- The particle cannot reach a point where `μ B` exceeds the energy. -/
lemma mul_field_le (hm : 0 ≤ m) (t : ℝ) : μ * B (o.position t) ≤ ℰ := by
  have h := o.energy_eq t
  have := mul_nonneg hm (sq_nonneg (o.velocity t))
  linarith

/-!

## B. Trapping and escape

-/

/-- A particle with `ℰ < μ B_max` that is in the well at one time is in the well at all times. -/
lemma mem_Ioo_of_lt (hm : 0 ≤ m) (ha : B a = Bmax) (hb : B b = Bmax) (hℰ : ℰ < μ * Bmax) {t₀ : ℝ}
    (h₀ : o.position t₀ ∈ Ioo a b) (t : ℝ) : o.position t ∈ Ioo a b := by
  have hconn : OrdConnected (range o.position) :=
    (isPreconnected_range o.continuous_position).ordConnected
  have hnot {c : ℝ} (hc : B c = Bmax) : c ∉ range o.position := by
    rintro ⟨t', rfl⟩
    have := o.mul_field_le hm t'
    rw [hc] at this
    linarith
  constructor
  · by_contra h
    exact hnot ha (hconn.out (mem_range_self t) (mem_range_self t₀) ⟨not_lt.mp h, h₀.1.le⟩)
  · by_contra h
    exact hnot hb (hconn.out (mem_range_self t₀) (mem_range_self t) ⟨h₀.2.le, not_lt.mp h⟩)

/-- A continuous velocity whose magnitude is at least `c > 0` after the time `t₀` has a constant
sign. -/
private lemma le_or_le_neg_of_le_abs {v : ℝ → ℝ} (hv : Continuous v) {c t₀ : ℝ} (hc : 0 < c)
    (h : ∀ t > t₀, c ≤ |v t|) : (∀ t > t₀, c ≤ v t) ∨ ∀ t > t₀, v t ≤ -c := by
  by_contra! hcon
  obtain ⟨⟨t₁, ht₁, h₁⟩, t₂, ht₂, h₂⟩ := hcon
  have h₁' : v t₁ ≤ 0 := by
    by_contra! h3
    have := h t₁ ht₁
    rw [abs_of_pos h3] at this
    linarith
  have h₂' : 0 ≤ v t₂ := by
    by_contra! h3
    have := h t₂ ht₂
    rw [abs_of_neg h3] at this
    linarith
  obtain ⟨t, ht, h0⟩ := isPreconnected_Ioi.intermediate_value (mem_Ioi.mpr ht₁) (mem_Ioi.mpr ht₂)
    hv.continuousOn ⟨h₁', h₂'⟩
  have := h t ht
  rw [h0, abs_zero] at this
  linarith

/-- A particle with `μ B_max < ℰ` leaves the well. -/
lemma exists_notMem_Icc_of_lt (hm : 0 < m) (hμ : 0 ≤ μ) (hB : ∀ l ∈ Icc a b, B l ≤ Bmax)
    (hℰ : μ * Bmax < ℰ) (t₀ : ℝ) : ∃ t > t₀, o.position t ∉ Icc a b := by
  by_contra! hin
  -- The speed has a positive lower bound as long as the particle is in the well.
  set c := √(2 * (ℰ - μ * Bmax) / m)
  have hc : 0 < c := Real.sqrt_pos.mpr (by have := sub_pos.mpr hℰ; positivity)
  have hspeed (t : ℝ) (ht : t₀ < t) : c ≤ |o.velocity t| := by
    refine Real.sqrt_le_sqrt (y := o.velocity t ^ 2) ?_ |>.trans_eq (Real.sqrt_sq_eq_abs _)
    rw [div_le_iff₀ hm]
    have h1 := o.energy_eq t
    have h2 := mul_le_mul_of_nonneg_left (hB _ (hin t ht)) hμ
    linarith
  -- The velocity has a constant sign, and the particle covers an arbitrary distance.
  have hsign := le_or_le_neg_of_le_abs o.continuous_velocity hc hspeed
  have hdiff : Differentiable ℝ o.position := fun t => (o.hasDerivAt_position t).differentiableAt
  have hderiv (t : ℝ) : deriv o.position t = o.velocity t := (o.hasDerivAt_position t).deriv
  set s := t₀ + 1
  set T := s + (b - a + 1) / c
  have hs := hin s (by simp [s])
  have hab : a ≤ b := hs.1.trans hs.2
  have hsT : s ≤ T := by
    have : 0 ≤ (b - a + 1) / c := div_nonneg (by linarith) hc.le
    simp only [T]
    linarith
  have hT := hin T ((show t₀ < s by simp [s]).trans_le hsT)
  have hcT : c * (T - s) = b - a + 1 := by
    simp only [T, add_sub_cancel_left]
    field_simp
  rcases hsign with h | h
  · have := (convex_Ici s).mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
      hdiff.differentiableOn (C := c) (fun t ht => by
        rw [hderiv]
        rw [interior_Ici] at ht
        exact h t ((show t₀ < s by simp [s]).trans ht)) s self_mem_Ici T hsT hsT
    linarith [hs.1, hT.2]
  · have := (convex_Ici s).image_sub_le_mul_sub_of_deriv_le hdiff.continuous.continuousOn
      hdiff.differentiableOn (C := -c) (fun t ht => by
        rw [hderiv]
        rw [interior_Ici] at ht
        exact h t ((show t₀ < s by simp [s]).trans ht)) s self_mem_Ici T hsT hsT
    linarith [hs.2, hT.1]

/-- A particle with the speed `√(2 ℰ / m)` whose velocity along the field is `cos θ₀` times this
speed has the pitch angle `θ₀`. The energy of the motion across the field is then
`μ B = ℰ sin² θ₀`. -/
lemma mul_field_eq_of_velocity_eq (hm : 0 < m) (hℰ : 0 ≤ ℰ) {t₀ : ℝ}
    (hpitch : o.velocity t₀ = √(2 * ℰ / m) * Real.cos θ₀) :
    μ * B (o.position t₀) = ℰ * Real.sin θ₀ ^ 2 := by
  have h1 := o.energy_eq t₀
  rw [hpitch, mul_pow, Real.sq_sqrt (by positivity)] at h1
  have h2 : m * (2 * ℰ / m * Real.cos θ₀ ^ 2) / 2 = ℰ * Real.cos θ₀ ^ 2 := by
    field_simp
  rw [h2] at h1
  linear_combination h1 - ℰ * Real.sin_sq_add_cos_sq θ₀

/-- The trapping criterion. At the time `t₀` a particle is in the well at a point with the field
strength `B₀` and has the pitch angle `θ₀`: its velocity along the field is `cos θ₀` times the speed
`√(2 ℰ / m)`. If `sin² θ₀` differs from `B₀ / B_max`, then the particle is trapped if and only if
`sin² θ₀` is the larger one. -/
lemma trapped_iff (hm : 0 < m) (hμ : 0 ≤ μ) (hℰ : 0 < ℰ) {t₀ : ℝ} (hB₀ : B (o.position t₀) = B₀)
    (hB₀' : 0 < B₀) (hmax : 0 < Bmax) (ha : B a = Bmax) (hb : B b = Bmax)
    (hB : ∀ l ∈ Icc a b, B l ≤ Bmax) (h₀ : o.position t₀ ∈ Ioo a b)
    (hpitch : o.velocity t₀ = √(2 * ℰ / m) * Real.cos θ₀)
    (hne : Real.sin θ₀ ^ 2 ≠ B₀ / Bmax) :
    (∀ t, o.position t ∈ Ioo a b) ↔ B₀ / Bmax < Real.sin θ₀ ^ 2 := by
  have hperp := hB₀ ▸ o.mul_field_eq_of_velocity_eq hm hℰ.le hpitch
  have key : μ * Bmax * B₀ = ℰ * (Real.sin θ₀ ^ 2 * Bmax) := by linear_combination Bmax * hperp
  constructor
  · intro h
    by_contra hlt
    have h1 := lt_of_le_of_ne (not_lt.mp hlt) hne
    rw [lt_div_iff₀ hmax] at h1
    have h2 : μ * Bmax < ℰ := by
      refine lt_of_mul_lt_mul_right ?_ hB₀'.le
      rw [key]
      exact mul_lt_mul_of_pos_left h1 hℰ
    obtain ⟨t, _, ht⟩ := o.exists_notMem_Icc_of_lt hm hμ hB h2 t₀
    exact ht (Ioo_subset_Icc_self (h t))
  · intro h
    rw [div_lt_iff₀ hmax] at h
    refine o.mem_Ioo_of_lt hm.le ha hb ?_ h₀
    refine lt_of_mul_lt_mul_right ?_ hB₀'.le
    rw [key]
    exact mul_lt_mul_of_pos_left h hℰ

/-!

## C. The marginal case

-/

/-- If the energy is exactly `μ B_max`, then the parallel velocity vanishes at the ends of the well
and at no point between them. -/
lemma velocity_ne_zero_of_eq (hμ : 0 < μ) (hB : ∀ l ∈ Ioo a b, B l < Bmax) (hℰ : ℰ = μ * Bmax)
    {t : ℝ} (ht : o.position t ∈ Ioo a b) : o.velocity t ≠ 0 := by
  intro h
  have h1 := o.energy_eq t
  have h2 := mul_lt_mul_of_pos_left (hB _ ht) hμ
  rw [h] at h1
  linarith

/-- If the energy is exactly `μ B_max`, then the parallel velocity vanishes at a point with the
field strength `B_max`. -/
lemma velocity_eq_zero_of_eq (hm : m ≠ 0) (hℰ : ℰ = μ * Bmax) {t : ℝ}
    (ht : B (o.position t) = Bmax) : o.velocity t = 0 := by
  have h1 := o.energy_eq t
  rw [ht] at h1
  have h2 : m * o.velocity t ^ 2 = 0 := by linarith
  simpa [hm] using h2

end MirrorOrbit

end ClassicalMechanics
