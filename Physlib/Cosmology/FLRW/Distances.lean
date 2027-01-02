/-
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philippe Kevorkian, Jinzheng Li
-/
module

public import Physlib.Cosmology.FLRW.DeSitter
public import Physlib.Cosmology.FLRW.SpecificCases.EinsteinDeSitter
public import Physlib.Cosmology.FLRW.SpecificCases.RadiationDominated
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# Distances and redshift in FLRW cosmology

## i. Overview

The distances of this file are defined for an FLRW model. They have their meaning at the times
of the interval of the model.

The comoving distance of a source emitting at the time `t` and observed at `t₀` is
`χ = c ∫_t^{t₀} dτ / a(τ)`, so that `∂ₜ χ = - c / a`. The redshift is `1 + z = a(t₀) / a(t)`,
with `∂ₜ z = -(1 + z) H`. Combining the two gives `∂ₜ χ = (c / (a(t₀) H)) ∂ₜ z`. For
`a(t₀) = 1`, this is the change of variables `dχ = c dz / H` behind the distance integrals in the
redshift.

The proper distance `D = a χ` obeys the Hubble-Lemaître law `∂ₜ D = H D`. The recession velocity
equals `c` exactly at the Hubble radius `R_H = c / H`.

The transverse comoving distance `r(χ)` is the function `S` of the spatial geometry of the model.
Its closed forms are written in the curvature parameter `K` of that geometry, with curvature
radius `1 / √|K|`.

The particle and event horizons at `t` integrate `c / a` over the times of the interval of the model
before and after `t`. The particle horizon is computed for the flat power-law models, among them the
Einstein-de Sitter model `FLRW.einsteinDeSitter` and the radiation-dominated model
`FLRW.radiationDominated`. In both it grows without bound, so that ever more distant regions come
into view. The expanding de Sitter model `FLRW.deSitter` has an event horizon instead, at the
constant proper distance `c / H`: light emitted now from beyond it never arrives.

## ii. Key results

- `FLRW.comovingDistance`, `FLRW.deriv_comovingDistance`: `∂ₜ χ = - c / a`.
- `FLRW.redshift`, `FLRW.deriv_redshift`: `∂ₜ z = -(1 + z) H`.
- `FLRW.deriv_comovingDistance_eq_mul_deriv_redshift`: `∂ₜ χ = (c / (a(t₀) H)) ∂ₜ z`.
- `FLRW.properDistance`, `FLRW.deriv_properDistance`: the Hubble-Lemaître law.
- `FLRW.hubbleRadius`, `FLRW.hubbleRadius_pos`, `FLRW.hubbleConstant_mul_hubbleRadius`,
  `FLRW.deriv_properDistance_eq_iff`: the recession velocity at the Hubble
  radius.
- `FLRW.transverseComovingDistance` and its three closed forms.
- `FLRW.particleHorizon`, `FLRW.eventHorizon`.
- `FLRW.particleHorizon_powerLaw`, with the cases `FLRW.particleHorizon_einsteinDeSitter` and
  `FLRW.particleHorizon_radiationDominated`.
- `FLRW.eventHorizon_deSitter`, `FLRW.properDistance_eventHorizon_deSitter`,
  `FLRW.properDistance_eventHorizon_deSitter_eq_hubbleRadius`: the event horizon of the expanding
  de Sitter model is at the constant proper distance `c / H`.

## iii. Table of contents

- A. The comoving distance
- B. The redshift and the change of variables
- C. The proper distance and the Hubble radius
- D. The transverse comoving distance
- E. The horizons

-/

@[expose] public section

namespace Cosmology.FLRW

open Real Time FriedmannEquation

variable (U : FLRW)

/-!

## A. The comoving distance

-/

/-- The line-of-sight comoving distance `χ = c ∫_t^{t₀} dτ / a(τ)` of a source emitting at `t`
  and observed at `t₀`. -/
noncomputable def comovingDistance (c : SpeedOfLight) (t t₀ : Time) : ℝ :=
  (c : ℝ) * ∫ τ in t.val..t₀.val, 1 / U.a ⟨τ⟩

/-- For `t` and `t₀` in the interval of the model, `∂ₜ χ = - c / a`. -/
lemma deriv_comovingDistance {c : SpeedOfLight} {t₀ t : Time} (ht₀ : t₀ ∈ U.I) (ht : t ∈ U.I) :
    ∂ₜ (fun s => U.comovingDistance c s t₀) t = -(c : ℝ) / U.a t := by
  obtain ⟨τ⟩ := t
  have hS : IsOpen {σ : ℝ | (⟨σ⟩ : Time) ∈ U.I} := U.isOpen_I.preimage toRealCLE.symm.continuous
  have hf : ContinuousOn (fun σ : ℝ => 1 / U.a ⟨σ⟩) {σ : ℝ | (⟨σ⟩ : Time) ∈ U.I} :=
    continuousOn_const.div (U.differentiableOn_a.continuousOn.comp
      toRealCLE.symm.continuous.continuousOn fun _ h => h) fun _ h => U.a_ne_zero h
  have hsub : Set.uIcc τ t₀.val ⊆ {σ : ℝ | (⟨σ⟩ : Time) ∈ U.I} :=
    Set.OrdConnected.uIcc_subset (s := {σ : ℝ | (⟨σ⟩ : Time) ∈ U.I})
      ⟨fun _ hx _ hy _ hz => U.mk_mem_I_of_mem_Icc hx hy hz⟩ ht ht₀
  have h : HasDerivAt (fun σ : ℝ => ∫ x in σ..t₀.val, 1 / U.a ⟨x⟩) (-(1 / U.a ⟨τ⟩)) τ :=
    intervalIntegral.integral_hasDerivAt_left ((hf.mono hsub).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter hS τ ht) (hf.continuousAt (hS.mem_nhds ht))
  refine deriv_eq_of_hasDerivAt ((h.const_mul (c : ℝ)).congr_deriv ?_)
  ring

/-!

## B. The redshift and the change of variables

-/

/-- The redshift `z` of a source emitting at `t` and observed at `t₀`, with
  `1 + z = a(t₀) / a(t)`. -/
noncomputable def redshift (t₀ t : Time) : ℝ := U.a t₀ / U.a t - 1

lemma one_add_redshift (t₀ t : Time) : 1 + U.redshift t₀ t = U.a t₀ / U.a t := by
  unfold redshift
  ring

/-- For `t` in the interval of the model, `∂ₜ z = -(1 + z) H`. -/
lemma deriv_redshift {t₀ t : Time} (ht : t ∈ U.I) :
    ∂ₜ (U.redshift t₀) t = -(1 + U.redshift t₀ t) * hubbleConstant U.a t := by
  obtain ⟨τ⟩ := t
  have ha := U.a_ne_zero ht
  have hA := hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a ht)
  have h := ((hasDerivAt_const τ (U.a t₀)).div hA ha).sub_const 1
  refine (deriv_eq_of_hasDerivAt (f := U.redshift t₀) h).trans ?_
  unfold redshift hubbleConstant
  field_simp
  ring

/-- For `t` in the interval of the model, `∂ₜ a = a H`. -/
lemma deriv_scaleFactor_eq_mul_hubbleConstant {t : Time} (ht : t ∈ U.I) :
    ∂ₜ U.a t = U.a t * hubbleConstant U.a t := by
  have ha := U.a_ne_zero ht
  unfold hubbleConstant
  field_simp

/-- For `t` and `t₀` in the interval of the model with `H(t) ≠ 0`,
  `∂ₜ χ = (c / (a(t₀) H)) ∂ₜ z`. For `a(t₀) = 1`, this is the change of variables
  `dχ = c dz / H`. -/
lemma deriv_comovingDistance_eq_mul_deriv_redshift {c : SpeedOfLight} {t₀ t : Time}
    (ht₀ : t₀ ∈ U.I) (ht : t ∈ U.I) (hH : hubbleConstant U.a t ≠ 0) :
    ∂ₜ (fun s => U.comovingDistance c s t₀) t
      = (c : ℝ) / (U.a t₀ * hubbleConstant U.a t) * ∂ₜ (U.redshift t₀) t := by
  rw [U.deriv_comovingDistance ht₀ ht, U.deriv_redshift ht, one_add_redshift]
  have ha := U.a_ne_zero ht
  have ha₀ := U.a_ne_zero ht₀
  field_simp

/-!

## C. The proper distance and the Hubble radius

-/

/-- The proper distance `D = a χ` at fixed comoving distance `χ`. -/
noncomputable def properDistance (χ : ℝ) (t : Time) : ℝ := U.a t * χ

/-- The Hubble-Lemaître law `∂ₜ D = H D`, for `t` in the interval of the model. -/
lemma deriv_properDistance {χ : ℝ} {t : Time} (ht : t ∈ U.I) :
    ∂ₜ (U.properDistance χ) t = hubbleConstant U.a t * U.properDistance χ t := by
  obtain ⟨τ⟩ := t
  have ha := U.a_ne_zero ht
  have hA := hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a ht)
  refine (deriv_eq_of_hasDerivAt (f := U.properDistance χ) (hA.mul_const χ)).trans ?_
  unfold hubbleConstant properDistance
  field_simp

/-- The Hubble radius `R_H = c / H`. -/
noncomputable def hubbleRadius (c : SpeedOfLight) (t : Time) : ℝ :=
  (c : ℝ) / hubbleConstant U.a t

/-- The Hubble radius is positive where the universe is expanding, `0 < H(t)`. -/
lemma hubbleRadius_pos (c : SpeedOfLight) {t : Time} (hH : 0 < hubbleConstant U.a t) :
    0 < U.hubbleRadius c t :=
  div_pos c.val_pos hH

/-- The Hubble parameter times the Hubble radius is the speed of light, `H R_H = c`, wherever
  `H(t) ≠ 0`. -/
lemma hubbleConstant_mul_hubbleRadius (c : SpeedOfLight) {t : Time}
    (hH : hubbleConstant U.a t ≠ 0) :
    hubbleConstant U.a t * U.hubbleRadius c t = (c : ℝ) := by
  unfold hubbleRadius
  field_simp

/-- For `t` in the interval of the model with `H(t) ≠ 0`, the recession velocity `∂ₜ D` equals
  `c` exactly at the Hubble radius. -/
lemma deriv_properDistance_eq_iff {χ : ℝ} {c : SpeedOfLight} {t : Time} (ht : t ∈ U.I)
    (hH : hubbleConstant U.a t ≠ 0) :
    ∂ₜ (U.properDistance χ) t = (c : ℝ) ↔ U.properDistance χ t = U.hubbleRadius c t := by
  rw [U.deriv_properDistance ht, hubbleRadius, eq_div_iff hH]
  constructor <;> intro h <;> linarith [h]

/-!

## D. The transverse comoving distance

-/

/-- The transverse comoving distance `r(χ) = S(χ)` for the spatial geometry of an FLRW model. -/
noncomputable def transverseComovingDistance (χ : ℝ) : ℝ := U.geometry.S χ

/-- For a positive curvature parameter `K`, `r(χ) = (1 / √K) sin (√K χ)`. -/
lemma transverseComovingDistance_of_curvature_pos (hK : 0 < U.geometry.curvature) (χ : ℝ) :
    U.transverseComovingDistance χ
      = 1 / √U.geometry.curvature * Real.sin (√U.geometry.curvature * χ) := by
  unfold transverseComovingDistance
  generalize U.geometry = s at hK ⊢
  cases s with
  | Spherical k hk =>
    have hs : √(SpatialGeometry.Spherical k hk).curvature = -1 / k := by
      show √(1 / k ^ 2) = -1 / k
      rw [show (1 : ℝ) / k ^ 2 = (-1 / k) ^ 2 by ring]
      exact Real.sqrt_sq (div_nonneg_of_nonpos (by norm_num) hk.le)
    rw [hs]
    show k * Real.sin (χ / k) = 1 / (-1 / k) * Real.sin (-1 / k * χ)
    rw [show -1 / k * χ = -(χ / k) by ring, Real.sin_neg, one_div_div]
    ring
  | Flat => simp at hK
  | Saddle k hk => linarith [SpatialGeometry.curvature_saddle_neg k hk]

/-- For a zero curvature parameter, `r(χ) = χ`. -/
lemma transverseComovingDistance_of_curvature_eq_zero (hK : U.geometry.curvature = 0) (χ : ℝ) :
    U.transverseComovingDistance χ = χ := by
  unfold transverseComovingDistance
  generalize U.geometry = s at hK ⊢
  cases s with
  | Spherical k hk => exact absurd hK (SpatialGeometry.curvature_spherical_pos k hk).ne'
  | Flat => rfl
  | Saddle k hk => exact absurd hK (SpatialGeometry.curvature_saddle_neg k hk).ne

/-- For a negative curvature parameter `K`, `r(χ) = (1 / √(-K)) sinh (√(-K) χ)`. -/
lemma transverseComovingDistance_of_curvature_neg (hK : U.geometry.curvature < 0) (χ : ℝ) :
    U.transverseComovingDistance χ
      = 1 / √(-U.geometry.curvature) * Real.sinh (√(-U.geometry.curvature) * χ) := by
  unfold transverseComovingDistance
  generalize U.geometry = s at hK ⊢
  cases s with
  | Spherical k hk => linarith [SpatialGeometry.curvature_spherical_pos k hk]
  | Flat => simp at hK
  | Saddle k hk =>
    have hs : √(-(SpatialGeometry.Saddle k hk).curvature) = 1 / k := by
      show √(-(-1 / k ^ 2)) = 1 / k
      rw [show -(-1 / k ^ 2) = (1 / k) ^ 2 by ring]
      exact Real.sqrt_sq (one_div_pos.mpr hk).le
    rw [hs]
    show k * Real.sinh (χ / k) = 1 / (1 / k) * Real.sinh (1 / k * χ)
    rw [one_div_one_div, show 1 / k * χ = χ / k by ring]

/-!

## E. The horizons

-/

/-- The particle horizon at `t`, the integral of `c / a` over the times of the interval of the
  model before `t`. It is a Lebesgue integral, equal to `0` when the integrand is not
  integrable. -/
noncomputable def particleHorizon (c : SpeedOfLight) (t : Time) : ℝ :=
  (c : ℝ) * ∫ τ in {τ : ℝ | (⟨τ⟩ : Time) ∈ U.I ∧ τ < t.val}, 1 / U.a ⟨τ⟩

/-- The event horizon at `t`, the integral of `c / a` over the times of the interval of the
  model after `t`. It is a Lebesgue integral, equal to `0` when the integrand is not
  integrable. -/
noncomputable def eventHorizon (c : SpeedOfLight) (t : Time) : ℝ :=
  (c : ℝ) * ∫ τ in {τ : ℝ | (⟨τ⟩ : Time) ∈ U.I ∧ t.val < τ}, 1 / U.a ⟨τ⟩

/-- For the flat power-law model `a = (t / t₀) ^ n` with `n < 1`, the integral of `c / a` over
  the interval `(0, t)` of the model, for `t > 0`, is `c t₀^n t^(1 - n) / (1 - n)`. For
  `0 < n < 1` the time `t.val = 0` is the Big Bang and this is the particle horizon. For `n ≤ 0`
  it is not a Big Bang: at `n = 0` the model is Minkowski spacetime, where `t.val = 0` is only the
  edge of the time chart and the value `c t` is not a physical horizon. -/
lemma particleHorizon_powerLaw {t₀ : Time} {c : SpeedOfLight} (ht₀ : 0 < t₀.val) {n : ℝ}
    (hn : n < 1) {t : Time} (ht : 0 < t.val) :
    (powerLaw t₀ ht₀ n).particleHorizon c t
      = (c : ℝ) * t₀.val ^ n * t.val ^ (1 - n) / (1 - n) := by
  have hset : {τ : ℝ | (⟨τ⟩ : Time) ∈ (powerLaw t₀ ht₀ n).I ∧ τ < t.val}
      = Set.Ioo 0 t.val := rfl
  have hcongr : Set.EqOn (fun τ : ℝ => 1 / (powerLaw t₀ ht₀ n).a ⟨τ⟩)
      (fun τ : ℝ => t₀.val ^ n * τ ^ (-n)) (Set.uIcc 0 t.val) := by
    intro τ hτ
    rw [Set.uIcc_of_le ht.le] at hτ
    simp only [powerLaw]
    rw [Real.div_rpow hτ.1 ht₀.le, one_div, inv_div, Real.rpow_neg hτ.1, div_eq_mul_inv]
  rw [particleHorizon, hset, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    neg_add_eq_sub, Real.zero_rpow (sub_pos.mpr hn).ne', sub_zero]
  ring

/-- The particle horizon of the Einstein-de Sitter model at `t > 0` is `3 c t₀^(2/3) t^(1/3)`. -/
lemma particleHorizon_einsteinDeSitter {t₀ : Time} {c : SpeedOfLight} (ht₀ : 0 < t₀.val)
    {t : Time} (ht : 0 < t.val) :
    (einsteinDeSitter t₀ ht₀).particleHorizon c t
      = 3 * (c : ℝ) * t₀.val ^ (2 / 3 : ℝ) * t.val ^ (1 / 3 : ℝ) := by
  rw [einsteinDeSitter, particleHorizon_powerLaw ht₀ (by norm_num) ht,
    show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
  ring

/-- The particle horizon of the radiation-dominated model at `t > 0` is `2 c t₀^(1/2) t^(1/2)`. -/
lemma particleHorizon_radiationDominated {t₀ : Time} {c : SpeedOfLight} (ht₀ : 0 < t₀.val)
    {t : Time} (ht : 0 < t.val) :
    (radiationDominated t₀ ht₀).particleHorizon c t
      = 2 * (c : ℝ) * t₀.val ^ (1 / 2 : ℝ) * t.val ^ (1 / 2 : ℝ) := by
  rw [radiationDominated, particleHorizon_powerLaw ht₀ (by norm_num) ht,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  ring

/-- The event horizon of the expanding de Sitter model at `t` is `1 / (√(Λ/3) a(t))`. It is finite,
  because the scale factor grows so fast that `c / a` has a finite integral over all later times. -/
lemma eventHorizon_deSitter {a₀ Λ : ℝ} {c : SpeedOfLight} (ha₀ : 0 < a₀) (hΛ : 0 < Λ) (t : Time) :
    (deSitter a₀ 1 Λ c ha₀).eventHorizon c t
      = 1 / (√(Λ / 3) * (deSitter a₀ 1 Λ c ha₀).a t) := by
  have hs : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by positivity)
  have hc := c.val_pos
  have hH : -(1 * √(Λ / 3) * (c : ℝ)) < 0 := by
    rw [one_mul]
    exact neg_lt_zero.mpr (mul_pos hs hc)
  have hset : {τ : ℝ | (⟨τ⟩ : Time) ∈ (deSitter a₀ 1 Λ c ha₀).I ∧ t.val < τ}
      = Set.Ioi t.val := by
    ext τ
    exact and_iff_right trivial
  have hcongr : (fun τ : ℝ => 1 / (deSitter a₀ 1 Λ c ha₀).a ⟨τ⟩)
      = fun τ : ℝ => a₀⁻¹ * Real.exp (-(1 * √(Λ / 3) * (c : ℝ)) * τ) := by
    funext τ
    simp only [deSitter_a, deSitterScaleFactor]
    rw [neg_mul, Real.exp_neg, one_div, mul_inv]
  rw [eventHorizon, hset, hcongr, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hH]
  simp only [deSitter_a, deSitterScaleFactor]
  rw [neg_mul, Real.exp_neg]
  field_simp

/-- The event horizon of the expanding de Sitter model is at the same proper distance `1 / √(Λ/3)`
  at all times. -/
lemma properDistance_eventHorizon_deSitter {a₀ Λ : ℝ} {c : SpeedOfLight} (ha₀ : 0 < a₀)
    (hΛ : 0 < Λ) (t : Time) :
    (deSitter a₀ 1 Λ c ha₀).properDistance ((deSitter a₀ 1 Λ c ha₀).eventHorizon c t) t
      = 1 / √(Λ / 3) := by
  have hs : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by positivity)
  have ha := (deSitter a₀ 1 Λ c ha₀).a_ne_zero (Set.mem_univ t)
  rw [properDistance, eventHorizon_deSitter ha₀ hΛ]
  field_simp

/-- The proper distance of the event horizon of the expanding de Sitter model is the Hubble radius
  `c / H`. -/
lemma properDistance_eventHorizon_deSitter_eq_hubbleRadius {a₀ Λ : ℝ} {c : SpeedOfLight}
    (ha₀ : 0 < a₀) (hΛ : 0 < Λ) (t : Time) :
    (deSitter a₀ 1 Λ c ha₀).properDistance ((deSitter a₀ 1 Λ c ha₀).eventHorizon c t) t
      = (deSitter a₀ 1 Λ c ha₀).hubbleRadius c t := by
  have hs : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by positivity)
  have hc := c.val_pos
  rw [properDistance_eventHorizon_deSitter ha₀ hΛ, hubbleRadius, deSitter_a,
    hubbleConstant_deSitterScaleFactor ha₀.ne']
  field_simp

end Cosmology.FLRW

TODO "Define the lookback time `t₀ - t` and prove its model-independent expansion
  `t₀ - t = H₀⁻¹ [z - ½(2 + q₀) z² + …]` in powers of the redshift."

TODO "Define the luminosity distance `d_L = (1 + z) r(χ)` and the angular-diameter
  distance `d_A = r(χ) / (1 + z)`."

TODO "Prove Etherington's distance-duality relation `d_L = (1 + z)² d_A`."

TODO "Prove the low-redshift expansions of `χ`, `d_L` and `d_A` in powers of `z`
  in terms of the deceleration parameter `q₀`."
