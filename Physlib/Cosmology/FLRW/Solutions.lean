/-
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philippe Kevorkian, Jinzheng Li
-/
module

public import Physlib.Cosmology.FLRW.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!

# Exact solutions of the Friedmann equations

## i. Overview

This file collects the standard closed-form solutions of the Friedmann equations
(`FirstOrderFriedmann` and `SecondOrderFriedmann` of `Physlib.Cosmology.FLRW.Basic`) and
proves that they solve them: the spatially flat power-law solutions (radiation-dominated
and Einstein-de Sitter), the Milne model, the equilibrium relations of the Einstein static
universe and its instability, and the flat ΛCDM solution of dust with a cosmological constant.
The de Sitter solution is in `Physlib.Cosmology.FLRW.DeSitter`.
The vanishing of the curvature of the Milne model is still a TODO item: the curvature of the FLRW
metric is not available yet.

The flat power-law solutions are also given as FLRW models: `FLRW.powerLaw` in
`Physlib.Cosmology.FLRW.SpecificCases.PowerLaw`, `FLRW.radiationDominated` in
`Physlib.Cosmology.FLRW.SpecificCases.RadiationDominated` and `FLRW.einsteinDeSitter` in
`Physlib.Cosmology.FLRW.SpecificCases.EinsteinDeSitter`.

Each solution is a scale factor `a : Time → ℝ` given by an explicit function of the time
coordinate `t.val`. Its time derivative `∂ₜ a` is computed through the bridge
`deriv_comp_toRealCLE_of_hasDerivAt` from Mathlib's `HasDerivAt` on `ℝ`.

## ii. Key results

- `hubbleConstant_powerLaw`, `decelerationParameter_powerLaw`, `powerLaw_firstOrderFriedmann`,
  `powerLaw_secondOrderFriedmann`: the flat power-law solutions `a = (t / t₀) ^ n`, stated
  inline, have Hubble parameter `n / t` and deceleration parameter `(1 - n) / n`, and solve the
  flat (`k = 0`, `Λ = 0`) Friedmann equations with the density `ρ = 3 n² / (8 π G t²)` and the
  pressure `p = w ρ c²`, `1 + 3 w = 2 (1 - n) / n`, for `t > 0`.
- `radiationScaleFactor_firstOrderFriedmann`, `radiationScaleFactor_secondOrderFriedmann`:
  `a = (t / t₀) ^ (1/2)` solves the flat Friedmann equations with the density
  `ρ = 3 / (32 π G t²)` and the radiation pressure `p = ρ c² / 3`; `q = 1` and
  `H(t₀) = 1 / (2 t₀)`.
- `einsteinDeSitterScaleFactor_firstOrderFriedmann`,
  `einsteinDeSitterScaleFactor_secondOrderFriedmann`: `a = (t / t₀) ^ (2/3)` solves the flat
  Friedmann equations with the dust density `ρ = 1 / (6 π G t²)` and `p = 0`; `q = 1 / 2` and
  `H(t₀) = 2 / (3 t₀)`.

- `milneScaleFactor_firstOrderFriedmann`, `milneScaleFactor_secondOrderFriedmann`: the Milne
  scale factor `a = c t` solves the empty (`ρ = 0`, `p = 0`, `Λ = 0`) Friedmann equations with
  `k = -1`; `q = 0`. `FLRW.milne`, `FLRW.friedmannSolution_milne`: the Milne model on the
  interval `t > 0`, with the saddle geometry of curvature parameter `-1`, filled with the empty
  cosmic fluid solves the Friedmann equations.
- `einsteinStatic_density`, `einsteinStatic_curvature`: if `∂ₜ a = ∂ₜ ∂ₜ a = 0` at `t` and the
  Friedmann equations hold there with `p = 0`, then `ρ = Λ c² / (4 π G)` and
  `k c² / a² = 4 π G ρ`, so that `k > 0` when `ρ > 0` (`einsteinStatic_curvature_pos`).
- `einsteinStatic_unstable`: for dust with `ρ ∝ a⁻³`, `∂ₜ ∂ₜ a > 0` exactly when `a` is larger
  than its equilibrium value, so the Einstein static universe is unstable.

- `lambdaCDMScaleFactor`, `hubbleConstant_lambdaCDMScaleFactor`,
  `lambdaCDMScaleFactor_firstOrderFriedmann`: the flat ΛCDM scale factor
  `a(t) = A sinh^(2/3)((3/2) √(Λ/3) c t)` has Hubble parameter `H = √(Λ/3) c coth((3/2) √(Λ/3) c t)`
  and solves the flat first-order Friedmann equation with the cosmological constant `Λ > 0` and the
  dust density `ρ = Λ c² A³ / (8 π G a³)`, for `t > 0`.

In the power-law solutions `t₀ : Time` is the normalisation epoch (`a(t₀) = 1`) and the Big
Bang is at the origin `t.val = 0` of the time chart.

## iii. Table of contents

- A. The spatially flat power-law solutions
  - A.1. Derivatives of the power-law scale factor
  - A.2. The Hubble and deceleration parameters
  - A.3. The radiation-dominated solution
  - A.4. The Einstein-de Sitter solution
- B. The Milne solution
- C. The Einstein static universe
- D. The flat ΛCDM solution
  - D.1. The scale factor and its derivative
  - D.2. The Hubble parameter
  - D.3. The first-order Friedmann equation
- E. Remaining TODO items

## iv. References

* A. S. Eddington, On the Instability of Einstein's Spherical World, Monthly Notices of the Royal
  Astronomical Society 90 (1930) 668, https://doi.org/10.1093/mnras/90.7.668
  [ref: eddington_1930]
* D. Tong, Lectures on Cosmology, §1.3.3, eq. (1.61). [ref: tong_cosmology]

-/

@[expose] public section

namespace Cosmology.FLRW.FriedmannEquation

open Real Time

/-!

## A. The spatially flat power-law solutions

The radiation-dominated and Einstein-de Sitter solutions are both of the form
`a(t) = (t / t₀) ^ n`; the Hubble parameter is `n / t` and the deceleration parameter
`(1 - n) / n`. Their densities are imposed by the first-order Friedmann equation with `k = 0`
and `Λ = 0`: `ρ = 3 H² / (8 π G) = 3 n² / (8 π G t²)`. The general power-law solution is
stated inline, only the two named solutions get a definition.

Throughout, `t₀` is the normalisation epoch, `a(t₀) = 1`, the Big Bang sits at the origin
`t.val = 0` of the time chart (`Time` has no distinguished origin by itself), and the values
for `t.val ≤ 0` are junk (`Real.rpow` on a non-positive base); every statement therefore
assumes `0 < t.val`.

-/

/-!

### A.1. Derivatives of the power-law scale factor

-/

/-- `∂ₜ (t / t₀) ^ n = n / t₀ (t / t₀) ^ (n - 1)` away from `t.val = 0`. -/
lemma deriv_powerLaw {t₀ : Time} (ht₀ : t₀.val ≠ 0) (n : ℝ) {t : Time} (ht : t.val ≠ 0) :
    ∂ₜ (fun s : Time => (s.val / t₀.val) ^ n) t = n / t₀.val * (t.val / t₀.val) ^ (n - 1) := by
  have h : HasDerivAt (fun y : ℝ => (y / t₀.val) ^ n)
      (n / t₀.val * (t.val / t₀.val) ^ (n - 1)) t.val := by
    have h := ((hasDerivAt_id t.val).div_const t₀.val).rpow_const (p := n)
      (Or.inl (div_ne_zero ht ht₀))
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  exact deriv_eq_of_hasDerivAt h

/-- `∂ₜ ∂ₜ (t / t₀) ^ n = n (n - 1) / t₀² (t / t₀) ^ (n - 2)` for `0 < t.val`. The first
  derivative is only known away from `t.val = 0`, which is enough since `0 < t.val` is an open
  condition. -/
lemma deriv_deriv_powerLaw {t₀ : Time} (ht₀ : t₀.val ≠ 0) (n : ℝ) {t : Time}
    (ht : 0 < t.val) :
    ∂ₜ (∂ₜ (fun s : Time => (s.val / t₀.val) ^ n)) t =
      n / t₀.val * ((n - 1) / t₀.val * (t.val / t₀.val) ^ (n - 1 - 1)) := by
  apply deriv_eq_of_hasDerivAt
  have h₁ : HasDerivAt (fun y : ℝ => (y / t₀.val) ^ (n - 1))
      ((n - 1) / t₀.val * (t.val / t₀.val) ^ (n - 1 - 1)) t.val := by
    have h := ((hasDerivAt_id t.val).div_const t₀.val).rpow_const (p := n - 1)
      (Or.inl (div_ne_zero ht.ne' ht₀))
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have h := h₁.const_mul (n / t₀.val)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds ht.ne'] with τ hτ
  exact deriv_powerLaw ht₀ n (t := ⟨τ⟩) hτ

/-!

### A.2. The Hubble and deceleration parameters

-/

/-- The Hubble parameter of the power-law solution is `n / t` for `0 < t.val`. -/
lemma hubbleConstant_powerLaw {t₀ : Time} (ht₀ : 0 < t₀.val) (n : ℝ) {t : Time}
    (ht : 0 < t.val) :
    hubbleConstant (fun s : Time => (s.val / t₀.val) ^ n) t = n / t.val := by
  unfold hubbleConstant
  rw [deriv_powerLaw ht₀.ne' n ht.ne', Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ n ≠ 0 := (Real.rpow_pos_of_pos (div_pos ht ht₀) n).ne'
  field_simp

/-- The deceleration parameter of the power-law solution is `(1 - n) / n` for `0 < t.val`,
  `n ≠ 0`. -/
lemma decelerationParameter_powerLaw {t₀ : Time} {n : ℝ} (ht₀ : 0 < t₀.val) (hn : n ≠ 0)
    {t : Time} (ht : 0 < t.val) :
    decelerationParameter (fun s : Time => (s.val / t₀.val) ^ n) t = (1 - n) / n := by
  unfold decelerationParameter
  rw [deriv_deriv_powerLaw ht₀.ne' n ht, deriv_powerLaw ht₀.ne' n ht.ne',
    Real.rpow_sub_one (div_pos ht ht₀).ne', Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ n ≠ 0 := (Real.rpow_pos_of_pos (div_pos ht ht₀) n).ne'
  field_simp
  ring

/-- The flat power-law solution solves the first-order Friedmann equation with `k = 0`,
  `Λ = 0` and the density `ρ = 3 n² / (8 π G t²)` that it imposes, for `0 < t.val`. -/
lemma powerLaw_firstOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight} (ht₀ : 0 < t₀.val)
    (hG : 0 < G) (n : ℝ) {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (fun s : Time => (s.val / t₀.val) ^ n)
      (fun s => 3 * n ^ 2 / (8 * π * G * s.val ^ 2)) 0 0 G c t := by
  unfold FirstOrderFriedmann
  have hH := hubbleConstant_powerLaw ht₀ n ht
  unfold hubbleConstant at hH
  rw [hH]
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The second-order Friedmann equation for the flat power-law solution with the pressure
  `p = w ρ c²`, where `1 + 3 w = 2 (1 - n) / n`, for `0 < t.val`. -/
lemma powerLaw_secondOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight} {n w : ℝ}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) (hn : n ≠ 0) (hw : 1 + 3 * w = 2 * (1 - n) / n) {t : Time}
    (ht : 0 < t.val) :
    SecondOrderFriedmann (fun s : Time => (s.val / t₀.val) ^ n)
      (fun s => 3 * n ^ 2 / (8 * π * G * s.val ^ 2))
      (fun s => w * (3 * n ^ 2 / (8 * π * G * s.val ^ 2)) * (c : ℝ) ^ 2) 0 G c t := by
  have hc : 0 < (c : ℝ) := c.val_pos
  unfold SecondOrderFriedmann
  rw [deriv_deriv_powerLaw ht₀.ne' n ht, Real.rpow_sub_one (div_pos ht ht₀).ne',
    Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ n ≠ 0 := (Real.rpow_pos_of_pos (div_pos ht ht₀) n).ne'
  have hπ := Real.pi_pos
  rw [show w = (2 * (1 - n) / n - 1) / 3 by linarith]
  field_simp
  ring

/-!

### A.3. The radiation-dominated solution

-/

/-- The radiation-dominated scale factor `a(t) = (t / t₀) ^ (1/2)`, normalised by `a(t₀) = 1`.
  The Big Bang is at the origin `t.val = 0` of the time chart; the values for `t.val ≤ 0` are
  junk. -/
noncomputable def radiationScaleFactor (t₀ : Time) : Time → ℝ :=
  fun t => (t.val / t₀.val) ^ (1 / 2 : ℝ)

/-- The radiation-dominated solution solves the first-order Friedmann equation with `k = 0`,
  `Λ = 0` and the density `ρ = 3 / (32 π G t²)`, for `0 < t.val`. -/
lemma radiationScaleFactor_firstOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (radiationScaleFactor t₀) (fun s => 3 / (32 * π * G * s.val ^ 2))
      0 0 G c t := by
  unfold FirstOrderFriedmann radiationScaleFactor
  have hH := hubbleConstant_powerLaw ht₀ (1 / 2) ht
  unfold hubbleConstant at hH
  rw [hH]
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The radiation-dominated solution solves the second-order Friedmann equation with the
  density `ρ = 3 / (32 π G t²)`, the pressure `p = ρ c² / 3` and `Λ = 0`, for `0 < t.val`. -/
lemma radiationScaleFactor_secondOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    SecondOrderFriedmann (radiationScaleFactor t₀) (fun s => 3 / (32 * π * G * s.val ^ 2))
      (fun s => 3 / (32 * π * G * s.val ^ 2) * (c : ℝ) ^ 2 / 3) 0 G c t := by
  have hc : 0 < (c : ℝ) := c.val_pos
  unfold SecondOrderFriedmann radiationScaleFactor
  rw [deriv_deriv_powerLaw ht₀.ne' (1 / 2) ht, Real.rpow_sub_one (div_pos ht ht₀).ne',
    Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos ht ht₀) _).ne'
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The deceleration parameter of the radiation-dominated solution is `q = 1`. -/
lemma decelerationParameter_radiationScaleFactor {t₀ : Time} (ht₀ : 0 < t₀.val) {t : Time}
    (ht : 0 < t.val) :
    decelerationParameter (radiationScaleFactor t₀) t = 1 := by
  unfold radiationScaleFactor
  rw [decelerationParameter_powerLaw ht₀ (by norm_num) ht]
  norm_num

/-- `H(t₀) = 1 / (2 t₀)` for the radiation-dominated solution, that is `t₀ = 1 / (2 H₀)`. -/
lemma hubbleConstant_radiationScaleFactor_t₀ {t₀ : Time} (ht₀ : 0 < t₀.val) :
    hubbleConstant (radiationScaleFactor t₀) t₀ = 1 / (2 * t₀.val) := by
  unfold radiationScaleFactor
  rw [hubbleConstant_powerLaw ht₀ _ ht₀]
  ring

/-!

### A.4. The Einstein-de Sitter solution

-/

/-- The Einstein-de Sitter (flat, dust) scale factor `a(t) = (t / t₀) ^ (2/3)`, normalised by
  `a(t₀) = 1`. The Big Bang is at the origin `t.val = 0` of the time chart; the values for
  `t.val ≤ 0` are junk. -/
noncomputable def einsteinDeSitterScaleFactor (t₀ : Time) : Time → ℝ :=
  fun t => (t.val / t₀.val) ^ (2 / 3 : ℝ)

/-- The Einstein-de Sitter solution solves the first-order Friedmann equation with `k = 0`,
  `Λ = 0` and the dust density `ρ = 1 / (6 π G t²)`, for `0 < t.val`. -/
lemma einsteinDeSitterScaleFactor_firstOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (einsteinDeSitterScaleFactor t₀) (fun s => 1 / (6 * π * G * s.val ^ 2))
      0 0 G c t := by
  unfold FirstOrderFriedmann einsteinDeSitterScaleFactor
  have hH := hubbleConstant_powerLaw ht₀ (2 / 3) ht
  unfold hubbleConstant at hH
  rw [hH]
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The Einstein-de Sitter solution solves the second-order Friedmann equation with the dust
  density `ρ = 1 / (6 π G t²)`, `p = 0` and `Λ = 0`, for `0 < t.val`. -/
lemma einsteinDeSitterScaleFactor_secondOrderFriedmann {t₀ : Time} {G : ℝ} {c : SpeedOfLight}
    (ht₀ : 0 < t₀.val) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    SecondOrderFriedmann (einsteinDeSitterScaleFactor t₀) (fun s => 1 / (6 * π * G * s.val ^ 2))
      (fun _ => 0) 0 G c t := by
  have hc : 0 < (c : ℝ) := c.val_pos
  unfold SecondOrderFriedmann einsteinDeSitterScaleFactor
  rw [deriv_deriv_powerLaw ht₀.ne' (2 / 3) ht, Real.rpow_sub_one (div_pos ht ht₀).ne',
    Real.rpow_sub_one (div_pos ht ht₀).ne']
  have hx : (t.val / t₀.val) ^ (2 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos ht ht₀) _).ne'
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The deceleration parameter of the Einstein-de Sitter solution is `q = 1 / 2`. -/
lemma decelerationParameter_einsteinDeSitterScaleFactor {t₀ : Time} (ht₀ : 0 < t₀.val)
    {t : Time} (ht : 0 < t.val) :
    decelerationParameter (einsteinDeSitterScaleFactor t₀) t = 1 / 2 := by
  unfold einsteinDeSitterScaleFactor
  rw [decelerationParameter_powerLaw ht₀ (by norm_num) ht]
  norm_num

/-- `H(t₀) = 2 / (3 t₀)` for the Einstein-de Sitter solution, that is `t₀ = 2 / (3 H₀)`. -/
lemma hubbleConstant_einsteinDeSitterScaleFactor_t₀ {t₀ : Time} (ht₀ : 0 < t₀.val) :
    hubbleConstant (einsteinDeSitterScaleFactor t₀) t₀ = 2 / (3 * t₀.val) := by
  unfold einsteinDeSitterScaleFactor
  rw [hubbleConstant_powerLaw ht₀ _ ht₀]
  ring

/-!

## B. The Milne solution

The Milne universe is the empty (`ρ = 0`, `p = 0`, `Λ = 0`) solution with `k = -1` and
`a(t) = c t` for `t > 0`. That it is Minkowski space in expanding coordinates (vanishing
curvature) is not stated here: the FLRW metric is not yet an object of Physlib.

-/

/-- The Milne scale factor `a(t) = c t`. The Big Bang is at the origin `t.val = 0` of the time
  chart; the values for `t.val ≤ 0` are not part of the model. -/
noncomputable def milneScaleFactor (c : SpeedOfLight) : Time → ℝ :=
  fun t => (c : ℝ) * t.val

lemma deriv_milneScaleFactor (c : SpeedOfLight) : ∂ₜ (milneScaleFactor c) = fun _ => (c : ℝ) := by
  funext t
  exact deriv_eq_of_hasDerivAt
    (((hasDerivAt_id t.val).const_mul (c : ℝ)).congr_deriv (mul_one (c : ℝ)))

lemma deriv_deriv_milneScaleFactor (c : SpeedOfLight) :
    ∂ₜ (∂ₜ (milneScaleFactor c)) = fun _ => 0 := by
  rw [deriv_milneScaleFactor]
  funext t
  exact deriv_eq_of_hasDerivAt (f := fun _ => (c : ℝ)) (hasDerivAt_const t.val (c : ℝ))

/-- The Milne solution solves the first-order Friedmann equation with `ρ = 0`, `k = -1` and
  `Λ = 0`, for `t > 0`. -/
lemma milneScaleFactor_firstOrderFriedmann {G : ℝ} {c : SpeedOfLight} {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (milneScaleFactor c) (fun _ => 0) (-1) 0 G c t := by
  have hc : 0 < (c : ℝ) := c.val_pos
  unfold FirstOrderFriedmann
  rw [deriv_milneScaleFactor]
  simp only [milneScaleFactor]
  field_simp
  ring

/-- The Milne solution solves the second-order Friedmann equation with `ρ = 0`, `p = 0` and
  `Λ = 0`. -/
lemma milneScaleFactor_secondOrderFriedmann {G : ℝ} {c : SpeedOfLight} (t : Time) :
    SecondOrderFriedmann (milneScaleFactor c) (fun _ => 0) (fun _ => 0) 0 G c t := by
  unfold SecondOrderFriedmann
  rw [deriv_deriv_milneScaleFactor]
  simp

/-- The deceleration parameter of the Milne solution is `q = 0`. -/
lemma decelerationParameter_milneScaleFactor (c : SpeedOfLight) (t : Time) :
    decelerationParameter (milneScaleFactor c) t = 0 := by
  unfold decelerationParameter
  rw [deriv_deriv_milneScaleFactor, deriv_milneScaleFactor]
  simp

/-- The Milne model, defined on the interval `I = {t | 0 < t.val}` after the Big Bang at
  `t.val = 0`: the FLRW model with the scale factor `milneScaleFactor c` and the saddle
  geometry `Saddle 1` of curvature parameter `-1`. -/
noncomputable def _root_.Cosmology.FLRW.milne (c : SpeedOfLight) : FLRW where
  I := {t | 0 < t.val}
  isOpen_I := isOpen_lt continuous_const Time.val_differentiable.continuous
  ordConnected_I := ⟨fun x hx _ _ z hz =>
    lt_of_lt_of_le (show 0 < x.val from hx) ((Time.le_def x z).mp hz.1)⟩
  a := milneScaleFactor c
  a_pos _ ht := mul_pos c.val_pos ht
  differentiableOn_a := by
    unfold milneScaleFactor
    fun_prop
  differentiableOn_deriv_a := by
    rw [deriv_milneScaleFactor]
    fun_prop
  geometry := .Saddle 1 one_pos

/-- The Milne model filled with the empty cosmic fluid solves the Friedmann equations with
  `Λ = 0` on its interval `t > 0`. -/
lemma _root_.Cosmology.FLRW.friedmannSolution_milne (G : ℝ) (c : SpeedOfLight) :
    (FLRW.milne c).FriedmannSolution CosmicFluid.empty 0 G c := by
  have h : (SpatialGeometry.Saddle 1 one_pos).curvature = -1 := by
    simp [SpatialGeometry.curvature]
  refine ⟨fun t ht => ?_, fun t _ => milneScaleFactor_secondOrderFriedmann t⟩
  show FirstOrderFriedmann (milneScaleFactor c) (fun _ => 0)
    (SpatialGeometry.Saddle 1 one_pos).curvature 0 G c t
  rw [h]
  exact milneScaleFactor_firstOrderFriedmann ht

/-!

## C. The Einstein static universe

At an instant where `∂ₜ a = ∂ₜ ∂ₜ a = 0`, the two Friedmann equations with dust (`p = 0`)
force the density `ρ = Λ c² / (4 π G)` (twice the density `Λ c² / (8 π G)` that the
cosmological constant carries as a `w = -1` fluid, a matter-content statement that belongs to
`Physlib.Cosmology.FLRW.MatterContent`) and `k c² / a² = 4 π G ρ`, hence a positive curvature
parameter when `ρ > 0`. The equilibrium is unstable: with `ρ ∝ a⁻³`,
`∂ₜ ∂ₜ a = (Λ c² / 3) (a³ - a₀³) / a²`, so `a` accelerates away from its equilibrium value `a₀`.

-/

/-- In the Einstein static universe the dust density is `ρ = Λ c² / (4 π G)`. -/
lemma einsteinStatic_density {a ρ : Time → ℝ} {Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (hG : 0 < G) (h2 : ∂ₜ (∂ₜ a) t = 0) (hF2 : SecondOrderFriedmann a ρ (fun _ => 0) Λ G c t) :
    ρ t = Λ * (c : ℝ) ^ 2 / (4 * π * G) := by
  unfold SecondOrderFriedmann at hF2
  rw [h2, zero_div] at hF2
  simp only [mul_zero, zero_div, add_zero] at hF2
  have hπ := Real.pi_pos
  field_simp
  linarith

/-- In the Einstein static universe `k c² / a² = 4 π G ρ`. -/
lemma einsteinStatic_curvature {a ρ : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (h1 : ∂ₜ a t = 0) (h2 : ∂ₜ (∂ₜ a) t = 0) (hF1 : FirstOrderFriedmann a ρ k Λ G c t)
    (hF2 : SecondOrderFriedmann a ρ (fun _ => 0) Λ G c t) :
    k * (c : ℝ) ^ 2 / (a t) ^ 2 = 4 * π * G * ρ t := by
  unfold FirstOrderFriedmann at hF1
  unfold SecondOrderFriedmann at hF2
  rw [h1, zero_div] at hF1
  rw [h2, zero_div] at hF2
  simp only [mul_zero, zero_div, add_zero] at hF1 hF2
  linarith

/-- In the Einstein static universe with positive density, the curvature parameter is
  positive. -/
lemma einsteinStatic_curvature_pos {a ρ : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (hG : 0 < G) (ha : a t ≠ 0) (hρ : 0 < ρ t) (h1 : ∂ₜ a t = 0) (h2 : ∂ₜ (∂ₜ a) t = 0)
    (hF1 : FirstOrderFriedmann a ρ k Λ G c t)
    (hF2 : SecondOrderFriedmann a ρ (fun _ => 0) Λ G c t) :
    0 < k := by
  have hc : 0 < (c : ℝ) := c.val_pos
  have h := einsteinStatic_curvature h1 h2 hF1 hF2
  have hpos : 0 < k * (c : ℝ) ^ 2 / (a t) ^ 2 := by
    rw [h]
    positivity
  have ha2 : 0 < (a t) ^ 2 := by positivity
  have hc2 : 0 < (c : ℝ) ^ 2 := by positivity
  rw [div_pos_iff_of_pos_right ha2] at hpos
  exact (mul_pos_iff_of_pos_right hc2).mp hpos

/-- The Einstein static universe is unstable: take dust, diluting as `ρ ∝ a⁻³`, with
  `∂ₜ ∂ₜ a = 0` at `t₀`. Then at any instant `∂ₜ ∂ₜ a` has the sign of `a - a(t₀)`: a universe
  slightly larger than the static one accelerates outwards, and one slightly smaller decelerates
  inwards. -/
lemma einsteinStatic_unstable {a ρ : Time → ℝ} {Λ G : ℝ} {c : SpeedOfLight} {t₀ t : Time}
    (hG : 0 < G) (hρ : 0 < ρ t₀) (ha₀ : 0 < a t₀) (ha : 0 < a t)
    (h2 : ∂ₜ (∂ₜ a) t₀ = 0) (hF2₀ : SecondOrderFriedmann a ρ (fun _ => 0) Λ G c t₀)
    (hF2 : SecondOrderFriedmann a ρ (fun _ => 0) Λ G c t)
    (hdust : ρ t = ρ t₀ * (a t₀ / a t) ^ 3) :
    0 < ∂ₜ (∂ₜ a) t ↔ a t₀ < a t := by
  have hE := einsteinStatic_density hG h2 hF2₀
  have hΛ : 0 < Λ * (c : ℝ) ^ 2 := by
    have hπ := Real.pi_pos
    rw [hE] at hρ
    exact (div_pos_iff_of_pos_right (by positivity)).mp hρ
  have key : ∂ₜ (∂ₜ a) t = Λ * (c : ℝ) ^ 2 / 3 * (a t ^ 3 - a t₀ ^ 3) / a t ^ 2 := by
    unfold SecondOrderFriedmann at hF2
    simp only [mul_zero, zero_div, add_zero] at hF2
    rw [div_eq_iff ha.ne'] at hF2
    rw [hF2, hdust, hE]
    field_simp
    ring
  rw [key, div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by positivity),
    sub_pos]
  exact pow_lt_pow_iff_left₀ ha₀.le ha.le (by norm_num)

/-!

## D. The flat ΛCDM solution

A spatially flat universe of dust (`ρ ∝ a⁻³`) and a positive cosmological constant `Λ` has the
exact scale factor `a(t) = A sinh^(2/3)((3/2) √(Λ/3) c t)`. At early times it reduces to the
Einstein-de Sitter solution `a ∝ t^(2/3)`, and at late times it approaches the de Sitter solution
`a ∝ exp(√(Λ/3) c t)`. The amplitude `A` fixes the dust density through
`ρ a³ = Λ c² A³ / (8 π G)`.

-/

/-!

### D.1. The scale factor and its derivative

-/

/-- The flat ΛCDM scale factor `a(t) = A sinh^(2/3)((3/2) √(Λ/3) c t)` of a spatially flat universe
  of dust and a cosmological constant `Λ`. The Big Bang is at the origin `t.val = 0` of the time
  chart; the values for `t.val ≤ 0` are junk. -/
noncomputable def lambdaCDMScaleFactor (A Λ : ℝ) (c : SpeedOfLight) : Time → ℝ :=
  fun t => A * Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ (2 / 3 : ℝ)

/-- `∂ₜ a = A √(Λ/3) c cosh θ sinh^(-1/3) θ` with `θ = (3/2) √(Λ/3) c t`, for `0 < t.val`. -/
lemma deriv_lambdaCDMScaleFactor {A Λ : ℝ} {c : SpeedOfLight} (hΛ : 0 < Λ) {t : Time}
    (ht : 0 < t.val) :
    ∂ₜ (lambdaCDMScaleFactor A Λ c) t =
      A * (√(Λ / 3) * c) * Real.cosh (3 / 2 * (√(Λ / 3) * c) * t.val) *
        Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ (-1 / 3 : ℝ) := by
  have hθ : 0 < 3 / 2 * (√(Λ / 3) * c) * t.val := by
    have := c.val_pos
    have : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by linarith)
    positivity
  apply deriv_eq_of_hasDerivAt
  have h := ((((hasDerivAt_id t.val).const_mul (3 / 2 * (√(Λ / 3) * c))).sinh).rpow_const
    (p := 2 / 3) (Or.inl (Real.sinh_pos_iff.mpr hθ).ne')).const_mul A
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one]
  norm_num
  ring

/-!

### D.2. The Hubble parameter

-/

/-- The Hubble parameter of the flat ΛCDM solution is `H = √(Λ/3) c coth θ` with
  `θ = (3/2) √(Λ/3) c t`, for `0 < t.val`. -/
lemma hubbleConstant_lambdaCDMScaleFactor {A Λ : ℝ} {c : SpeedOfLight} (hA : A ≠ 0)
    (hΛ : 0 < Λ) {t : Time} (ht : 0 < t.val) :
    hubbleConstant (lambdaCDMScaleFactor A Λ c) t =
      √(Λ / 3) * c * Real.cosh (3 / 2 * (√(Λ / 3) * c) * t.val) /
        Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) := by
  have hθ : 0 < 3 / 2 * (√(Λ / 3) * c) * t.val := by
    have := c.val_pos
    have : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hs := Real.sinh_pos_iff.mpr hθ
  unfold hubbleConstant
  rw [deriv_lambdaCDMScaleFactor hΛ ht, lambdaCDMScaleFactor,
    show (2 / 3 : ℝ) = -1 / 3 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one]
  have hx : Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ (-1 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hs _).ne'
  generalize Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ (-1 / 3 : ℝ) = x at hx ⊢
  generalize Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) = y at hs ⊢
  field_simp

/-!

### D.3. The first-order Friedmann equation

-/

/-- The flat ΛCDM solution solves the first-order Friedmann equation with `k = 0`, a cosmological
  constant `Λ > 0` and the dust density `ρ = Λ c² A³ / (8 π G a³)`, for `0 < t.val`. -/
lemma lambdaCDMScaleFactor_firstOrderFriedmann {A Λ G : ℝ} {c : SpeedOfLight} (hA : A ≠ 0)
    (hΛ : 0 < Λ) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (lambdaCDMScaleFactor A Λ c)
      (fun s => Λ * (c : ℝ) ^ 2 * A ^ 3 / (8 * π * G * lambdaCDMScaleFactor A Λ c s ^ 3))
      0 Λ G c t := by
  have hθ : 0 < 3 / 2 * (√(Λ / 3) * c) * t.val := by
    have := c.val_pos
    have : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hs := Real.sinh_pos_iff.mpr hθ
  have hH := hubbleConstant_lambdaCDMScaleFactor (c := c) hA hΛ ht
  unfold hubbleConstant at hH
  unfold FirstOrderFriedmann
  rw [hH]
  have ha3 : lambdaCDMScaleFactor A Λ c t ^ 3 =
      A ^ 3 * Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ 2 := by
    rw [lambdaCDMScaleFactor, mul_pow, ← Real.rpow_mul_natCast hs.le]
    norm_num
  beta_reduce
  rw [ha3]
  have hω : √(Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by linarith)
  generalize 3 / 2 * (√(Λ / 3) * c) * t.val = θ at hs ⊢
  rw [div_pow, mul_pow, mul_pow, hω, Real.cosh_sq θ]
  have hπ := Real.pi_pos
  field_simp
  ring

/-!

## E. Remaining TODO items

-/

TODO "Prove that the Milne solution `milneScaleFactor` (empty universe, `K < 0`) has
  vanishing scalar curvature, i.e. it is Minkowski space in expanding coordinates."

end Cosmology.FLRW.FriedmannEquation
