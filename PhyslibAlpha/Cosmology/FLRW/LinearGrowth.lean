/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.Cosmology.FLRW.Solutions
public import Physlib.Cosmology.FLRW.MatterContent
/-!

# Linear growth of matter perturbations

## i. Overview

Let `ρ` be the mean density of pressureless matter in an FLRW universe and `δ = δρ / ρ` the
density contrast, the fractional overdensity relative to that mean. On scales much smaller than
the Hubble radius `c / H`, where Newtonian gravity applies, a small `δ` obeys the linear growth
equation `δ̈ + 2 H δ̇ = 4 π G ρ δ`. The term `2 H δ̇` is the Hubble drag: the expansion slows the
collapse of an overdensity.

In the Einstein-de Sitter universe, `a ∝ t^(2/3)`, `H = 2 / (3 t)` and `4 π G ρ = 2 / (3 t²)`.
A power law `δ ∝ t^n` then solves the growth equation exactly when `n = 2/3` or `n = -1`. The
first is the growing mode `δ ∝ a`, the second the decaying mode `δ ∝ t⁻¹`. So in a
matter-dominated universe perturbations grow only as a power of the scale factor, not
exponentially, and at late times only the growing mode survives.

## ii. Key results

- `GrowthEquation`: the linear growth equation `δ̈ + 2 H δ̇ = 4 π G ρ δ`.
- `growthEquation_einsteinDeSitter_powerLaw_iff`: in the Einstein-de Sitter universe,
  `δ ∝ t^n` solves the growth equation if and only if `n = 2/3` or `n = -1`.
- `growthEquation_einsteinDeSitter_growingMode`: the growing mode `δ ∝ a`.
- `growthEquation_einsteinDeSitter_decayingMode`: the decaying mode `δ ∝ t⁻¹`.
- `deriv_hubbleConstant_of_friedmannSolution`: `Ḣ = -4 π G (ρ + p / c²) + k c² / a²`.
- `growthEquation_hubbleConstant`: with dust and a cosmological constant, the Hubble parameter
  `H` solves the growth equation; in the matter era it is the decaying mode.
- `MeszarosEquation`, `meszarosEquation_growingMode`: in a universe of matter and radiation, the
  matter density contrast as a function of `y = a / a_eq` has the growing mode `δ ∝ 1 + 3y/2`.

## iii. Table of contents

- A. The linear growth equation
- B. Growth in the Einstein-de Sitter universe
- C. Growth through matter-radiation equality: the Mészáros equation
- D. The decaying mode with dust and a cosmological constant

## iv. References

* D. Tong, Lectures on Cosmology, Section 3.1.4, pages 141-142,
  https://davidtong.org/pdfs/teaching/cosmology/cosmo3.pdf#page=14 [ref: tong_cosmology]
* P. Mészáros, The behaviour of point masses in an expanding cosmological substratum,
  Astronomy and Astrophysics 37 (1974) 225. [ref: meszaros_1974]

-/

@[expose] public section

namespace Cosmology.FLRW.LinearGrowth

open Real Time FriedmannEquation

/-!

## A. The linear growth equation

-/

/-- The linear growth equation `δ̈ + 2 H δ̇ = 4 π G ρ δ` at time `t` for the density contrast `δ`
  of pressureless matter with mean density `ρ`, in an FLRW universe with scale factor `a`. Like
  `FirstOrderFriedmann`, it takes the scale factor and density as plain functions of time. -/
def GrowthEquation (a δ ρ : Time → ℝ) (G : ℝ) (t : Time) : Prop :=
  ∂ₜ (∂ₜ δ) t + 2 * hubbleConstant a t * ∂ₜ δ t = 4 * π * G * ρ t * δ t

/-!

## B. Growth in the Einstein-de Sitter universe

-/

/-- In a matter-dominated (Einstein-de Sitter) universe, a density contrast growing as a power of
  cosmic time, `δ = (t / t₀)^n`, solves the growth equation at `t > 0` only for the exponents of
  the growing mode `n = 2/3` and the decaying mode `n = -1`. Here `ρ = 1 / (6 π G t²)` is the
  Einstein-de Sitter dust density, as in
  `einsteinDeSitterScaleFactor_firstOrderFriedmann`. -/
lemma growthEquation_einsteinDeSitter_powerLaw_iff {t₀ : Time} {G n : ℝ} (ht₀ : 0 < t₀.val)
    (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    GrowthEquation (einsteinDeSitterScaleFactor t₀) (fun s => (s.val / t₀.val) ^ n)
      (fun s => 1 / (6 * π * G * s.val ^ 2)) G t ↔ n = 2 / 3 ∨ n = -1 := by
  have hx := div_pos ht ht₀
  unfold GrowthEquation einsteinDeSitterScaleFactor
  rw [deriv_deriv_powerLaw ht₀.ne' n ht, deriv_powerLaw ht₀.ne' n ht.ne',
    hubbleConstant_powerLaw ht₀ _ ht, Real.rpow_sub_one hx.ne', Real.rpow_sub_one hx.ne']
  beta_reduce
  have hX : 0 < (t.val / t₀.val) ^ n := rpow_pos_of_pos hx n
  have hπ := pi_pos
  rw [← sub_eq_zero]
  convert_to (t.val / t₀.val) ^ n / t.val ^ 2 * ((n - 2 / 3) * (n + 1)) = 0 ↔ _ using 2
  · field_simp
    ring
  rw [mul_eq_zero, or_iff_right (by positivity), mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- The growing mode: in the Einstein-de Sitter universe the density contrast `δ ∝ a` solves the
  growth equation, so perturbations grow in step with the scale factor. -/
lemma growthEquation_einsteinDeSitter_growingMode {t₀ : Time} {G : ℝ} (ht₀ : 0 < t₀.val)
    (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    GrowthEquation (einsteinDeSitterScaleFactor t₀) (einsteinDeSitterScaleFactor t₀)
      (fun s => 1 / (6 * π * G * s.val ^ 2)) G t :=
  (growthEquation_einsteinDeSitter_powerLaw_iff ht₀ hG ht).mpr (Or.inl rfl)

/-- The decaying mode: in the Einstein-de Sitter universe the density contrast `δ ∝ t⁻¹` solves
  the growth equation. -/
lemma growthEquation_einsteinDeSitter_decayingMode {t₀ : Time} {G : ℝ} (ht₀ : 0 < t₀.val)
    (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    GrowthEquation (einsteinDeSitterScaleFactor t₀) (fun s => (s.val / t₀.val) ^ (-1 : ℝ))
      (fun s => 1 / (6 * π * G * s.val ^ 2)) G t :=
  (growthEquation_einsteinDeSitter_powerLaw_iff ht₀ hG ht).mpr (Or.inr rfl)

/-!

## C. Growth through matter-radiation equality: the Mészáros equation

In a flat universe of matter and radiation, take as variable the scale factor in units of its
value at matter-radiation equality, `y = a / a_eq`. Well inside the horizon the radiation is
smooth, and the matter density contrast obeys the Mészáros equation
`δ'' + (2 + 3y) / (2y (1 + y)) δ' - 3 / (2y (1 + y)) δ = 0`, where `'` is `d / dy`.
Its growing mode is `δ ∝ 1 + 3y/2`: deep in the radiation era (`y ≪ 1`) the density contrast
barely grows, and between `y = 0` and equality it grows only by a factor `5/2`. This is the
Mészáros effect. Well after equality (`y ≫ 1`), `δ ∝ y ∝ a` as in the Einstein-de Sitter
universe.

Here the Mészáros equation is stated directly in the variable `y`. Its derivation from
`GrowthEquation`, by changing variable from `t` to `y` using the Friedmann equation for matter and
radiation, is not yet formalized.

-/

/-- The Mészáros equation `δ'' + (2 + 3y) / (2y (1 + y)) δ' - 3 / (2y (1 + y)) δ = 0` at
  `y = a / a_eq` for the matter density contrast `δ` as a function of `y`. -/
def MeszarosEquation (δ : ℝ → ℝ) (y : ℝ) : Prop :=
  deriv (deriv δ) y + (2 + 3 * y) / (2 * y * (1 + y)) * deriv δ y
    - 3 / (2 * y * (1 + y)) * δ y = 0

/-- The growing mode `δ = 1 + 3y/2` solves the Mészáros equation for `y > 0`. -/
lemma meszarosEquation_growingMode {y : ℝ} (hy : 0 < y) :
    MeszarosEquation (fun y => 1 + 3 * y / 2) y := by
  have hd : deriv (fun y : ℝ => 1 + 3 * y / 2) = fun _ => 3 / 2 := by
    funext x
    exact ((hasDerivAt_id x).const_mul 3 |>.div_const 2 |>.const_add 1).deriv.trans (by ring)
  unfold MeszarosEquation
  rw [hd, _root_.deriv_const]
  beta_reduce
  field_simp
  ring

/-!

## D. The decaying mode with dust and a cosmological constant

For any solution of the Friedmann equations, `Ḣ = -4 π G (ρ + p / c²) + k c² / a²`. For an
FLRW universe filled with dust and a cosmological constant, of any spatial curvature,
differentiating once more and using the continuity equation `ρ̇ = -3 H ρ` of dust shows that the
Hubble parameter `H` itself solves the linear growth equation. In an expanding universe with
`k ≤ 0`, `H` decreases, and during matter domination it is the decaying mode `H ∝ t⁻¹` of the
Einstein-de Sitter universe. A second solution follows by reduction of order (section E).

-/

/-- For an FLRW model that solves the Friedmann equations,
  `Ḣ = -4 π G (ρ + p / c²) + k c² / a²` on the interval of the model, with `k` the curvature
  parameter. -/
lemma deriv_hubbleConstant_of_friedmannSolution {U : FLRW} {F : CosmicFluid} {Λ G : ℝ}
    {c : SpeedOfLight} (h : U.FriedmannSolution F Λ G c) {t : Time} (ht : t ∈ U.I) :
    ∂ₜ (hubbleConstant U.a) t = -(4 * π * G * (F.ρ t + F.p t / (c : ℝ) ^ 2)) +
      U.geometry.curvature * (c : ℝ) ^ 2 / U.a t ^ 2 := by
  have h1 := h.firstOrder t ht
  have h2 := h.secondOrder t ht
  unfold FirstOrderFriedmann at h1
  unfold SecondOrderFriedmann at h2
  have ha := U.a_ne_zero ht
  rw [deriv_hubbleConstant (U.differentiableAt_a ht) (U.differentiableAt_deriv_a ht) ha]
  have e : (∂ₜ (∂ₜ U.a) t * U.a t - ∂ₜ U.a t ^ 2) / U.a t ^ 2 =
      ∂ₜ (∂ₜ U.a) t / U.a t - (∂ₜ U.a t / U.a t) ^ 2 := by
    field_simp
  rw [e, h1, h2]
  ring

/-- In an FLRW model filled with dust that solves the Friedmann equations with a cosmological
  constant, the Hubble parameter `H` solves the linear growth equation for the density contrast.
  In an expanding universe with `k ≤ 0` it decreases, and in the matter era it is the decaying
  mode `∝ t⁻¹`. -/
lemma growthEquation_hubbleConstant {U : FLRW} {F : CosmicFluid} {Λ G : ℝ} {c : SpeedOfLight}
    (h : U.FriedmannSolution F Λ G c) (hp : F.p = fun _ => 0) (hG : G ≠ 0)
    (hdρ : DifferentiableOn ℝ F.ρ U.I) {t : Time} (ht : t ∈ U.I) :
    GrowthEquation U.a (hubbleConstant U.a) F.ρ G t := by
  have hρt := hdρ.differentiableAt (U.isOpen_I.mem_nhds ht)
  have heq : ∂ₜ (hubbleConstant U.a) =ᶠ[nhds t]
      fun s => -(4 * π * G * F.ρ s) + U.geometry.curvature * (c : ℝ) ^ 2 * (U.a s ^ 2)⁻¹ := by
    filter_upwards [U.isOpen_I.mem_nhds ht] with s hs
    rw [deriv_hubbleConstant_of_friedmannSolution h hs, hp, zero_div, add_zero, div_eq_mul_inv]
  have ha := U.a_ne_zero ht
  have hR := hasDerivAt_mk_of_differentiableAt hρt
  have hA := hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a ht)
  have hD := (hR.const_mul (4 * π * G)).neg.add
    (((hA.pow 2).inv (pow_ne_zero 2 ha)).const_mul (U.geometry.curvature * (c : ℝ) ^ 2))
  have hdd : ∂ₜ (∂ₜ (hubbleConstant U.a)) t = -(4 * π * G * ∂ₜ F.ρ t) -
      2 * U.geometry.curvature * (c : ℝ) ^ 2 * ∂ₜ U.a t / U.a t ^ 3 := by
    rw [Time.deriv_eq, Filter.EventuallyEq.fderiv_eq heq, ← Time.deriv_eq]
    refine deriv_eq_of_hasDerivAt ?_
    convert hD using 1
    · simp only [Pi.pow_apply]
      field_simp
      ring
  have hC := h.continuityEquation hG ht hρt
  rw [hp] at hC
  unfold ContinuityEquation at hC
  unfold GrowthEquation
  rw [hdd, deriv_hubbleConstant_of_friedmannSolution h ht, hp, zero_div, add_zero]
  have hρ' : ∂ₜ F.ρ t = -(3 * hubbleConstant U.a t * F.ρ t) := by
    simp only [zero_div, add_zero] at hC
    linarith
  rw [hρ']
  unfold hubbleConstant
  field_simp
  ring

TODO "Derive the Mészáros equation `MeszarosEquation` from `GrowthEquation` by changing variable
  from the time `t` to `y = a / a_eq`, using the first-order Friedmann equation for a flat universe
  of matter and radiation."

end Cosmology.FLRW.LinearGrowth
