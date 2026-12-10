/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.Cosmology.FLRW.Solutions
public import Physlib.Cosmology.FLRW.MatterContent
public import Physlib.Cosmology.FLRW.DensityParameters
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

The growth rate `f = d ln δ / d ln a` turns the second-order growth equation into a first-order
equation for `f`. It equals `1` for the Einstein-de Sitter growing mode, and in flat ΛCDM its
equation is driven by the matter density parameter `Ω_m` alone.

## ii. Key results

- `GrowthEquation`: the linear growth equation `δ̈ + 2 H δ̇ = 4 π G ρ δ`.
- `growthEquation_einsteinDeSitter_powerLaw_iff`: in the Einstein-de Sitter universe,
  `δ ∝ t^n` solves the growth equation if and only if `n = 2/3` or `n = -1`.
- `growthEquation_einsteinDeSitter_growingMode`: the growing mode `δ ∝ a`.
- `growthEquation_einsteinDeSitter_decayingMode`: the decaying mode `δ ∝ t⁻¹`.
- `deriv_hubbleConstant_of_friedmannSolution`: `Ḣ = -4 π G (ρ + p / c²) + k c² / a²`.
- `growthEquation_hubbleConstant`: with dust and a cosmological constant, the Hubble parameter
  `H` solves the growth equation; in the matter era it is the decaying mode.
- `growthEquation_reductionOfOrder`: reduction of order, a second solution `δ u` with
  `u̇ = 1 / (a² δ²)`.
- `growthEquation_hubbleConstant_mul`: with dust and a cosmological constant, `H u` with
  `u̇ = 1 / (a H)²` solves the growth equation. This is the form of Heath's growing mode; that it
  grows is not proved here.
- `MeszarosEquation`, `meszarosEquation_growingMode`: in a universe of matter and radiation, the
  matter density contrast as a function of `y = a / a_eq` has the growing mode `δ ∝ 1 + 3y/2`.
- `growthEquation_iff_meszarosEquation`: the Mészáros equation is the linear growth equation
  written in the variable `y`.
- `growthRate`, `growthRate_self`, `growthRate_equation`: the growth rate `f = d ln δ / d ln a`,
  equal to `1` for `δ ∝ a`, obeys `ḟ / H + f² + (2 + Ḣ / H²) f = 4 π G ρ / H²`.
- `growthRate_equation_densityParameter`: the same equation with right side `(3/2) Ω_m`.
- `deriv_hubbleConstant_div_sq_lambdaCDM`, `growthRate_equation_lambdaCDM`: in flat ΛCDM,
  `Ḣ / H² = -(3/2) Ω_m`, so `ḟ / H + f² + (2 - (3/2) Ω_m) f = (3/2) Ω_m`.

## iii. Table of contents

- A. The linear growth equation
- B. Growth in the Einstein-de Sitter universe
- C. Growth through matter-radiation equality: the Mészáros equation
- D. The decaying mode with dust and a cosmological constant
- E. The growing mode by reduction of order
- F. The growth rate

## iv. References

* D. Tong, Lectures on Cosmology, Section 3.1.4, pages 141-142,
  https://davidtong.org/pdfs/teaching/cosmology/cosmo3.pdf#page=14 [ref: tong_cosmology]
* P. Mészáros, The behaviour of point masses in an expanding cosmological substratum,
  Astronomy and Astrophysics 37 (1974) 225. [ref: meszaros_1974]
* D. J. Heath, The growth of density perturbations in zero pressure Friedmann-Lemaître
  universes, Monthly Notices of the Royal Astronomical Society 179 (1977) 351,
  https://doi.org/10.1093/mnras/179.3.351, free at
  https://ui.adsabs.harvard.edu/abs/1977MNRAS.179..351H [ref: heath_1977]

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

The Mészáros equation follows from `GrowthEquation` by changing variable from `t` to `y`, using
`ẏ = H y`, `ÿ = (ä / a) y` and the two Friedmann equations for matter and radiation.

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

/-- The chain rule for a function `D` of `y = a / a_eq`: the time derivative of `D(a(t) / a_eq)`
  is `D'(y) ȧ / a_eq`. -/
lemma deriv_comp_scaleFactor_div {U : FLRW} {D : ℝ → ℝ} {aeq : ℝ} (haeq : 0 < aeq)
    (hD : DifferentiableOn ℝ D (Set.Ioi 0)) {t : Time} (ht : t ∈ U.I) :
    ∂ₜ (fun s => D (U.a s / aeq)) t = deriv D (U.a t / aeq) * (∂ₜ U.a t / aeq) :=
  deriv_eq_of_hasDerivAt <|
    (hD.differentiableAt (Ioi_mem_nhds (div_pos (U.a_pos t ht) haeq))).hasDerivAt.comp
      t.val ((hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a ht)).div_const aeq)

/-- The chain rule for a function `D` of `y = a / a_eq`: the second time derivative of
  `D(a(t) / a_eq)` is `D''(y) (ȧ / a_eq)² + D'(y) ä / a_eq`. -/
lemma deriv_deriv_comp_scaleFactor_div {U : FLRW} {D : ℝ → ℝ} {aeq : ℝ} (haeq : 0 < aeq)
    (hD : DifferentiableOn ℝ D (Set.Ioi 0)) (hD' : DifferentiableOn ℝ (deriv D) (Set.Ioi 0))
    {t : Time} (ht : t ∈ U.I) :
    ∂ₜ (∂ₜ (fun s => D (U.a s / aeq))) t = deriv (deriv D) (U.a t / aeq) *
      (∂ₜ U.a t / aeq) ^ 2 + deriv D (U.a t / aeq) * (∂ₜ (∂ₜ U.a) t / aeq) := by
  have heq : ∂ₜ (fun s => D (U.a s / aeq)) =ᶠ[nhds t]
      fun s => deriv D (U.a s / aeq) * (∂ₜ U.a s / aeq) := by
    filter_upwards [U.isOpen_I.mem_nhds ht] with s hs using deriv_comp_scaleFactor_div haeq hD hs
  rw [Time.deriv_eq, heq.fderiv_eq, ← Time.deriv_eq]
  have hA := (hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a ht)).div_const aeq
  have hV := (hasDerivAt_mk_of_differentiableAt (U.differentiableAt_deriv_a ht)).div_const aeq
  have hy := div_pos (U.a_pos t ht) haeq
  obtain ⟨τ⟩ := t
  have hD2 : HasDerivAt (deriv D) (deriv (deriv D) (U.a ⟨τ⟩ / aeq)) (U.a ⟨τ⟩ / aeq) :=
    (hD'.differentiableAt (Ioi_mem_nhds hy)).hasDerivAt
  have hd := (hD2.comp τ hA).mul hV
  exact deriv_eq_of_hasDerivAt (hd.congr_deriv (by simp only [Function.comp_apply]; ring))

/-- In a flat FLRW universe of matter and radiation, with no cosmological constant, the growth
  equation for the density contrast `δ(t) = D(a(t) / a_eq)` is equivalent to the Mészáros
  equation for `D` at `y = a / a_eq`. Here `a_eq` is the scale factor at matter-radiation
  equality, where matter and radiation both have density `ρ_eq`, so that the matter density is
  `ρ_eq y⁻³` and the radiation density is `ρ_eq y⁻⁴`, with pressure `ρ_eq y⁻⁴ c² / 3`. -/
lemma growthEquation_iff_meszarosEquation {U : FLRW} {F : CosmicFluid} {G aeq ρe : ℝ}
    {c : SpeedOfLight} {ρ : Time → ℝ} {D : ℝ → ℝ} (h : U.FriedmannSolution F 0 G c)
    (hk : U.geometry.curvature = 0) (haeq : 0 < aeq) (hGρ : 0 < G * ρe)
    (hD : DifferentiableOn ℝ D (Set.Ioi 0)) (hD' : DifferentiableOn ℝ (deriv D) (Set.Ioi 0))
    {t : Time} (ht : t ∈ U.I)
    (hF : F.ρ t = ρe * ((aeq / U.a t) ^ 3 + (aeq / U.a t) ^ 4))
    (hp : F.p t = ρe * (aeq / U.a t) ^ 4 * (c : ℝ) ^ 2 / 3)
    (hρ : ρ t = ρe * (aeq / U.a t) ^ 3) :
    GrowthEquation U.a (fun s => D (U.a s / aeq)) ρ G t ↔ MeszarosEquation D (U.a t / aeq) := by
  have h1 := h.firstOrder t ht
  have h2 := h.secondOrder t ht
  unfold FirstOrderFriedmann at h1
  unfold SecondOrderFriedmann at h2
  rw [hk, hF] at h1
  rw [hF, hp] at h2
  have hy0 := div_pos (U.a_pos t ht) haeq
  unfold GrowthEquation MeszarosEquation hubbleConstant
  rw [deriv_deriv_comp_scaleFactor_div haeq hD hD' ht, deriv_comp_scaleFactor_div haeq hD ht, hρ]
  set V := ∂ₜ U.a t
  set W := ∂ₜ (∂ₜ U.a) t
  set y := U.a t / aeq with hy_def
  have hA : U.a t = aeq * y := by rw [hy_def]; field_simp
  rw [hA] at h1 h2 ⊢
  have hV : V ^ 2 = aeq ^ 2 * (8 * π * G * ρe / 3) * (1 + y) / y ^ 2 := by
    field_simp at h1 ⊢
    linear_combination h1
  have hW : W = -(4 * π * G * ρe / 3) * aeq * (y + 2) / y ^ 3 := by
    have hc := c.pos.ne'
    field_simp at h2 ⊢
    linear_combination h2
  have hK : 0 < 8 * π * (G * ρe) / 3 * (1 + y) / y ^ 2 := by positivity
  have key : deriv (deriv D) y * (V / aeq) ^ 2 + deriv D y * (W / aeq) +
      2 * (V / (aeq * y)) * (deriv D y * (V / aeq)) - 4 * π * G * (ρe * (aeq / (aeq * y)) ^ 3) * D y
      = 8 * π * (G * ρe) / 3 * (1 + y) / y ^ 2 * (deriv (deriv D) y +
        (2 + 3 * y) / (2 * y * (1 + y)) * deriv D y - 3 / (2 * y * (1 + y)) * D y) := by
    rw [show (V / aeq) ^ 2 = V ^ 2 / aeq ^ 2 by ring,
      show 2 * (V / (aeq * y)) * (deriv D y * (V / aeq)) = 2 * deriv D y * V ^ 2 / (aeq ^ 2 * y)
        by ring, hV, hW]
    field_simp
    ring
  rw [← sub_eq_zero, key, mul_eq_zero, or_iff_right hK.ne']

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

/-- In a spatially flat FLRW model filled with dust and a cosmological constant that solves the
  Friedmann equations, the Hubble parameter obeys `Ḣ / H² = -(3/2) Ω_m`, where `Ω_m` is the
  density parameter of the dust. Since `Ḣ / H² = -(1 + q)`
  (`decelerationParameter_eq_one_plus_hubbleConstant`), this is the deceleration parameter
  `q = (3/2) Ω_m - 1`, as in `FriedmannSolution.decelerationParameter_lambdaCDM`. -/
lemma deriv_hubbleConstant_div_sq_lambdaCDM {U : FLRW} {F : CosmicFluid} {Λ G : ℝ}
    {c : SpeedOfLight} (h : U.FriedmannSolution F Λ G c) (hk : U.geometry.curvature = 0)
    (hp : F.p = fun _ => 0) {t : Time} (ht : t ∈ U.I) (hH0 : hubbleConstant U.a t ≠ 0) :
    ∂ₜ (hubbleConstant U.a) t / hubbleConstant U.a t ^ 2 = -(3 / 2 * U.densityParameter F G t) := by
  rw [deriv_hubbleConstant_of_friedmannSolution h ht, hk, hp, densityParameter, criticalDensity]
  field_simp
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

/-!

## E. The growing mode by reduction of order

Given one solution `δ₁` of the linear growth equation, a second one is `δ₁ u`, where
`u̇ = 1 / (a² δ₁²)`. With dust and a cosmological constant, taking `δ₁ = H` from section D gives
`D = H u` with `u̇ = 1 / (a H)²`. Since `u` is fixed only up to a constant, `D` is fixed only up to
adding a multiple of `H`. Taking `u = ∫ dt / (a H)²` from the Big Bang gives Heath's closed form
for the growing mode in these universes; here only the fact that `H u` is a solution is proved.

-/

/-- Reduction of order: one solution `δ` of the linear growth equation gives a second one `δ u`,
  where the function of time `u` has `u̇ = 1 / (a² δ²)`. This holds on an open set `S` of times
  on which the scale factor `a` and `δ` are nonzero. -/
lemma growthEquation_reductionOfOrder {a δ ρ u : Time → ℝ} {G : ℝ} {S : Set Time}
    (hS : IsOpen S) (ha_diff : DifferentiableOn ℝ a S) (hdδ : DifferentiableOn ℝ δ S)
    (hdδ' : DifferentiableOn ℝ (∂ₜ δ) S) (hu : ∀ s ∈ S, ∂ₜ u s = 1 / (a s ^ 2 * δ s ^ 2))
    (ha : ∀ s ∈ S, a s ≠ 0) (hδ : ∀ s ∈ S, δ s ≠ 0) {t : Time} (ht : t ∈ S)
    (h : GrowthEquation a δ ρ G t) : GrowthEquation a (fun s => δ s * u s) ρ G t := by
  have hdu : DifferentiableOn ℝ u S := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    by_contra hn
    have h0 := hu s hs
    rw [Time.deriv_eq, fderiv_zero_of_not_differentiableAt hn, zero_apply]
      at h0
    exact one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 (ha s hs)) (pow_ne_zero 2 (hδ s hs)))
      h0.symm
  obtain ⟨τ⟩ := t
  have hfirst : ∀ s ∈ S, ∂ₜ (fun s => δ s * u s) s = ∂ₜ δ s * u s + (a s ^ 2 * δ s)⁻¹ := by
    intro s hs
    have hD := hasDerivAt_mk_of_differentiableAt (hdδ.differentiableAt (hS.mem_nhds hs))
    have hU := hasDerivAt_mk_of_differentiableAt (hdu.differentiableAt (hS.mem_nhds hs))
    rw [deriv_eq_of_hasDerivAt (hD.mul hU), hu s hs]
    have := ha s hs
    have := hδ s hs
    field_simp
  have heq : ∂ₜ (fun s => δ s * u s) =ᶠ[nhds ⟨τ⟩]
      fun s => ∂ₜ δ s * u s + (a s ^ 2 * δ s)⁻¹ := by
    filter_upwards [hS.mem_nhds ht] with s hs
    exact hfirst s hs
  have hA := hasDerivAt_mk_of_differentiableAt (ha_diff.differentiableAt (hS.mem_nhds ht))
  have hD := hasDerivAt_mk_of_differentiableAt (hdδ.differentiableAt (hS.mem_nhds ht))
  have hD' := hasDerivAt_mk_of_differentiableAt (hdδ'.differentiableAt (hS.mem_nhds ht))
  have hU := hasDerivAt_mk_of_differentiableAt (hdu.differentiableAt (hS.mem_nhds ht))
  have hat := ha ⟨τ⟩ ht
  have hδt := hδ ⟨τ⟩ ht
  have hG := (hD'.mul hU).add ((hA.pow 2).mul hD |>.inv (mul_ne_zero (pow_ne_zero 2 hat) hδt))
  have hdd : ∂ₜ (∂ₜ (fun s => δ s * u s)) ⟨τ⟩ = ∂ₜ (∂ₜ δ) ⟨τ⟩ * u ⟨τ⟩
      - 2 * ∂ₜ a ⟨τ⟩ / (a ⟨τ⟩ ^ 3 * δ ⟨τ⟩) := by
    rw [Time.deriv_eq, Filter.EventuallyEq.fderiv_eq heq, ← Time.deriv_eq]
    refine deriv_eq_of_hasDerivAt ?_
    convert hG using 1
    rw [hu ⟨τ⟩ ht]
    simp only [Pi.pow_apply, Pi.mul_apply]
    field_simp
    ring
  unfold GrowthEquation at h ⊢
  rw [hdd, hfirst ⟨τ⟩ ht, ← mul_assoc, ← h]
  unfold hubbleConstant
  field_simp
  ring

/-- The second mode from the Hubble parameter: with dust and a cosmological constant, if the
  function of time `u` has `u̇ = 1 / (a H)²`, then `H u` solves the linear growth equation, on an
  open set `S` of times where `H ≠ 0`. With `u = ∫ dt / (a H)²` from the Big Bang this is Heath's
  growing mode `D = H ∫ dt / (a H)²`; other choices of `u` add a multiple of the solution `H`. -/
lemma growthEquation_hubbleConstant_mul {U : FLRW} {F : CosmicFluid} {Λ G : ℝ}
    {c : SpeedOfLight} (h : U.FriedmannSolution F Λ G c) (hp : F.p = fun _ => 0) (hG : G ≠ 0)
    (hdρ : DifferentiableOn ℝ F.ρ U.I) {u : Time → ℝ} {S : Set Time} (hS : IsOpen S)
    (hS_sub : S ⊆ U.I) (hH : ∀ s ∈ S, hubbleConstant U.a s ≠ 0)
    (hu : ∀ s ∈ S, ∂ₜ u s = 1 / (U.a s ^ 2 * hubbleConstant U.a s ^ 2)) {t : Time}
    (ht : t ∈ S) : GrowthEquation U.a (fun s => hubbleConstant U.a s * u s) F.ρ G t := by
  have hdH : DifferentiableOn ℝ (fun s => ∂ₜ U.a s / U.a s) U.I := by
    simp only [div_eq_mul_inv]
    exact U.differentiableOn_deriv_a.mul (U.differentiableOn_a.inv fun s hs => U.a_ne_zero hs)
  have hdH' : DifferentiableOn ℝ (∂ₜ (hubbleConstant U.a)) U.I := by
    have hg : DifferentiableOn ℝ (fun s => -(4 * π * G * F.ρ s) +
        U.geometry.curvature * (c : ℝ) ^ 2 / U.a s ^ 2) U.I := by
      have hinv : DifferentiableOn ℝ (fun s => (U.a s ^ 2)⁻¹) U.I :=
        (U.differentiableOn_a.pow 2).inv (fun s hs => pow_ne_zero 2 (U.a_ne_zero hs))
      simp only [div_eq_mul_inv]
      exact (hdρ.const_mul _).neg.add (hinv.const_mul (U.geometry.curvature * (c : ℝ) ^ 2))
    exact hg.congr (fun s hs => by
      rw [deriv_hubbleConstant_of_friedmannSolution h hs, hp, zero_div, add_zero])
  exact growthEquation_reductionOfOrder hS (U.differentiableOn_a.mono hS_sub) (hdH.mono hS_sub)
    (hdH'.mono hS_sub) hu (fun s hs => U.a_ne_zero (hS_sub hs)) hH ht
    (growthEquation_hubbleConstant h hp hG hdρ (hS_sub ht))

/-!

## F. The growth rate

The growth rate `f = d ln δ / d ln a` measures how fast perturbations grow per e-fold of
expansion; it is the quantity that redshift-space distortion surveys measure. The growth
equation, second order in `δ`, becomes a first-order equation for `f`.

-/

/-- The growth rate `f = d ln δ / d ln a = δ̇ / (H δ)` of the density contrast `δ`: the rate at
  which perturbations grow per e-fold of expansion of the scale factor `a`. -/
noncomputable def growthRate (a δ : Time → ℝ) (t : Time) : ℝ :=
  ∂ₜ δ t / (hubbleConstant a t * δ t)

/-- A density contrast growing in step with the scale factor, `δ ∝ a`, has growth rate `f = 1`.
  This is the growing mode of the Einstein-de Sitter universe. -/
lemma growthRate_self {a : Time → ℝ} {t : Time} (ha : a t ≠ 0) (ha_diff : ∂ₜ a t ≠ 0) :
    growthRate a a t = 1 := by
  rw [growthRate, hubbleConstant]
  field_simp

/-- The growth-rate equation: if the density contrast `δ` solves the linear growth equation,
  its growth rate `f` obeys `ḟ / H + f² + (2 + Ḣ / H²) f = 4 π G ρ / H²`. Here `ḟ / H` is
  `df / d ln a` and `2 + Ḣ / H² = 1 - q` for the deceleration parameter `q`; the right side is
  `(3/2) Ω_m` (`growthRate_equation_densityParameter`). This holds at a time where `H` and `δ`
  are nonzero and `δ`, `δ̇` and `H` are differentiable. -/
lemma growthRate_equation {a δ ρ : Time → ℝ} {G : ℝ} {t : Time}
    (hδ : DifferentiableAt ℝ δ t) (hδ' : DifferentiableAt ℝ (∂ₜ δ) t)
    (hH : DifferentiableAt ℝ (hubbleConstant a) t) (hH0 : hubbleConstant a t ≠ 0)
    (hδ0 : δ t ≠ 0) (h : GrowthEquation a δ ρ G t) :
    ∂ₜ (growthRate a δ) t / hubbleConstant a t + growthRate a δ t ^ 2 +
      (2 + ∂ₜ (hubbleConstant a) t / hubbleConstant a t ^ 2) * growthRate a δ t =
      4 * π * G * ρ t / hubbleConstant a t ^ 2 := by
  have hf : ∂ₜ (growthRate a δ) t = (∂ₜ (∂ₜ δ) t * (hubbleConstant a t * δ t) -
      ∂ₜ δ t * (∂ₜ (hubbleConstant a) t * δ t + hubbleConstant a t * ∂ₜ δ t)) /
      (hubbleConstant a t * δ t) ^ 2 :=
    deriv_eq_of_hasDerivAt ((hasDerivAt_mk_of_differentiableAt hδ').div
      ((hasDerivAt_mk_of_differentiableAt hH).mul (hasDerivAt_mk_of_differentiableAt hδ))
      (mul_ne_zero hH0 hδ0))
  rw [← sub_eq_zero, hf, growthRate]
  rw [GrowthEquation, ← sub_eq_zero] at h
  have key : ∀ x : ℝ, x = 0 → x / (hubbleConstant a t ^ 2 * δ t) = 0 := fun x hx => by simp [hx]
  convert key _ h using 1
  field_simp
  ring

/-- The growth-rate equation in terms of the matter density parameter: if the density contrast
  `δ` of the matter `F` solves the linear growth equation, its growth rate obeys
  `ḟ / H + f² + (2 + Ḣ / H²) f = (3/2) Ω_m`, where `Ω_m` is the density parameter of `F`. -/
lemma growthRate_equation_densityParameter {U : FLRW} {F : CosmicFluid} {δ : Time → ℝ} {G : ℝ}
    {t : Time} (hG : G ≠ 0)
    (hδ : DifferentiableAt ℝ δ t) (hδ' : DifferentiableAt ℝ (∂ₜ δ) t)
    (hH : DifferentiableAt ℝ (hubbleConstant U.a) t) (hH0 : hubbleConstant U.a t ≠ 0)
    (hδ0 : δ t ≠ 0) (h : GrowthEquation U.a δ F.ρ G t) :
    ∂ₜ (growthRate U.a δ) t / hubbleConstant U.a t + growthRate U.a δ t ^ 2 +
      (2 + ∂ₜ (hubbleConstant U.a) t / hubbleConstant U.a t ^ 2) * growthRate U.a δ t =
      3 / 2 * U.densityParameter F G t := by
  rw [growthRate_equation hδ hδ' hH hH0 hδ0 h, densityParameter, criticalDensity]
  field_simp
  ring

/-- The growth-rate equation of the ΛCDM model: in a spatially flat FLRW model filled with dust
  and a cosmological constant, the growth rate `f` of a solution of the linear growth equation
  obeys `ḟ / H + f² + (2 - (3/2) Ω_m) f = (3/2) Ω_m`. -/
lemma growthRate_equation_lambdaCDM {U : FLRW} {F : CosmicFluid} {Λ G : ℝ} {c : SpeedOfLight}
    {δ : Time → ℝ} (h : U.FriedmannSolution F Λ G c) (hk : U.geometry.curvature = 0)
    (hp : F.p = fun _ => 0) (hG : G ≠ 0) {t : Time} (ht : t ∈ U.I)
    (hδ : DifferentiableAt ℝ δ t) (hδ' : DifferentiableAt ℝ (∂ₜ δ) t)
    (hH : DifferentiableAt ℝ (hubbleConstant U.a) t) (hH0 : hubbleConstant U.a t ≠ 0)
    (hδ0 : δ t ≠ 0) (hg : GrowthEquation U.a δ F.ρ G t) :
    ∂ₜ (growthRate U.a δ) t / hubbleConstant U.a t + growthRate U.a δ t ^ 2 +
      (2 - 3 / 2 * U.densityParameter F G t) * growthRate U.a δ t =
      3 / 2 * U.densityParameter F G t := by
  have e := growthRate_equation_densityParameter hG hδ hδ' hH hH0 hδ0 hg
  rw [deriv_hubbleConstant_div_sq_lambdaCDM h hk hp ht hH0] at e
  linarith

end Cosmology.FLRW.LinearGrowth
