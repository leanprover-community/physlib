/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Cosmology.FLRW.Basic
public import Physlib.Cosmology.FLRW.MatterContent
public import Physlib.Relativity.SpeedOfLight
public import PhyslibAlpha.Cosmology.FLRW.FriedmannCurvature
public import PhyslibAlpha.Cosmology.FLRW.PerfectFluidStressEnergy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Deriving the Friedmann equations from Einstein's field equations

Derivation of `Physlib.Cosmology.FLRW`'s first- and second-order Friedmann equations for an
arbitrary speed of light and Newton's gravitational constant from the FLRW Einstein field
equations for a comoving perfect fluid.

## i. Overview

Equating the FLRW Einstein tensor with the stress-energy tensor of a comoving perfect fluid — with
energy density `ρ`, pressure `p`, and four-velocity `u = ∂_t` in comoving coordinates, packaged as
`PerfectFluidStressEnergy.perfectFluidStressEnergy` — gives the first and second Friedmann
equations and their equivalence with the Einstein field equations.

Whereas `Physlib.Cosmology.FLRW` postulates the two Friedmann equations as ordinary differential
equations for a cosmological model with scale factor `a(t)`, this module derives them directly from
Einstein's field equations `G_{ij} + Λ g_{ij} = (8 π G / c⁴) T_{ij}` for a homogeneous, isotropic
metric filled with a comoving perfect fluid, with `G` the gravitational constant and `c` the speed
of light. Reparametrizing cosmic time `t` by the length-dimensioned coordinate `τ = c t` gives
`flrwScaleFactorOfReal` and `FLRWSpacetime.ofCosmology` and yields
`Cosmology.FLRW.FriedmannSolution` directly from the Einstein equations.

## ii. Key results

- `FLRWSpacetime.einsteinComp_00_iff_friedmann`,
  `FLRWSpacetime.einsteinComp_spatial_iff_friedmann`,
  `FLRWSpacetime.einsteinComp_iff_friedmann` : equivalence of the comoving perfect-fluid
  Einstein equations with the two Friedmann equations.
- `flrwScaleFactorOfReal`, `FLRWSpacetime.ofCosmology` : scale factor in coordinate time `τ = c t`
  and corresponding FLRW spacetime geometry.
- `hasDerivAt_flrwScaleFactorOfReal`, `eventually_differentiableAt_flrwScaleFactorOfReal`,
  `deriv_flrwScaleFactorOfReal_eq`, `hasDerivAt_deriv_flrwScaleFactorOfReal` : first- and
  second-derivative relations between cosmic-time derivatives and `τ = c t` derivatives.
- `einsteinComp_ofCosmology_iff_friedmann`, `friedmannSolution_of_einsteinComp` : equivalence
  between the FLRW Einstein field equations and `FirstOrderFriedmann` / `SecondOrderFriedmann`,
  constructing a `Cosmology.FLRW.FriedmannSolution`.

## iii. Table of contents

- A. Comoving perfect fluid and Einstein–Friedmann equivalence
- B. Real-coordinate scale factor and Friedmann derivation

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 5 (Sec. 5.1-5.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 27.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 8
  (https://arxiv.org/pdf/gr-qc/9712019#page=201). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity

open SpaceTime

namespace Cosmology

namespace FLRW

/-!

## A. Comoving perfect fluid and Einstein–Friedmann equivalence

Equating the FLRW Einstein tensor with the comoving perfect-fluid stress-energy tensor directly
recovers the first and second Friedmann equations for an arbitrary speed of light and Newton's
gravitational constant.

-/

namespace FLRWSpacetime

/-- The `(0, 0)` Einstein equation `G_{00} + Λ g_{00} = (8 π G / c⁴) T_{00}` for an FLRW spacetime
and a comoving perfect fluid is equivalent to the first-order Friedmann energy-density equation in
coordinate time `τ = c t`. -/
lemma einsteinComp_00_iff_friedmann (S : FLRWSpacetime) (c : SpeedOfLight) (Λ : ℝ)
    (G : ℝ) (F : CosmicFluid) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    ((toCoordinateMetric S).einsteinComp x (Sum.inl 0) (Sum.inl 0)
        + Λ * gComp S x (Sum.inl 0) (Sum.inl 0)
      = 8 * Real.pi * G / (c : ℝ) ^ 4
          * perfectFluidStressEnergy c S F x (Sum.inl 0) (Sum.inl 0))
      ↔ (deriv S.a (time x) / S.a (time x)) ^ 2
          = (8 * Real.pi * G / (3 * (c : ℝ) ^ 2)) * F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))
            - S.k / (S.a (time x)) ^ 2 + Λ / 3 := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  rw [S.einsteinComp_eq x hx ha_diff ha2 (Sum.inl 0) (Sum.inl 0)]
  simp only [ite_true]
  rw [perfectFluidStressEnergy_tt, gComp_tt]
  have hrhs : 8 * Real.pi * G / (c : ℝ) ^ 4 *
        (F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)) * (c : ℝ) ^ 2)
      = 8 * Real.pi * G / (c : ℝ) ^ 2 *
        F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)) := by
    field_simp [hc]
  rw [hrhs]
  have hdiv : 8 * Real.pi * G / (3 * (c : ℝ) ^ 2) *
        F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))
      = (8 * Real.pi * G / (c : ℝ) ^ 2 *
        F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))) / 3 := by
    field_simp [hc]
  rw [hdiv]
  constructor <;> intro h <;> linarith

/-- Algebraic core of the spatial Friedmann equation: given the first-order equation
`(ȧ/a)² = 8πG ρ / (3 c²) - k/a² + Λ/3`, the spatial Einstein equation
`-(2 ä/a + (ȧ/a)² + k/a²) + Λ = 8πG p / c⁴` is equivalent to the acceleration equation
`ä/a = -4πG (ρ + 3p/c²) / (3 c²) + Λ/3`. -/
private lemma spatial_coef_eq (c : SpeedOfLight) (Λ G ρ p a adot addot k : ℝ)
    (hc : (c : ℝ) ≠ 0)
    (hf1 : (adot / a) ^ 2 = 8 * Real.pi * G / (3 * (c : ℝ) ^ 2) * ρ - k / a ^ 2 + Λ / 3) :
    -(2 * (addot / a) + (adot / a) ^ 2 + k / a ^ 2) + Λ = 8 * Real.pi * G / (c : ℝ) ^ 4 * p ↔
      addot / a = -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2)) * (ρ + 3 * p / (c : ℝ) ^ 2) + Λ / 3 := by
  have hrhs : -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2)) * (ρ + 3 * p / (c : ℝ) ^ 2)
      = -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2) * ρ) - 4 * Real.pi * G / (c : ℝ) ^ 4 * p := by
    field_simp [hc]
    ring
  have h8 : 8 * Real.pi * G / (3 * (c : ℝ) ^ 2) * ρ
      = 2 * (4 * Real.pi * G / (3 * (c : ℝ) ^ 2) * ρ) := by ring
  have h8p : 8 * Real.pi * G / (c : ℝ) ^ 4 * p
      = 2 * (4 * Real.pi * G / (c : ℝ) ^ 4 * p) := by ring
  rw [hrhs]
  constructor <;> intro h <;> linarith

/-- Given the first-order Friedmann equation, the spatial diagonal Einstein equation is equivalent
to the second-order Friedmann acceleration equation in coordinate time `τ = c t`. -/
lemma einsteinComp_spatial_iff_friedmann (S : FLRWSpacetime) (c : SpeedOfLight) (Λ : ℝ)
    (G : ℝ) (F : CosmicFluid) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x))
    (hf1 : (deriv S.a (time x) / S.a (time x)) ^ 2
      = (8 * Real.pi * G / (3 * (c : ℝ) ^ 2)) * F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))
        - S.k / (S.a (time x)) ^ 2 + Λ / 3) :
    ((toCoordinateMetric S).einsteinComp x (Sum.inr 0) (Sum.inr 0)
        + Λ * gComp S x (Sum.inr 0) (Sum.inr 0)
      = 8 * Real.pi * G / (c : ℝ) ^ 4
          * perfectFluidStressEnergy c S F x (Sum.inr 0) (Sum.inr 0))
      ↔ deriv (deriv S.a) (time x) / S.a (time x)
          = -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2))
            * (F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))
              + 3 * F.p ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)) / (c : ℝ) ^ 2) + Λ / 3 := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  have hg : gComp S x (Sum.inr 0) (Sum.inr 0) ≠ 0 := by
    rw [gComp_rr]
    exact div_ne_zero (pow_ne_zero 2 hx.1) hx.2.2.1
  rw [S.einsteinComp_eq x hx ha_diff ha2 (Sum.inr 0) (Sum.inr 0)]
  simp only [ite_true, Sum.inr_ne_inl, ite_false]
  rw [perfectFluidStressEnergy_spatial c S F x 0]
  constructor
  · intro h
    refine (spatial_coef_eq c Λ G (F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)))
      (F.p ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)))
      (S.a (time x)) (deriv S.a (time x)) (deriv (deriv S.a) (time x)) S.k hc hf1).mp ?_
    exact mul_right_cancel₀ hg (by linear_combination h)
  · intro h
    have hcoef := (spatial_coef_eq c Λ G
      (F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)))
      (F.p ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)))
      (S.a (time x)) (deriv S.a (time x)) (deriv (deriv S.a) (time x)) S.k hc hf1).mpr h
    linear_combination (gComp S x (Sum.inr 0) (Sum.inr 0)) * hcoef

/-- The spatial diagonal Einstein equation for an FLRW perfect fluid, assuming the first- and
second-order Friedmann equations. -/
private lemma einsteinComp_spatial_diagonal_eq (S : FLRWSpacetime) (c : SpeedOfLight) (Λ : ℝ)
    (G : ℝ) (F : CosmicFluid) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x))
    (hf1 : (deriv S.a (time x) / S.a (time x)) ^ 2
      = (8 * Real.pi * G / (3 * (c : ℝ) ^ 2)) * F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))
        - S.k / (S.a (time x)) ^ 2 + Λ / 3)
    (hf2 : deriv (deriv S.a) (time x) / S.a (time x)
      = -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2))
        * (F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))
          + 3 * F.p ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)) / (c : ℝ) ^ 2) + Λ / 3)
    (k : Fin 3) :
    (toCoordinateMetric S).einsteinComp x (Sum.inr k) (Sum.inr k)
        + Λ * gComp S x (Sum.inr k) (Sum.inr k)
      = 8 * Real.pi * G / (c : ℝ) ^ 4
        * perfectFluidStressEnergy c S F x (Sum.inr k) (Sum.inr k) := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  have hcoef : -(2 * (deriv (deriv S.a) (time x) / S.a (time x))
      + (deriv S.a (time x) / S.a (time x)) ^ 2 + S.k / (S.a (time x)) ^ 2) + Λ
      = 8 * Real.pi * G / (c : ℝ) ^ 4
        * F.p ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)) :=
    (spatial_coef_eq c Λ G (F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)))
      (F.p ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)))
      (S.a (time x)) (deriv S.a (time x)) (deriv (deriv S.a) (time x)) S.k hc hf1).mpr hf2
  rw [S.einsteinComp_eq x hx ha_diff ha2 (Sum.inr k) (Sum.inr k)]
  simp only [ite_true, Sum.inr_ne_inl, ite_false]
  rw [perfectFluidStressEnergy_spatial c S F x k]
  linear_combination (gComp S x (Sum.inr k) (Sum.inr k)) * hcoef

/-- Einstein's equation `G_{ij} + Λ g_{ij} = (8 π G / c⁴) T_{ij}` for an FLRW spacetime and a
comoving perfect fluid is equivalent to the first- and second-order Friedmann equations in
coordinate time `τ = c t`. -/
lemma einsteinComp_iff_friedmann (S : FLRWSpacetime) (c : SpeedOfLight) (Λ : ℝ)
    (G : ℝ) (F : CosmicFluid) (x : SpaceTime 3) (hx : x ∈ regular S)
    (ha_diff : ∀ᶠ t in nhds (time x), DifferentiableAt ℝ S.a t)
    (ha2 : DifferentiableAt ℝ (deriv S.a) (time x)) :
    (∀ i j, (toCoordinateMetric S).einsteinComp x i j + Λ * gComp S x i j
        = 8 * Real.pi * G / (c : ℝ) ^ 4
          * perfectFluidStressEnergy c S F x i j)
      ↔ ((deriv S.a (time x) / S.a (time x)) ^ 2
            = (8 * Real.pi * G / (3 * (c : ℝ) ^ 2)) *
              F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))
              - S.k / (S.a (time x)) ^ 2 + Λ / 3)
          ∧ (deriv (deriv S.a) (time x) / S.a (time x)
              = -(4 * Real.pi * G / (3 * (c : ℝ) ^ 2))
                * (F.ρ ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time))
                  + 3 * F.p ((⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time)) / (c : ℝ) ^ 2)
                + Λ / 3) := by
  constructor
  · intro h
    have hf1 := (S.einsteinComp_00_iff_friedmann c Λ G F x hx ha_diff ha2).mp
      (h (Sum.inl 0) (Sum.inl 0))
    exact ⟨hf1,
      (S.einsteinComp_spatial_iff_friedmann c Λ G F x hx ha_diff ha2 hf1).mp
        (h (Sum.inr 0) (Sum.inr 0))⟩
  · rintro ⟨hf1, hf2⟩ i j
    by_cases hij : i = j
    · subst hij
      rcases i with i0 | i'
      · have hi0 : i0 = 0 := Fin.eq_zero i0
        subst hi0
        exact (S.einsteinComp_00_iff_friedmann c Λ G F x hx ha_diff ha2).mpr hf1
      · exact einsteinComp_spatial_diagonal_eq S c Λ G F x hx ha_diff ha2 hf1 hf2 i'
    · rw [S.einsteinComp_eq x hx ha_diff ha2 i j, perfectFluidStressEnergy_off c S F x hij]
      simp [hij]

end FLRWSpacetime

/-!

## B. Real-coordinate scale factor and Friedmann derivation

Rewriting a cosmological model's scale factor `a(t)` as a function of the length-dimensioned time
coordinate `τ = c t` relates the FLRW Einstein tensor directly to the first- and second-order
Friedmann equations in `Physlib.Cosmology.FLRW`.

-/

/-- The scale factor `τ ↦ a(τ / c)` of a cosmological model as a function of coordinate time
`τ = c t`. -/
noncomputable def flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW) : ℝ → ℝ :=
  fun τ => U.a ⟨τ / (c : ℝ)⟩

/-- Construct an FLRW spacetime metric from a `Cosmology.FLRW` model and speed of light `c`. -/
noncomputable def FLRWSpacetime.ofCosmology (c : SpeedOfLight) (U : Cosmology.FLRW) :
    FLRWSpacetime where
  a := flrwScaleFactorOfReal c U
  k := U.geometry.curvature

/-- Evaluating `flrwScaleFactorOfReal` at `τ = c t` recovers the scale factor at cosmic time
`t`. -/
lemma flrwScaleFactorOfReal_mul (c : SpeedOfLight) (U : Cosmology.FLRW) (t : Time) :
    flrwScaleFactorOfReal c U ((c : ℝ) * t.val) = U.a t := by
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  simp only [flrwScaleFactorOfReal, heq]

/-- Neighbourhood membership of the rescaled cosmic time `τ / c` in the model's open time
interval. -/
private lemma eventually_div_mem_I (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) :
    ∀ᶠ τ in nhds ((c : ℝ) * t.val), (⟨τ / (c : ℝ)⟩ : Time) ∈ U.I := by
  have hcont : Continuous (fun τ : ℝ => (⟨τ / (c : ℝ)⟩ : Time)) :=
    Time.toRealCLE.symm.continuous.comp (continuous_id.div_const (c : ℝ))
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  exact (hcont.tendsto ((c : ℝ) * t.val)).eventually (heq.symm ▸ U.isOpen_I.mem_nhds ht)

/-- Pointwise derivative of the rescaled scale factor `τ ↦ a(τ / c)` in coordinate time `τ`. -/
lemma hasDerivAt_flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW) {τ : ℝ}
    (hτ : (⟨τ / (c : ℝ)⟩ : Time) ∈ U.I) :
    HasDerivAt (flrwScaleFactorOfReal c U) (Time.deriv U.a ⟨τ / (c : ℝ)⟩ / (c : ℝ)) τ := by
  have h1 : HasDerivAt (fun s : ℝ => U.a ⟨s⟩) (Time.deriv U.a ⟨τ / (c : ℝ)⟩) (τ / (c : ℝ)) :=
    Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a hτ)
  have h2 : HasDerivAt (fun s : ℝ => s / (c : ℝ)) (1 / (c : ℝ)) τ :=
    (hasDerivAt_id τ).div_const (c : ℝ)
  have hcomp := h1.scomp τ h2
  convert hcomp using 1
  · rfl
  · simp [smul_eq_mul]
    ring

/-- Neighbourhood differentiability of the rescaled scale factor around coordinate time
`τ = c t`. -/
lemma eventually_differentiableAt_flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW)
    {t : Time} (ht : t ∈ U.I) :
    ∀ᶠ τ in nhds ((c : ℝ) * t.val), DifferentiableAt ℝ (flrwScaleFactorOfReal c U) τ := by
  filter_upwards [eventually_div_mem_I c U ht] with τ hτ
  exact (hasDerivAt_flrwScaleFactorOfReal c U hτ).differentiableAt

/-- First derivative of the rescaled scale factor at `τ = c t`: `da/dτ = (1 / c) ∂ₜ a`. -/
lemma deriv_flrwScaleFactorOfReal_eq (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) :
    deriv (flrwScaleFactorOfReal c U) ((c : ℝ) * t.val) = Time.deriv U.a t / (c : ℝ) := by
  have heq : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) = t := by
    ext
    exact mul_div_cancel_left₀ t.val c.val_ne_zero
  have hτ : (⟨(c : ℝ) * t.val / (c : ℝ)⟩ : Time) ∈ U.I := heq.symm ▸ ht
  simpa [heq] using (hasDerivAt_flrwScaleFactorOfReal c U hτ).deriv

/-- Second derivative of the rescaled scale factor at `τ = c t`: `d²a/dτ² = (1 / c²) ∂ₜ² a`. -/
lemma hasDerivAt_deriv_flrwScaleFactorOfReal (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) :
    HasDerivAt (deriv (flrwScaleFactorOfReal c U))
      (Time.deriv (Time.deriv U.a) t / (c : ℝ) ^ 2) ((c : ℝ) * t.val) := by
  have heq : deriv (flrwScaleFactorOfReal c U) =ᶠ[nhds ((c : ℝ) * t.val)]
      fun τ => Time.deriv U.a ⟨τ / (c : ℝ)⟩ / (c : ℝ) := by
    filter_upwards [eventually_div_mem_I c U ht] with τ hτ
    exact (hasDerivAt_flrwScaleFactorOfReal c U hτ).deriv
  have h1 : HasDerivAt (fun s : ℝ => Time.deriv U.a ⟨s⟩)
      (Time.deriv (Time.deriv U.a) t) ((c : ℝ) * t.val / (c : ℝ)) := by
    have ht' : (c : ℝ) * t.val / (c : ℝ) = t.val := mul_div_cancel_left₀ t.val c.val_ne_zero
    rw [ht']
    exact Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_deriv_a ht)
  have h2 : HasDerivAt (fun s : ℝ => s / (c : ℝ)) (1 / (c : ℝ)) ((c : ℝ) * t.val) :=
    (hasDerivAt_id ((c : ℝ) * t.val)).div_const (c : ℝ)
  have hcomp1 := (h1.scomp ((c : ℝ) * t.val) h2).const_smul (1 / (c : ℝ))
  have hcomp : HasDerivAt (fun τ : ℝ => Time.deriv U.a ⟨τ / (c : ℝ)⟩ / (c : ℝ))
      (Time.deriv (Time.deriv U.a) t / (c : ℝ) ^ 2) ((c : ℝ) * t.val) := by
    convert hcomp1 using 1
    · ext τ
      simp [Pi.smul_apply, Function.comp_def, smul_eq_mul, div_eq_inv_mul]
    · simp [smul_eq_mul]
      ring
  exact hcomp.congr_of_eventuallyEq heq

/-- Rescaling `τ = c t` between the coordinate-time and physical-time first-order Friedmann
equations. -/
private lemma coordinateTime_firstOrder_iff (c : SpeedOfLight) (Λ g ρ k adot a : ℝ)
    (hc : (c : ℝ) ≠ 0) (ha : a ≠ 0) :
    (adot / (c : ℝ) / a) ^ 2
        = 8 * Real.pi * g / (3 * (c : ℝ) ^ 2) * ρ - k / a ^ 2 + Λ / 3 ↔
      (adot / a) ^ 2 = 8 * Real.pi * g / 3 * ρ - k * (c : ℝ) ^ 2 / a ^ 2 + Λ * (c : ℝ) ^ 2 / 3 := by
  constructor <;> intro h
  · have := congrArg (· * (c : ℝ) ^ 2) h
    field_simp [hc, ha] at this ⊢
    linarith
  · have := congrArg (· / (c : ℝ) ^ 2) h
    field_simp [hc, ha] at this ⊢
    linarith

/-- Rescaling `τ = c t` between the coordinate-time and physical-time second-order Friedmann
equations. -/
private lemma coordinateTime_secondOrder_iff (c : SpeedOfLight) (Λ g ρ p addot a : ℝ)
    (hc : (c : ℝ) ≠ 0) (ha : a ≠ 0) :
    addot / (c : ℝ) ^ 2 / a
        = -(4 * Real.pi * g / (3 * (c : ℝ) ^ 2)) * (ρ + 3 * p / (c : ℝ) ^ 2) + Λ / 3 ↔
      addot / a = -(4 * Real.pi * g / 3) * (ρ + 3 * p / (c : ℝ) ^ 2) + Λ * (c : ℝ) ^ 2 / 3 := by
  constructor <;> intro h
  · have := congrArg (· * (c : ℝ) ^ 2) h
    field_simp [hc, ha] at this ⊢
    linarith
  · have := congrArg (· / (c : ℝ) ^ 2) h
    field_simp [hc, ha] at this ⊢
    linarith

/-- The scale factor of the FLRW spacetime built from a cosmological model at a compatible chart
point. -/
private lemma ofCosmology_a_eq (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (x : SpaceTime 3) (hx0 : FLRWSpacetime.time x = (c : ℝ) * t.val) :
    (FLRWSpacetime.ofCosmology c U).a (FLRWSpacetime.time x) = U.a t := by
  rw [show (FLRWSpacetime.ofCosmology c U).a = flrwScaleFactorOfReal c U from rfl, hx0]
  exact flrwScaleFactorOfReal_mul c U t

/-- Regularity of a chart point for the FLRW spacetime built from a cosmological model. -/
private lemma ofCosmology_regular (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) (x : SpaceTime 3) (hx0 : FLRWSpacetime.time x = (c : ℝ) * t.val)
    (hr : FLRWSpacetime.radius x ≠ 0)
    (hkr : 1 - U.geometry.curvature * FLRWSpacetime.radius x ^ 2 ≠ 0)
    (hsin : Real.sin (FLRWSpacetime.polar x) ≠ 0) :
    x ∈ FLRWSpacetime.regular (FLRWSpacetime.ofCosmology c U) := by
  have ha : (FLRWSpacetime.ofCosmology c U).a (FLRWSpacetime.time x) ≠ 0 := by
    rw [ofCosmology_a_eq c U x hx0]
    exact U.a_ne_zero ht
  refine ⟨ha, hr, ?_, hsin⟩
  simpa only [FLRWSpacetime.ofCosmology] using hkr

/-- First and second derivatives, and second differentiability, of the FLRW scale factor at a
compatible chart point. -/
private lemma ofCosmology_derivs (c : SpeedOfLight) (U : Cosmology.FLRW) {t : Time}
    (ht : t ∈ U.I) (x : SpaceTime 3) (hx0 : FLRWSpacetime.time x = (c : ℝ) * t.val) :
    deriv (FLRWSpacetime.ofCosmology c U).a (FLRWSpacetime.time x)
        = Time.deriv U.a t / (c : ℝ) ∧
      deriv (deriv (FLRWSpacetime.ofCosmology c U).a) (FLRWSpacetime.time x)
        = Time.deriv (Time.deriv U.a) t / (c : ℝ) ^ 2 ∧
      DifferentiableAt ℝ (deriv (FLRWSpacetime.ofCosmology c U).a)
        (FLRWSpacetime.time x) := by
  have hd2 := hasDerivAt_deriv_flrwScaleFactorOfReal c U ht
  refine ⟨?_, ?_, ?_⟩
  · rw [show (FLRWSpacetime.ofCosmology c U).a = flrwScaleFactorOfReal c U from rfl, hx0]
    exact deriv_flrwScaleFactorOfReal_eq c U ht
  · rw [show (FLRWSpacetime.ofCosmology c U).a = flrwScaleFactorOfReal c U from rfl, hx0]
    exact hd2.deriv
  · rw [show (FLRWSpacetime.ofCosmology c U).a = flrwScaleFactorOfReal c U from rfl, hx0]
    exact hd2.differentiableAt

/-- The FLRW Einstein field equations for a comoving cosmic fluid with speed of light `c` and
gravitational constant `G` are equivalent to the first- and second-order Friedmann equations of
`Physlib.Cosmology.FLRW`. -/
lemma einsteinComp_ofCosmology_iff_friedmann (c : SpeedOfLight) (U : Cosmology.FLRW)
    (F : Cosmology.CosmicFluid) (Λ : ℝ) (G : ℝ) {t : Time} (ht : t ∈ U.I)
    (x : SpaceTime 3) (hx0 : FLRWSpacetime.time x = (c : ℝ) * t.val)
    (hr : FLRWSpacetime.radius x ≠ 0)
    (hkr : 1 - U.geometry.curvature * FLRWSpacetime.radius x ^ 2 ≠ 0)
    (hsin : Real.sin (FLRWSpacetime.polar x) ≠ 0) :
    (∀ i j, (FLRWSpacetime.toCoordinateMetric (FLRWSpacetime.ofCosmology c U)).einsteinComp x i j
          + Λ * FLRWSpacetime.gComp (FLRWSpacetime.ofCosmology c U) x i j
        = 8 * Real.pi * G / (c : ℝ) ^ 4
          * perfectFluidStressEnergy c (FLRWSpacetime.ofCosmology c U) F x i j)
      ↔ Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann U.a F.ρ U.geometry.curvature Λ
            G c t
          ∧ Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann U.a F.ρ F.p Λ G c t := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  have hfluid : (⟨FLRWSpacetime.time x / (c : ℝ)⟩ : Time) = t := by
    ext
    rw [hx0, mul_div_cancel_left₀ t.val hc]
  have ha0_eq : (FLRWSpacetime.ofCosmology c U).a (FLRWSpacetime.time x) = U.a t :=
    ofCosmology_a_eq c U x hx0
  have hx : x ∈ FLRWSpacetime.regular (FLRWSpacetime.ofCosmology c U) :=
    ofCosmology_regular c U ht x hx0 hr hkr hsin
  have ha_diff : ∀ᶠ τ in nhds (FLRWSpacetime.time x),
      DifferentiableAt ℝ (FLRWSpacetime.ofCosmology c U).a τ := by
    rw [show (FLRWSpacetime.ofCosmology c U).a = flrwScaleFactorOfReal c U from rfl, hx0]
    exact eventually_differentiableAt_flrwScaleFactorOfReal c U ht
  have hderivs := ofCosmology_derivs c U ht x hx0
  rw [(FLRWSpacetime.ofCosmology c U).einsteinComp_iff_friedmann c Λ G F x hx ha_diff hderivs.2.2]
  rw [hfluid]
  simp only [Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann,
    Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann,
    ha0_eq, hderivs.1, hderivs.2.1]
  have hau : U.a t ≠ 0 := U.a_ne_zero ht
  exact and_congr
    (coordinateTime_firstOrder_iff c Λ G (F.ρ t) U.geometry.curvature (Time.deriv U.a t)
      (U.a t) hc hau)
    (coordinateTime_secondOrder_iff c Λ G (F.ρ t) (F.p t) (Time.deriv (Time.deriv U.a) t)
      (U.a t) hc hau)

/-- If the FLRW Einstein equations hold across the model's open time interval at a regular spatial
chart point, then the model and cosmic fluid form a `Cosmology.FLRW.FriedmannSolution` (and hence
automatically satisfy the fluid continuity equation). -/
lemma friedmannSolution_of_einsteinComp (c : SpeedOfLight) (U : Cosmology.FLRW)
    (F : Cosmology.CosmicFluid) (Λ : ℝ) (G : ℝ) (r₀ θ₀ : ℝ) (hr : r₀ ≠ 0)
    (hkr : 1 - U.geometry.curvature * r₀ ^ 2 ≠ 0) (hsin : Real.sin θ₀ ≠ 0)
    (heinst : ∀ t ∈ U.I, ∀ i j,
      let x := FLRWSpacetime.chartPoint c t r₀ θ₀
      (FLRWSpacetime.toCoordinateMetric (FLRWSpacetime.ofCosmology c U)).einsteinComp x i j
          + Λ * FLRWSpacetime.gComp (FLRWSpacetime.ofCosmology c U) x i j
        = 8 * Real.pi * G / (c : ℝ) ^ 4
          * perfectFluidStressEnergy c (FLRWSpacetime.ofCosmology c U) F x i j) :
    U.FriedmannSolution F Λ G c := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · exact ((einsteinComp_ofCosmology_iff_friedmann c U F Λ G ht
      (FLRWSpacetime.chartPoint c t r₀ θ₀) (by simp) hr hkr hsin).mp
        (heinst t ht)).1
  · exact ((einsteinComp_ofCosmology_iff_friedmann c U F Λ G ht
      (FLRWSpacetime.chartPoint c t r₀ θ₀) (by simp) hr hkr hsin).mp
        (heinst t ht)).2

end FLRW

end Cosmology
