/-
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philippe Kevorkian, Jinzheng Li
-/
module

public import Physlib.Cosmology.FLRW.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!

# Matter content of FLRW cosmology

## i. Overview

This file describes the matter content of a Friedmann-Lemaître-Robertson-Walker universe
through the continuity equation `∂ₜ ρ + 3 H (ρ + p / c²) = 0` of the cosmic fluid and its
relation to the two Friedmann equations of `Physlib.Cosmology.FLRW.Basic`: the continuity
equation follows from the first-order equation (holding at all times near the instant
considered) and the second-order equation, and conversely the second-order equation follows
from the first-order equation and the continuity equation whenever `∂ₜ a ≠ 0`. The three
equations are therefore not independent, but not symmetrically so: where `∂ₜ a = 0` the
first-order and the continuity equations leave `p` unconstrained, while the second-order
equation still fixes `ρ + 3 p / c²` (the Einstein static universe of
`Physlib.Cosmology.FLRW.Solutions`). The two Friedmann equations are the primitive pair, and
the continuity equation is derived from them; accordingly, the proposition
`FLRW.FriedmannSolution` consists of the two Friedmann equations, and the continuity equation is
the lemma `FLRW.FriedmannSolution.continuityEquation`. For a barotropic equation of state
`p = w ρ c²` with constant `w`, the continuity equation gives the density scaling law
`ρ ∝ a^(-3(1+w))`, specialised to dust, radiation and vacuum energy;
`CosmicFluid.EquationOfState` lets the equation-of-state parameter `w` depend on time, as in
models of dynamical dark energy, with constant `w` as its barotropic case, and the
Chevallier-Polarski-Linder parametrization `w = w₀ + wₐ (1 - a / a₀)` gives a closed-form density;
and the cosmological constant is equivalent to a `w = -1` fluid of density
`ρ_Λ = Λ c² / (8 π G)`. The perfect-fluid stress-energy tensor is still a TODO item.

Time derivatives of curves `Time → ℝ` are computed through the bridge
`Time.hasDerivAt_mk_of_differentiableAt` to Mathlib's `HasDerivAt` on `ℝ`.

## ii. Key results

- `ContinuityEquation`: the continuity equation at an instant `t`.
- `deriv_firstOrderFriedmann`: the time derivative of the first-order Friedmann equation,
  `2 H (a''/a - H²) = (8 π G / 3) ρ' + 2 k c² H / a²`.
- `continuityEquation_of_friedmann`: the continuity equation follows from the two Friedmann
  equations.
- `secondOrderFriedmann_of_continuityEquation`: the second-order Friedmann equation follows
  from the first-order equation and the continuity equation when `∂ₜ a ≠ 0`.
- `FLRW.FriedmannSolution.continuityEquation`: the continuity equation holds on the interval of
  an FLRW model whose cosmic fluid solves the Friedmann equations.
- `CosmicFluid.EquationOfState`: the condition `p = w ρ c²` on the pressure of a cosmic fluid,
  with an equation-of-state parameter `w` that may depend on time;
  `deriv_of_continuityEquation_eos`: under its continuity equation,
  `∂ₜ ρ = -3 (1 + w) H ρ`; `density_eq_of_continuityEquation_eos`: on an open interval of time,
  if `f` is an antiderivative of `(1 + w) H`, then `ρ t = ρ t₀ exp(-3 (f t - f t₀))`.
- `density_scaling`: under the barotropic
  continuity equation at all times, `ρ t = ρ t₀ (a t / a t₀)^(-3(1+w))`;
  `continuityEquation_of_scaling`: the converse; `density_scaling_dust`,
  `density_scaling_radiation`, `density_scaling_vacuum`: `ρ ∝ a⁻³`, `ρ ∝ a⁻⁴`, `ρ` constant.
- `cplEquationOfStateParameter`: the Chevallier-Polarski-Linder equation of state
  `w = w₀ + wₐ (1 - a / a₀)`; `density_eq_of_cplEquationOfStateParameter`: its density
  `ρ t = ρ t₀ (a t / a t₀)^(-3(1+w₀+wₐ)) exp(3 wₐ (a t - a t₀) / a₀)`;
  `equationOfState_cplEquationOfStateParameter_zero_iff`: with `wₐ = 0` it is the barotropic case.
- `firstOrderFriedmann_iff_lambdaFluid`, `secondOrderFriedmann_iff_lambdaFluid`: the Friedmann
  equations with `Λ` are the Friedmann equations without `Λ` for the fluid `ρ + ρ_Λ`, `p + p_Λ`,
  where `ρ_Λ = Λ c² / (8 π G)` and `p_Λ = - ρ_Λ c²` (`cosmologicalConstantDensity` and
  `cosmologicalConstantPressure`, defined in `Physlib.Cosmology.FLRW.Basic`);
  `equationOfState_cosmologicalConstant`: `p_Λ` and `ρ_Λ` obey the `w = -1` equation of state.

## iii. Table of contents

- A. The continuity equation
  - A.1. The definition
  - A.2. The derivative of the first-order Friedmann equation
  - A.3. Continuity from the Friedmann equations
  - A.4. The second-order Friedmann equation from continuity
  - A.5. The continuity equation of a solution of the Friedmann equations
- B. The barotropic equation of state and the density scaling law
  - B.1. The equation of state
  - B.2. The density scaling law
  - B.3. Dust, radiation and vacuum energy
  - B.4. The Chevallier-Polarski-Linder equation of state
- C. The cosmological constant as a fluid
- D. Remaining TODO items

## iv. References

* M. Chevallier and D. Polarski, Accelerating Universes with Scaling Dark Matter, Int. J. Mod.
  Phys. D 10 (2001) 213, https://arxiv.org/abs/gr-qc/0009008 [ref: chevallier_polarski_2001]
* E. V. Linder, Exploring the Expansion History of the Universe, Phys. Rev. Lett. 90 (2003)
  091301, https://arxiv.org/abs/astro-ph/0208512 [ref: linder_2003]
* D. Tong, Cosmology, Cambridge Part II lecture notes (2019), Section 1.2.1 (perfect fluids: the
  energy density and the pressure are two quantities, related by the equation of state
  `P = P(ρ)`, with `P = w ρ` as in (1.35)),
  https://davidtong.org/pdfs/teaching/cosmology/cosmo.pdf [ref: tong_cosmology]

-/

@[expose] public section

namespace Cosmology.FLRW.FriedmannEquation

open Real Time
open scoped Topology

/-!

## A. The continuity equation

-/

/-!

### A.1. The definition

-/

/-- The continuity equation of the cosmic fluid at the instant `t`:
  `∂ₜ ρ + 3 H (ρ + p / c²) = 0`, with `H = hubbleConstant a`. -/
def ContinuityEquation (a ρ p : Time → ℝ) (c : SpeedOfLight) (t : Time) : Prop :=
  ∂ₜ ρ t + 3 * hubbleConstant a t * (ρ t + p t / (c : ℝ) ^ 2) = 0

/-!

### A.2. The derivative of the first-order Friedmann equation

-/

/-- Differentiating the first-order Friedmann equation, assumed at all times near `t`, at `t`:
  `2 H (a''/a - H²) = (8 π G / 3) ρ' + 2 k c² H / a²`. -/
lemma deriv_firstOrderFriedmann {a ρ : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight} {t : Time}
    (ha : a t ≠ 0) (hd1 : DifferentiableAt ℝ a t) (hd2 : DifferentiableAt ℝ (∂ₜ a) t)
    (hdρ : DifferentiableAt ℝ ρ t) (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s) :
    2 * (∂ₜ a t / a t) * (∂ₜ (∂ₜ a) t / a t - (∂ₜ a t / a t) ^ 2)
      = 8 * π * G / 3 * ∂ₜ ρ t + 2 * k * (c : ℝ) ^ 2 * (∂ₜ a t / a t) / (a t) ^ 2 := by
  obtain ⟨τ⟩ := t
  have hA := hasDerivAt_mk_of_differentiableAt hd1
  have hA' := hasDerivAt_mk_of_differentiableAt hd2
  have hR := hasDerivAt_mk_of_differentiableAt hdρ
  have hL := (hA'.div hA ha).pow 2
  have hRd := ((hR.const_mul (8 * π * G / 3)).sub
    ((hasDerivAt_const τ (k * (c : ℝ) ^ 2)).div (hA.pow 2) (pow_ne_zero 2 ha))).add_const
    (Λ * (c : ℝ) ^ 2 / 3)
  have hF1' : ∀ᶠ σ in 𝓝 τ, FirstOrderFriedmann a ρ k Λ G c ⟨σ⟩ :=
    (toRealCLE.symm.continuous.tendsto τ).eventually hF1
  have hu := hL.unique (hRd.congr_of_eventuallyEq hF1')
  simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul,
    zero_sub] at hu
  field_simp at hu ⊢
  linear_combination hu

/-!

### A.3. Continuity from the Friedmann equations

-/

/-- The continuity equation follows from the first-order Friedmann equation, assumed at all
  times near `t`, and the second-order Friedmann equation at `t`; `a` must be twice
  differentiable and `ρ` differentiable at `t`. -/
lemma continuityEquation_of_friedmann {a ρ p : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight}
    {t : Time} (hG : G ≠ 0) (ha : a t ≠ 0) (hd1 : DifferentiableAt ℝ a t)
    (hd2 : DifferentiableAt ℝ (∂ₜ a) t)
    (hdρ : DifferentiableAt ℝ ρ t) (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s)
    (hF2 : SecondOrderFriedmann a ρ p Λ G c t) :
    ContinuityEquation a ρ p c t := by
  have hd := deriv_firstOrderFriedmann ha hd1 hd2 hdρ hF1
  have h1 := hF1.self_of_nhds
  unfold FirstOrderFriedmann at h1
  unfold SecondOrderFriedmann at hF2
  unfold ContinuityEquation hubbleConstant
  have hG3 : 8 * π * G / 3 ≠ 0 := by positivity
  apply mul_left_cancel₀ hG3
  linear_combination -hd + 2 * (∂ₜ a t / a t) * hF2 - 2 * (∂ₜ a t / a t) * h1

/-!

### A.4. The second-order Friedmann equation from continuity

-/

/-- The second-order Friedmann equation at `t` follows from the first-order Friedmann
  equation, assumed at all times near `t`, and the continuity equation at `t`, provided
  `∂ₜ a t ≠ 0`. Together with `continuityEquation_of_friedmann`, the three equations are not
  independent. -/
lemma secondOrderFriedmann_of_continuityEquation {a ρ p : Time → ℝ} {k Λ G : ℝ}
    {c : SpeedOfLight} {t : Time} (ha : a t ≠ 0) (ha' : ∂ₜ a t ≠ 0) (hd1 : DifferentiableAt ℝ a t)
    (hd2 : DifferentiableAt ℝ (∂ₜ a) t) (hdρ : DifferentiableAt ℝ ρ t)
    (hF1 : ∀ᶠ s in 𝓝 t, FirstOrderFriedmann a ρ k Λ G c s)
    (hC : ContinuityEquation a ρ p c t) :
    SecondOrderFriedmann a ρ p Λ G c t := by
  have hd := deriv_firstOrderFriedmann ha hd1 hd2 hdρ hF1
  have h1 := hF1.self_of_nhds
  unfold FirstOrderFriedmann at h1
  unfold ContinuityEquation hubbleConstant at hC
  unfold SecondOrderFriedmann
  have hH : 2 * (∂ₜ a t / a t) ≠ 0 := by
    have : ∂ₜ a t / a t ≠ 0 := div_ne_zero ha' ha
    positivity
  apply mul_left_cancel₀ hH
  linear_combination hd + 8 * π * G / 3 * hC + 2 * (∂ₜ a t / a t) * h1

/-!

### A.5. The continuity equation of a solution of the Friedmann equations

-/

/-- If the FLRW model `U` filled with the cosmic fluid `F` solves the Friedmann equations, the
  continuity equation holds at every time of the interval `U.I` at which the energy density is
  differentiable: it is obtained from the two Friedmann equations through
  `continuityEquation_of_friedmann`. -/
lemma _root_.Cosmology.FLRW.FriedmannSolution.continuityEquation {U : FLRW} {F : CosmicFluid}
    {Λ G : ℝ} {c : SpeedOfLight} (h : U.FriedmannSolution F Λ G c) (hG : G ≠ 0) {t : Time}
    (ht : t ∈ U.I) (hdρ : DifferentiableAt ℝ F.ρ t) :
    ContinuityEquation U.a F.ρ F.p c t :=
  continuityEquation_of_friedmann hG (U.a_ne_zero ht) (U.differentiableAt_a ht)
    (U.differentiableAt_deriv_a ht) hdρ
    (Filter.eventually_of_mem (U.isOpen_I.mem_nhds ht) h.firstOrder) (h.secondOrder t ht)

/-!

## B. The barotropic equation of state and the density scaling law

-/

/-!

### B.1. The equation of state

-/

/-- The pressure `F.p` and the density `F.ρ` of the cosmic fluid `F` obey the equation of state
  `p = w ρ c²` at all times, with equation-of-state parameter `w`, which may depend on time. The
  pressure of a cosmic fluid is any function of time and this is a condition on it, so `w` is the
  ratio `p / (ρ c²)` wherever `ρ ≠ 0`. A
  constant `w`, written `fun _ => w`, is a barotropic equation of state: dust (`w = 0`), radiation
  (`w = 1/3`) and vacuum energy (`w = -1`). Dark-energy models such as the
  Chevallier-Polarski-Linder parametrization let `w` evolve with the scale factor. -/
def _root_.Cosmology.CosmicFluid.EquationOfState (F : CosmicFluid) (w : Time → ℝ)
    (c : SpeedOfLight) : Prop :=
  ∀ t, F.p t = w t * F.ρ t * (c : ℝ) ^ 2

/-- Under the continuity equation with `p = w ρ c²`, `∂ₜ ρ = -3 (1 + w) H ρ`, with `w`
  evaluated at the same time. -/
lemma deriv_of_continuityEquation_eos {a w : Time → ℝ} {F : CosmicFluid} {c : SpeedOfLight}
    {t : Time} (hp : F.EquationOfState w c) (hC : ContinuityEquation a F.ρ F.p c t) :
    ∂ₜ F.ρ t = -3 * (1 + w t) * hubbleConstant a t * F.ρ t := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  unfold ContinuityEquation at hC
  rw [hp t] at hC
  have h : w t * F.ρ t * (c : ℝ) ^ 2 / (c : ℝ) ^ 2 = w t * F.ρ t := by
    field_simp
  rw [h] at hC
  linear_combination hC

/-- Under the barotropic continuity equation, `∂ₜ ρ = -3 (1 + w) H ρ`. -/
lemma deriv_of_continuityEquation_barotropic {a : Time → ℝ} {F : CosmicFluid} {w : ℝ}
    {c : SpeedOfLight} {t : Time} (hp : F.EquationOfState (fun _ => w) c)
    (hC : ContinuityEquation a F.ρ F.p c t) :
    ∂ₜ F.ρ t = -3 * (1 + w) * hubbleConstant a t * F.ρ t :=
  deriv_of_continuityEquation_eos hp hC

/-!

### B.2. The density scaling law

-/

/-- The general solution of the continuity equation with `p = w ρ c²`, on an open interval `S`
  of time: if `f` is an antiderivative of `(1 + w) H` on `S`, then
  `ρ t = ρ t₀ exp(-3 (f t - f t₀))` for `t` and `t₀` in `S`. Each e-fold of expansion dilutes
  the density by the factor `exp(-3 (1 + w))`, with `w` its value at that time. -/
lemma density_eq_of_continuityEquation_eos {a w f : Time → ℝ} {F : CosmicFluid}
    {c : SpeedOfLight} {S : Set Time} (hS : IsOpen S) (hS' : IsPreconnected S)
    (hdρ : DifferentiableOn ℝ F.ρ S) (hdf : DifferentiableOn ℝ f S)
    (hf : ∀ s ∈ S, ∂ₜ f s = (1 + w s) * hubbleConstant a s) (hp : F.EquationOfState w c)
    (hC : ∀ s ∈ S, ContinuityEquation a F.ρ F.p c s) {t t₀ : Time} (ht : t ∈ S)
    (ht₀ : t₀ ∈ S) : F.ρ t = F.ρ t₀ * Real.exp (-3 * (f t - f t₀)) := by
  have hg : DifferentiableOn ℝ (fun s => F.ρ s * Real.exp (3 * f s)) S :=
    hdρ.mul (hdf.const_mul 3).exp
  have hzero : S.EqOn (fderiv ℝ (fun s => F.ρ s * Real.exp (3 * f s))) 0 := by
    intro s hs
    have hR := hasDerivAt_mk_of_differentiableAt (hdρ.differentiableAt (hS.mem_nhds hs))
    have hE := ((hasDerivAt_mk_of_differentiableAt
      (hdf.differentiableAt (hS.mem_nhds hs))).const_mul 3).exp
    have hd : ∂ₜ (fun s => F.ρ s * Real.exp (3 * f s)) s = 0 := by
      refine deriv_eq_of_hasDerivAt ((hR.mul hE).congr_deriv ?_)
      rw [deriv_of_continuityEquation_eos hp (hC s hs), hf s hs]
      ring
    ext1 v
    rw [eq_one_smul v, map_smul, ← Time.deriv_eq, hd, smul_zero]
    rfl
  have h := hS.is_const_of_fderiv_eq_zero hS' hg hzero ht ht₀
  beta_reduce at h
  rw [show -3 * (f t - f t₀) = 3 * f t₀ - 3 * f t by ring, Real.exp_sub]
  have he := (Real.exp_pos (3 * f t)).ne'
  field_simp
  linear_combination h

/-- The density scaling law: under the barotropic continuity equation at all times, with `a`
  and `ρ` differentiable and `a > 0`, `ρ t = ρ t₀ (a t / a t₀)^(-3(1+w))`. This is the general
  solution `density_eq_of_continuityEquation_eos` with the antiderivative `(1 + w) log a` of
  `(1 + w) H`. -/
lemma density_scaling {a : Time → ℝ} {F : CosmicFluid} {w : ℝ} {c : SpeedOfLight}
    (hd1 : Differentiable ℝ a) (hdρ : Differentiable ℝ F.ρ) (hapos : ∀ s, 0 < a s)
    (hp : F.EquationOfState (fun _ => w) c) (hC : ∀ s, ContinuityEquation a F.ρ F.p c s)
    (t t₀ : Time) :
    F.ρ t = F.ρ t₀ * (a t / a t₀) ^ (-(3 * (1 + w))) := by
  have hla : Differentiable ℝ (fun s => Real.log (a s)) := fun s => (hd1 s).log (hapos s).ne'
  rw [density_eq_of_continuityEquation_eos (f := fun s => Real.log (a s) * (1 + w)) isOpen_univ
    isPreconnected_univ hdρ.differentiableOn (hla.mul_const _).differentiableOn
    (fun s _ => by
      rw [Time.deriv_mul_const _ _ (hla s), deriv_log_eq_hubbleConstant (hd1 s) (hapos s).ne']
      ring)
    hp (fun s _ => hC s) trivial trivial,
    Real.rpow_def_of_pos (div_pos (hapos t) (hapos t₀)),
    Real.log_div (hapos t).ne' (hapos t₀).ne']
  congr 2
  ring

/-- Conversely, `ρ = ρ₀ (a / a₀)^(-3(1+w))` satisfies the barotropic continuity equation at
  all times, for `a` differentiable and positive. -/
lemma continuityEquation_of_scaling {a : Time → ℝ} {F : CosmicFluid} {w : ℝ}
    {c : SpeedOfLight} {ρ₀ a₀ : ℝ} (ha₀ : a₀ ≠ 0) (hd1 : Differentiable ℝ a)
    (hapos : ∀ s, 0 < a s) (hρ : F.ρ = fun s => ρ₀ * (a s / a₀) ^ (-(3 * (1 + w))))
    (hp : F.EquationOfState (fun _ => w) c) (t : Time) :
    ContinuityEquation a F.ρ F.p c t := by
  unfold ContinuityEquation
  rw [hp t, hρ]
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  obtain ⟨τ⟩ := t
  have hA := hasDerivAt_mk_of_differentiableAt (hd1 ⟨τ⟩)
  have hx : a ⟨τ⟩ / a₀ ≠ 0 := div_ne_zero (hapos ⟨τ⟩).ne' ha₀
  have hP := ((hA.div_const a₀).rpow_const (p := -(3 * (1 + w))) (Or.inl hx)).const_mul ρ₀
  have hd : ∂ₜ (fun s : Time => ρ₀ * (a s / a₀) ^ (-(3 * (1 + w)))) ⟨τ⟩
      = ρ₀ * (∂ₜ a ⟨τ⟩ / a₀ * -(3 * (1 + w)) * (a ⟨τ⟩ / a₀) ^ (-(3 * (1 + w)) - 1)) :=
    deriv_comp_toRealCLE_of_hasDerivAt (fun σ => ρ₀ * (a ⟨σ⟩ / a₀) ^ (-(3 * (1 + w)))) ⟨τ⟩ _ hP
  unfold hubbleConstant
  rw [hd, Real.rpow_sub_one hx]
  have ha := (hapos ⟨τ⟩).ne'
  field_simp
  ring

/-!

### B.3. Dust, radiation and vacuum energy

-/

/-- Dust, `w = 0`: `ρ ∝ a⁻³`. -/
lemma density_scaling_dust {a : Time → ℝ} {F : CosmicFluid} {c : SpeedOfLight}
    (hd1 : Differentiable ℝ a) (hdρ : Differentiable ℝ F.ρ) (hapos : ∀ s, 0 < a s)
    (hp : F.EquationOfState (fun _ => 0) c) (hC : ∀ s, ContinuityEquation a F.ρ F.p c s)
    (t t₀ : Time) :
    F.ρ t = F.ρ t₀ * (a t₀ / a t) ^ 3 := by
  rw [density_scaling hd1 hdρ hapos hp hC t t₀]
  have hx : 0 < a t / a t₀ := div_pos (hapos t) (hapos t₀)
  rw [show -(3 * (1 + (0 : ℝ))) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast, ← inv_pow, inv_div]

/-- Radiation, `w = 1/3`: `ρ ∝ a⁻⁴`. -/
lemma density_scaling_radiation {a : Time → ℝ} {F : CosmicFluid} {c : SpeedOfLight}
    (hd1 : Differentiable ℝ a) (hdρ : Differentiable ℝ F.ρ) (hapos : ∀ s, 0 < a s)
    (hp : F.EquationOfState (fun _ => 1 / 3) c) (hC : ∀ s, ContinuityEquation a F.ρ F.p c s)
    (t t₀ : Time) :
    F.ρ t = F.ρ t₀ * (a t₀ / a t) ^ 4 := by
  rw [density_scaling hd1 hdρ hapos hp hC t t₀]
  have hx : 0 < a t / a t₀ := div_pos (hapos t) (hapos t₀)
  rw [show -(3 * (1 + (1 / 3 : ℝ))) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_natCast, ← inv_pow, inv_div]

/-- Vacuum energy, `w = -1`: `ρ` is constant. -/
lemma density_scaling_vacuum {a : Time → ℝ} {F : CosmicFluid} {c : SpeedOfLight}
    (hd1 : Differentiable ℝ a) (hdρ : Differentiable ℝ F.ρ) (hapos : ∀ s, 0 < a s)
    (hp : F.EquationOfState (fun _ => -1) c) (hC : ∀ s, ContinuityEquation a F.ρ F.p c s)
    (t t₀ : Time) :
    F.ρ t = F.ρ t₀ := by
  rw [density_scaling hd1 hdρ hapos hp hC t t₀,
    show -(3 * (1 + (-1 : ℝ))) = 0 by norm_num, Real.rpow_zero, mul_one]

/-!

### B.4. The Chevallier-Polarski-Linder equation of state

The Chevallier-Polarski-Linder (CPL) parametrization is a two-parameter model of dynamical dark
energy, in which the equation-of-state parameter is linear in the scale factor,
`w = w₀ + wₐ (1 - a / a₀)`. Here `a₀` is a reference value of the scale factor, usually its value
today, so that `w = w₀` today and `w → w₀ + wₐ` at early times. With `wₐ = 0` it is a constant
equation of state, `w₀ = -1` being vacuum energy.

-/

/-- The Chevallier-Polarski-Linder (CPL) equation-of-state parameter `w = w₀ + wₐ (1 - a / a₀)`,
  linear in the scale factor `a`, with `a₀` a reference value of the scale factor. -/
noncomputable def cplEquationOfStateParameter (w₀ wₐ a₀ : ℝ) (a : Time → ℝ) : Time → ℝ :=
  fun t => w₀ + wₐ * (1 - a t / a₀)

/-- At the reference time, when `a` equals the reference value `a₀ = a(t₀)`, the CPL
  equation-of-state parameter is `w₀`. -/
lemma cplEquationOfStateParameter_self {w₀ wₐ : ℝ} {a : Time → ℝ} {t₀ : Time} (ha : a t₀ ≠ 0) :
    cplEquationOfStateParameter w₀ wₐ (a t₀) a t₀ = w₀ := by
  simp [cplEquationOfStateParameter, div_self ha]

/-- With `wₐ = 0`, the CPL equation of state is the constant equation of state `w₀`. -/
lemma equationOfState_cplEquationOfStateParameter_zero_iff {F : CosmicFluid} {w₀ a₀ : ℝ}
    {a : Time → ℝ} {c : SpeedOfLight} :
    F.EquationOfState (cplEquationOfStateParameter w₀ 0 a₀ a) c ↔
      F.EquationOfState (fun _ => w₀) c := by
  simp [CosmicFluid.EquationOfState, cplEquationOfStateParameter]

/-- The function `(1 + w₀ + wₐ) log a - wₐ a / a₀`, an antiderivative of `(1 + w) H` for the CPL
  equation of state (`deriv_cplAntiderivative`). -/
noncomputable def cplAntiderivative (w₀ wₐ a₀ : ℝ) (a : Time → ℝ) : Time → ℝ :=
  fun s => (1 + w₀ + wₐ) * Real.log (a s) - wₐ * a s / a₀

/-- The time derivative of `cplAntiderivative` is `(1 + w) H`, with `w` the CPL
  equation-of-state parameter. -/
lemma deriv_cplAntiderivative {a : Time → ℝ} {w₀ wₐ a₀ : ℝ} {t : Time}
    (ha : DifferentiableAt ℝ a t) (haz : a t ≠ 0) :
    ∂ₜ (cplAntiderivative w₀ wₐ a₀ a) t =
      (1 + cplEquationOfStateParameter w₀ wₐ a₀ a t) * hubbleConstant a t := by
  have hA := hasDerivAt_mk_of_differentiableAt ha
  have hF := ((HasDerivAt.log hA haz).const_mul (1 + w₀ + wₐ)).sub
    ((hA.const_mul wₐ).div_const a₀)
  rw [deriv_eq_of_hasDerivAt hF, cplEquationOfStateParameter, hubbleConstant]
  field_simp
  ring

/-- The density of a CPL fluid on an open interval `S` of time on which `a > 0`: under its
  continuity equation, `ρ t = ρ t₀ (a t / a t₀)^(-3(1+w₀+wₐ)) exp(3 wₐ (a t - a t₀) / a₀)`. The
  density dilutes as a power law with the early-time parameter `w₀ + wₐ`, corrected by the
  exponential factor as `w` evolves towards `w₀`. -/
lemma density_eq_of_cplEquationOfStateParameter {a : Time → ℝ} {F : CosmicFluid} {w₀ wₐ a₀ : ℝ}
    {c : SpeedOfLight} {S : Set Time} (hS : IsOpen S) (hS' : IsPreconnected S)
    (ha_diff : DifferentiableOn ℝ a S)
    (hdρ : DifferentiableOn ℝ F.ρ S) (hapos : ∀ s ∈ S, 0 < a s)
    (hp : F.EquationOfState (cplEquationOfStateParameter w₀ wₐ a₀ a) c)
    (hC : ∀ s ∈ S, ContinuityEquation a F.ρ F.p c s) {t t₀ : Time} (ht : t ∈ S) (ht₀ : t₀ ∈ S) :
    F.ρ t = F.ρ t₀ * (a t / a t₀) ^ (-(3 * (1 + w₀ + wₐ))) *
      Real.exp (3 * wₐ * (a t - a t₀) / a₀) := by
  have hdf : DifferentiableOn ℝ (cplAntiderivative w₀ wₐ a₀ a) S := fun s hs => by
    have h := ha_diff.differentiableAt (hS.mem_nhds hs)
    have := h.log (hapos s hs).ne'
    exact DifferentiableAt.differentiableWithinAt (by unfold cplAntiderivative; fun_prop)
  rw [density_eq_of_continuityEquation_eos hS hS' hdρ hdf
    (fun s hs => deriv_cplAntiderivative (ha_diff.differentiableAt (hS.mem_nhds hs))
      (hapos s hs).ne') hp hC ht ht₀,
    Real.rpow_def_of_pos (div_pos (hapos t ht) (hapos t₀ ht₀)),
    Real.log_div (hapos t ht).ne' (hapos t₀ ht₀).ne', mul_assoc, ← Real.exp_add]
  congr 2
  unfold cplAntiderivative
  ring

/-!

## C. The cosmological constant as a fluid

The density `cosmologicalConstantDensity` and the pressure `cosmologicalConstantPressure` of the
cosmological constant, and the cosmic fluid `CosmicFluid.addCosmologicalConstant` with the
cosmological constant folded in, are defined in `Physlib.Cosmology.FLRW.Basic`.

-/

/-- The first-order Friedmann equation with `Λ` is the first-order Friedmann equation without
  `Λ` for the density `ρ + ρ_Λ`. -/
lemma firstOrderFriedmann_iff_lambdaFluid {a ρ : Time → ℝ} {k Λ G : ℝ} {c : SpeedOfLight}
    {t : Time} (hG : G ≠ 0) :
    FirstOrderFriedmann a ρ k Λ G c t ↔
      FirstOrderFriedmann a (fun s => ρ s + cosmologicalConstantDensity Λ G c) k 0 G c t := by
  unfold FirstOrderFriedmann cosmologicalConstantDensity
  have hπ := Real.pi_ne_zero
  have key : 8 * π * G / 3 * ρ t - k * (c : ℝ) ^ 2 / a t ^ 2 + Λ * (c : ℝ) ^ 2 / 3
      = 8 * π * G / 3 * (ρ t + Λ * (c : ℝ) ^ 2 / (8 * π * G)) - k * (c : ℝ) ^ 2 / a t ^ 2
        + 0 * (c : ℝ) ^ 2 / 3 := by
    field_simp
    ring
  rw [key]

/-- The second-order Friedmann equation with `Λ` is the second-order Friedmann equation
  without `Λ` for the density `ρ + ρ_Λ` and the pressure `p + p_Λ`. -/
lemma secondOrderFriedmann_iff_lambdaFluid {a ρ p : Time → ℝ} {Λ G : ℝ} {c : SpeedOfLight}
    {t : Time} (hG : G ≠ 0) :
    SecondOrderFriedmann a ρ p Λ G c t ↔
      SecondOrderFriedmann a (fun s => ρ s + cosmologicalConstantDensity Λ G c)
        (fun s => p s + cosmologicalConstantPressure Λ G c) 0 G c t := by
  have hc : (c : ℝ) ≠ 0 := c.val_ne_zero
  unfold SecondOrderFriedmann cosmologicalConstantPressure cosmologicalConstantDensity
  have hπ := Real.pi_ne_zero
  have key : -(4 * π * G / 3) * (ρ t + 3 * p t / (c : ℝ) ^ 2) + Λ * (c : ℝ) ^ 2 / 3
      = -(4 * π * G / 3) * (ρ t + Λ * (c : ℝ) ^ 2 / (8 * π * G)
        + 3 * (p t + -(Λ * (c : ℝ) ^ 2 / (8 * π * G)) * (c : ℝ) ^ 2) / (c : ℝ) ^ 2)
        + 0 * (c : ℝ) ^ 2 / 3 := by
    field_simp
    ring
  rw [key]

/-- The cosmological constant obeys the barotropic equation of state with `w = -1`:
  `p_Λ = -ρ_Λ c²`. -/
lemma equationOfState_cosmologicalConstant (Λ G : ℝ) (c : SpeedOfLight) :
    (CosmicFluid.empty.addCosmologicalConstant Λ G c).EquationOfState (fun _ => -1) c := by
  intro t
  simp only [CosmicFluid.empty, CosmicFluid.addCosmologicalConstant,
    cosmologicalConstantPressure, zero_add]
  ring

/-!

## D. Remaining TODO items

-/

TODO "Define the perfect-fluid stress-energy tensor
  `T_{μν} = (ρ + P/c²) u_μ u_ν + P g_{μν}` for the FLRW metric."

TODO "Derive the non-independence of the two Friedmann equations and the continuity equation
  (`continuityEquation_of_friedmann`, `secondOrderFriedmann_of_continuityEquation`) from the
  contracted Bianchi identity `∇_ν Gᵘᵛ = 0`, once the FLRW metric is defined."

TODO "Relate `ContinuityEquation` to fluid dynamics: for the Hubble flow `u = H x` on `Space 3`
  with homogeneous `ρ` and `p`, one has `∇ ⬝ u = 3 H` and `∇ ⬝ (ρ u) = 3 H ρ`, so that
  `ContinuityEquation a ρ p c` is the fluid energy equation
  `∂ₜ ρ + ∇ ⬝ (ρ u) + (p / c²) ∇ ⬝ u = 0` (Newtonian cosmology with pressure). This needs an
  energy equation in `Physlib.FluidDynamics` first, which currently has only the mass equation
  `FluidFlow.ClassicalContinuityEquation`, without the pressure work term."

end Cosmology.FLRW.FriedmannEquation
