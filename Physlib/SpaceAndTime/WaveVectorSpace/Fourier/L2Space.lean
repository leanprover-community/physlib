/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/
module

public import Physlib.SpaceAndTime.WaveVectorSpace.Fourier.SchwartzMap
public import Physlib.Meta.Informal.SemiFormal
/-!

# Fourier transforms between `L²(Space d, E)` and `L²(WaveVectorSpace d, E)`

## i. Overview

In this module are defined two versions of the Fourier transform between the $L^2$ spaces
`Space d →₂[volume] E` and `WaveVectorSpace d →₂[volume] E`. The first is the continuous linear
equivalence `fourierL2` (depending on two parameters `a : ℝ` and `b : ℝˣ`) obtained
by extending the Fourier transform between the corresponding Schwartz spaces along `toLpCLM`.
The norm of an $L^2$ function and of its Fourier transform are related by a multiplicative
constant depending on `a`. For `a = 0` the constant is one and the Fourier transform is upgraded
to the linear isometry equivalence `fourierL2ₗᵢ`, depending only on the parameter `b : ℝˣ`.

## ii. Key results

- `fourierL2` : The Fourier transform between $L^2$ spaces as a continuous linear equivalence,
  depending on two parameters `a : ℝ` and `b : ℝˣ`.
- `norm_fourierL2_map`/`norm_fourierL2_symm_map` : The norms of an $L^2$ function and its
  (inverse) Fourier transform are equal up to a multiplicative constant depending on `a`.
- `fourierL2ₗᵢ` : The Fourier transform between $L^2$ spaces as a linear isometry equivalence,
  depending on the parameter `b : ℝˣ`.

## iii. Table of contents

- A. As a continuous linear equivalence
  - A.1. a.e.-equality with Fourier integrals
  - A.2. Inner products & norms
- B. As a linear isometry equivalence

## iv. References

-/

@[expose] public section

variable {d : ℕ}

namespace WaveVectorSpace

noncomputable section FourierL2

open MeasureTheory SchwartzMap
open scoped Real

variable (a : ℝ) (b : ℝˣ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-!
## A. As a continuous linear equivalence
-/

/-- The Fourier transform between L2 spaces as a continuous linear equivalence. -/
def fourierL2 : (Space d →₂[volume] E) ≃L[ℂ] WaveVectorSpace d →₂[volume] E :=
  (fourierSchwartzEquiv (d := d) a b ℂ (E := E)).extend
    (toLpCLM ℂ (E := Space d) E 2 volume).toLinearMap
    (toLpCLM ℂ (E := WaveVectorSpace d) E 2 volume).toLinearMap
    (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    ⟨(2 * π) ^ (a * d / 2), by simp [fourierSchwartzEquiv_apply]⟩
    (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    ⟨(2 * π) ^ (-a * d / 2), by simp [fourierSchwartzEquiv_symm_apply]⟩

@[simp]
lemma fourierL2_toL2_eq (f : 𝓢(Space d, E)) :
    fourierL2 a b (f.toLp 2) = (fourierSchwartz a b ℂ f).toLp 2 :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ _

@[simp]
lemma fourierL2_symm_toL2_eq (g : 𝓢(WaveVectorSpace d, E)) :
    (fourierL2 a b).symm (g.toLp 2) = (fourierSchwartzInv a b ℂ g).toLp 2 :=
  LinearEquiv.extend_symm_eq _ _ _ _ _ _ _ _

/-!
### A.1. a.e.-equality with Fourier integrals
-/

/-- The Fourier transform of an L2 function of `Space` a.e. agrees with its Fourier integral. -/
semiformal_result "L2-ae-eq1" coe_fourierL2_ae_eq (f : Space d →₂[volume] E) :
    fourierL2 a b f =ᵐ[volume] fourierIntegral a b f

/-- The Fourier transform of an L2 function of `WaveVectorSpace`
a.e. agrees with its inverse Fourier integral. -/
semiformal_result "L2-ae-eq2" coe_fourierL2_symm_ae_eq (g : WaveVectorSpace d →₂[volume] E) :
    (fourierL2 a b).symm g =ᵐ[volume] fourierIntegralInv a b g

/-!
### A.2. Inner products & norms
-/

section InnerProducts

open scoped InnerProductSpace

lemma inner_fourierL2_fourierL2 (f₁ f₂ : Space d →₂[volume] E) :
    ⟪fourierL2 a b f₁, fourierL2 a b f₂⟫_ℂ = (2 * π) ^ (a * d) • ⟪f₁, f₂⟫_ℂ := by
  revert f₁ f₂
  apply congrFun₂
  apply (denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).equalizer (by fun_prop) (by fun_prop)
  funext f₁
  apply (denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).equalizer (by fun_prop) (by fun_prop)
  simp [Function.comp_def]

lemma inner_fourierL2_symm_fourierL2_symm (g₁ g₂ : WaveVectorSpace d →₂[volume] E) :
    ⟪(fourierL2 a b).symm g₁, (fourierL2 a b).symm g₂⟫_ℂ = (2 * π) ^ (-a * d) • ⟪g₁, g₂⟫_ℂ := by
  revert g₁ g₂
  apply congrFun₂
  apply (denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).equalizer (by fun_prop) (by fun_prop)
  funext g₁
  apply (denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).equalizer (by fun_prop) (by fun_prop)
  simp [Function.comp_def]

@[simp]
lemma norm_fourierL2_map (f : Space d →₂[volume] E) :
    ‖fourierL2 a b f‖ = (2 * π) ^ (a * d / 2) * ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by bound)).mp
  simp_rw [mul_pow, @norm_sq_eq_re_inner ℂ, inner_fourierL2_fourierL2]
  simp [← Real.rpow_mul_natCast, Real.two_pi_pos.le]

@[simp]
lemma norm_fourierL2_symm_map (g : WaveVectorSpace d →₂[volume] E) :
    ‖(fourierL2 a b).symm g‖ = (2 * π) ^ (-a * d / 2) * ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by bound)).mp
  simp_rw [mul_pow, @norm_sq_eq_re_inner ℂ, inner_fourierL2_symm_fourierL2_symm]
  simp [← Real.rpow_mul_natCast, Real.two_pi_pos.le]

end InnerProducts

/-!
## B. As a linear isometry equivalence
-/

/-- The Fourier transform between L2 spaces as a linear isometry equivalence. -/
def fourierL2ₗᵢ : (Space d →₂[volume] E) ≃ₗᵢ[ℂ] WaveVectorSpace d →₂[volume] E :=
  (fourierSchwartzEquiv (d := d) 0 b ℂ (E := E)).extendOfIsometry
    (toLpCLM ℂ (E := Space d) E 2 volume).toLinearMap
    (toLpCLM ℂ (E := WaveVectorSpace d) E 2 volume).toLinearMap
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (by simp [fourierSchwartzEquiv_apply])

@[simp]
lemma fourierL2ₗᵢ_toL2_eq (f : 𝓢(Space d, E)) :
    fourierL2ₗᵢ b (f.toLp 2) = (fourierSchwartzEquiv 0 b ℂ f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ _

@[simp]
lemma fourierL2ₗᵢ_symm_toL2_eq (g : 𝓢(WaveVectorSpace d, E)):
    (fourierL2ₗᵢ b).symm (g.toLp 2) = (fourierSchwartzEquiv 0 b ℂ |>.symm g).toLp 2 :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ _

@[simp]
lemma toContinuousLinearEquiv_fourierL2ₗᵢ :
    (fourierL2ₗᵢ (d := d) b (E := E)).toContinuousLinearEquiv = fourierL2 0 b :=
  rfl

end FourierL2

end WaveVectorSpace
