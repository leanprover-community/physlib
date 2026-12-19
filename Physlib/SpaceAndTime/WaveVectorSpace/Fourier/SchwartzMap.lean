/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/
module

public import Physlib.SpaceAndTime.WaveVectorSpace.Fourier.Basic
/-!

# Fourier transforms between `𝓢(Space d, E)` and `𝓢(WaveVectorSpace d, E)`

## i. Overview

In this module are defined the Fourier transforms between the Schwartz spaces `𝓢(Space d, E)`
and `𝓢(WaveVectorSpace d, E)`. These depend on two parameters `a : ℝ` and `b : ℝˣ` so as to agree
with `fourierIntegral` and `fourierIntegralInv`.

## ii. Key results

- `fourierSchwartz` : The Fourier transform on Schwartz spaces as a continuous linear map,
  depending on two parameters `a : ℝ` and `b : ℝˣ`.
- `fourierSchwartzInv` : The inverse Fourier transform on Schwartz spaces as a continuous
  linear map, depending on two parameters `a : ℝ` and `b : ℝˣ`.
- `coe_fourierSchwartz`/`coe_fourierSchwartzInv` : The Fourier transform of a Schwartz map
  agrees with the Fourier integral of its coercion to a function, and similarly for the inverse
  Fourier transform. In particular, the parametrizations in terms of `a` and `b` are the same.
- `fourierSchwartzInv_fourierSchwartz_eq`/`fourierSchwartz_fourierSchwartzInv_eq` :
  The Fourier inversion formulae for `fourierSchwartz` and `fourierSchwartzInv`.
- `fourierSchwartzEquiv` : The Fourier transform and its inverse between the Schwartz spaces
  `𝓢(Space d, E)` and `𝓢(WaveVectorSpace d, E)` bundled as a continuous linear equivalence
  when `E` is a complete space.
- `norm_fourierSchwartz_toL2_eq`/`norm_fourierSchwartzInv_toL2_eq` : Parseval's identity
  for `fourierSchwartz` and `fourierSchwartzInv`, expressed in terms of the L2 norm.

## iii. Table of contents

- A. Fourier transforms
  - A.1. As continuous linear maps
  - A.2. Basic properties
  - A.3. Inversion
  - A.4. As a continuous linear equivalence
- B. Integration
- C. ToL2

## iv. References

-/

@[expose] public section

variable {d : ℕ}

namespace WaveVectorSpace

/-!
## A. Fourier transforms
-/

noncomputable section Schwartz

open MeasureTheory SchwartzMap
open scoped FourierTransform Real

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

variable (a : ℝ) (b : ℝˣ)
  (𝕜 : Type*) [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace 𝕜 E] [SMulCommClass ℂ 𝕜 E]
  (f : 𝓢(Space d, E)) (g : 𝓢(WaveVectorSpace d, E)) (x : Space d) (k : WaveVectorSpace d)

/-!
### A.1. As continuous linear maps
-/

/-- The Fourier transform between Schwartz spaces as a continuous linear map. -/
def fourierSchwartz : 𝓢(Space d, E) →L[𝕜] 𝓢(WaveVectorSpace d, E) :=
  let c : ℝˣ := .mk (-(b / (2 * π))) (-(2 * π / b)) (by norm_num) (by norm_num)
  (|b.val| / (2 * π) ^ (1 - a)) ^ (d / 2 : ℝ)
    • compCLMOfContinuousLinearEquiv 𝕜 (basis.repr.toContinuousLinearEquiv.trans <| .smulLeft c)
      ∘L FourierTransform.fourierCLM 𝕜 𝓢(ℝᵈ, E)
      ∘L compCLMOfContinuousLinearEquiv 𝕜 Space.basis.repr.toContinuousLinearEquiv.symm

lemma coe_fourierSchwartz : fourierSchwartz a b 𝕜 f = fourierIntegral a b f := by
  ext
  simp [fourierSchwartz, fourierIntegral_eq_smul_fourier_comp, fourier_coe]

lemma fourierSchwartz_apply : fourierSchwartz a b 𝕜 f k = fourierIntegral a b f k :=
  congrFun (coe_fourierSchwartz a b 𝕜 f) k

/-- The inverse Fourier transform between Schwartz spaces as a continuous linear map. -/
def fourierSchwartzInv : 𝓢(WaveVectorSpace d, E) →L[𝕜] 𝓢(Space d, E) :=
  let c : ℝˣ := .mk (-(b / (2 * π))) (-(2 * π / b)) (by norm_num) (by norm_num)
  (|b.val| / (2 * π) ^ (1 + a)) ^ (d / 2 : ℝ)
    • compCLMOfContinuousLinearEquiv 𝕜
        (Space.basis.repr.toContinuousLinearEquiv.trans <| .smulLeft c)
      ∘L FourierTransform.fourierInvCLM 𝕜 𝓢(ℝᵈ, E)
      ∘L compCLMOfContinuousLinearEquiv 𝕜 basis.repr.toContinuousLinearEquiv.symm

lemma coe_fourierSchwartzInv : fourierSchwartzInv a b 𝕜 g = fourierIntegralInv a b g := by
  ext
  simp [fourierSchwartzInv, fourierIntegralInv_eq_smul_fourierInv_comp, fourierInv_coe]

lemma fourierSchwartzInv_apply : fourierSchwartzInv a b 𝕜 g x = fourierIntegralInv a b g x :=
  congrFun (coe_fourierSchwartzInv a b 𝕜 g) x

/-!
### A.2. Basic properties

Basic properties about (inverse) Fourier integrals of Schwartz maps
can be inferred from `coe_fourierSchwartz` and `coe_fourierTransfromInvCLM`.
-/

section

include 𝕜

@[fun_prop]
lemma continuous_fourierIntegral_coe_of_schwartzMap : Continuous (fourierIntegral a b f) :=
  coe_fourierSchwartz a b 𝕜 f ▸ (fourierSchwartz a b 𝕜 f).continuous

@[fun_prop]
lemma continuous_fourierIntegralInv_coe_of_schwartzMap : Continuous (fourierIntegralInv a b g) :=
  coe_fourierSchwartzInv a b 𝕜 g ▸ (fourierSchwartzInv a b 𝕜 g).continuous

@[fun_prop]
lemma differentiable_fourierIntegral_coe_of_schwartzMap :
    Differentiable ℝ (fourierIntegral a b f) :=
  coe_fourierSchwartz a b 𝕜 f ▸ (fourierSchwartz a b 𝕜 f).differentiable

@[fun_prop]
lemma differentiable_fourierIntegralInv_coe_of_schwartzMap :
    Differentiable ℝ (fourierIntegralInv a b g) :=
  coe_fourierSchwartzInv a b 𝕜 g ▸ (fourierSchwartzInv a b 𝕜 g).differentiable

@[fun_prop]
lemma smooth_fourierIntegral_coe_of_schwartzMap (n : ℕ∞) : ContDiff ℝ n (fourierIntegral a b f) :=
  coe_fourierSchwartz a b 𝕜 f ▸ (fourierSchwartz a b 𝕜 f).smooth n

@[fun_prop]
lemma smooth_fourierIntegralInv_coe_of_schwartzMap (n : ℕ∞) :
    ContDiff ℝ n (fourierIntegralInv a b g) :=
  coe_fourierSchwartzInv a b 𝕜 g ▸ (fourierSchwartzInv a b 𝕜 g).smooth n

@[fun_prop]
lemma integrable_fourierIntegral_coe_of_schwartzMap : Integrable (fourierIntegral a b f) :=
  coe_fourierSchwartz a b 𝕜 f ▸ (fourierSchwartz a b 𝕜 f).integrable

@[fun_prop]
lemma integrable_fourierIntegralInv_coe_of_schwartzMap : Integrable (fourierIntegralInv a b g) :=
  coe_fourierSchwartzInv a b 𝕜 g ▸ (fourierSchwartzInv a b 𝕜 g).integrable

@[fun_prop]
lemma integrable_pow_mul_fourierIntegral_coe_of_schwartzMap (n : ℕ) :
    Integrable (fun k ↦ ‖k‖ ^ n * ‖fourierIntegral a b f k‖) :=
  coe_fourierSchwartz a b 𝕜 f ▸ (fourierSchwartz a b 𝕜 f).integrable_pow_mul _ n

@[fun_prop]
lemma integrable_pow_mul_fourierIntegralInv_coe_of_schwartzMap (n : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ n * ‖fourierIntegralInv a b g x‖) :=
  coe_fourierSchwartzInv a b 𝕜 g ▸ (fourierSchwartzInv a b 𝕜 g).integrable_pow_mul _ n

end

/-!
### A.3. Inversion
-/

/-- The Fourier inversion formula: `𝓕⁻ (𝓕 f) = f` for `f : 𝓢(Space d, E)`. -/
@[simp]
lemma fourierSchwartzInv_fourierSchwartz_eq [CompleteSpace E] :
    fourierSchwartzInv a b 𝕜 (fourierSchwartz a b 𝕜 f) = f := by
  ext
  simp [fourierSchwartzInv_apply, coe_fourierSchwartz, f.continuous, f.integrable,
    fourierIntegralInv_fourierIntegral_eq, integrable_fourierIntegral_coe_of_schwartzMap a b 𝕜]

/-- The Fourier inversion formula: `𝓕 (𝓕⁻ g) = g` for `g : 𝓢(WaveVectorSpace d, E)`. -/
@[simp]
lemma fourierSchwartz_fourierSchwartzInv_eq [CompleteSpace E] :
    fourierSchwartz a b 𝕜 (fourierSchwartzInv a b 𝕜 g) = g := by
  ext
  simp [fourierSchwartz_apply, coe_fourierSchwartzInv, g.continuous, g.integrable,
    fourierIntegral_fourierIntegralInv_eq, integrable_fourierIntegralInv_coe_of_schwartzMap a b 𝕜]

/-!
### A.4. As a continuous linear equivalence
-/

section CLE

variable [CompleteSpace E]

/-- The Fourier transform between Schwartz spaces as a continuous linear equivalence. -/
def fourierSchwartzEquiv : 𝓢(Space d, E) ≃L[𝕜] 𝓢(WaveVectorSpace d, E) :=
  .ofContinuousLinearMap (fourierSchwartz a b 𝕜) (fourierSchwartzInv a b 𝕜) (by ext; simp)
    (by ext; simp)

lemma fourierSchwartzEquiv_apply : fourierSchwartzEquiv a b 𝕜 f = fourierSchwartz a b 𝕜 f := rfl

lemma fourierSchwartzEquiv_symm_apply :
    (fourierSchwartzEquiv a b 𝕜).symm g = fourierSchwartzInv a b 𝕜 g := rfl

end CLE

open scoped InnerProductSpace

variable
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (f₁ f₂ : 𝓢(Space d, F)) (g₁ g₂ : 𝓢(WaveVectorSpace d, F))

/-!
## B. Integration
-/

@[simp]
lemma integral_inner_fourierSchwartz_fourierSchwartz :
    ∫ k, ⟪fourierSchwartz a b ℂ f₁ k, fourierSchwartz a b ℂ f₂ k⟫_ℂ
      = (2 * π) ^ (a * d) • ∫ x, ⟪f₁ x, f₂ x⟫_ℂ := by
  simp only [fourierSchwartz_apply, integrable_fourierIntegral_coe_of_schwartzMap a b ℂ,
    integral_inner_fourierIntegral_left, fourierIntegralInv_fourierIntegral_eq,
    f₁.integrable, f₂.continuous, f₂.integrable]

@[simp]
lemma integral_inner_fourierSchwartzInv_fourierSchwartzInv :
    ∫ x, ⟪fourierSchwartzInv a b ℂ g₁ x, fourierSchwartzInv a b ℂ g₂ x⟫_ℂ
      = (2 * π) ^ (-a * d) • ∫ k, ⟪g₁ k, g₂ k⟫_ℂ := by
  simp only [fourierSchwartzInv_apply, integrable_fourierIntegralInv_coe_of_schwartzMap a b ℂ,
    integral_inner_fourierIntegralInv_left, fourierIntegral_fourierIntegralInv_eq,
    g₁.integrable, g₂.continuous, g₂.integrable]

/-!
## C. ToL2
-/

lemma inner_fourierSchwartz_toL2_eq :
    ⟪(fourierSchwartz a b ℂ f₁).toLp 2, (fourierSchwartz a b ℂ f₂).toLp 2⟫_ℂ
      = (2 * π) ^ (a * d) • ⟪f₁.toLp 2, f₂.toLp 2⟫_ℂ := by
  simp

lemma inner_fourierSchwartzInv_toL2_eq :
    ⟪(fourierSchwartzInv a b ℂ g₁).toLp 2, (fourierSchwartzInv a b ℂ g₂).toLp 2⟫_ℂ
      = (2 * π) ^ (-a * d) • ⟪g₁.toLp 2, g₂.toLp 2⟫_ℂ := by
  simp

@[simp]
lemma norm_fourierSchwartz_toL2_eq :
    ‖(fourierSchwartz a b ℂ f₁).toLp 2‖ = (2 * π) ^ (a * d / 2) * ‖f₁.toLp 2‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by bound)).mp
  simp_rw [mul_pow, @norm_sq_eq_re_inner ℂ, inner_fourierSchwartz_toL2_eq]
  simp [← Real.rpow_mul_natCast, Real.two_pi_pos.le]

@[simp]
lemma norm_fourierSchwartzInv_toL2_eq :
    ‖(fourierSchwartzInv a b ℂ g₁).toLp 2‖ = (2 * π) ^ (-a * d / 2) * ‖g₁.toLp 2‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by bound)).mp
  simp_rw [mul_pow, @norm_sq_eq_re_inner ℂ, inner_fourierSchwartzInv_toL2_eq]
  simp [← Real.rpow_mul_natCast, Real.two_pi_pos.le]

end Schwartz

end WaveVectorSpace
