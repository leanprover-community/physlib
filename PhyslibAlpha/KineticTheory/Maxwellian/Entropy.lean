/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.VelocityEnsemble
public import PhyslibAlpha.KineticTheory.VelocityDistribution.Entropy
public import PhyslibAlpha.KineticTheory.VelocityDistribution.RelativeEntropy
/-!

# The entropy of the Maxwellian

The Maxwellian has the largest entropy at fixed density, momentum and energy.

## i. Overview

Among the velocity distributions with given density, mean velocity and pressure, the Maxwellian is
the unique one of maximal entropy. At a given density the mean velocity determines the momentum, and
the mean velocity and the pressure together determine the kinetic energy, by
`VelocityDistribution.kineticEnergyDensity_eq`. The constraints are therefore the quantities that
collisions conserve. Collisions never decrease the entropy, and the Maxwellian is the state in which
it cannot increase further.

The logarithm of a Maxwellian is a quadratic function of the velocity, so that its mean is the same
for all distributions with the same density, mean velocity and pressure. The entropy of the
Maxwellian therefore exceeds that of another such distribution by `k_B` times the relative entropy,
which is not negative.

Physlib proves the maximum entropy principle for the canonical ensemble with finitely many
microstates and a given mean energy, as `CanonicalEnsemble.maximum_entropy_principle`. Here the
velocity is continuous, the density and the mean velocity are given as well, and the maximizer is
shown to be unique. The entropy density of the Maxwellian is related to the differential entropy of
Physlib's canonical ensemble by `entropyDensity_maxwellian_eq_differentialEntropy`.

## ii. Key results

- `KineticTheory.VelocityDistribution.entropyDensity_maxwellian` : The entropy density of a
  Maxwellian.
- `KineticTheory.VelocityDistribution.entropyDensity_maxwellian_eq_differentialEntropy` : Its
  relation to the canonical ensemble.
- `KineticTheory.VelocityDistribution.entropyDensity_le_entropyDensity_maxwellian` : The Maxwellian
  maximizes the entropy.
- `KineticTheory.VelocityDistribution.entropyDensity_eq_entropyDensity_maxwellian_iff` : The
  Maxwellian is the unique maximizer.

## iii. Table of contents

- A. The logarithm of a Maxwellian
- B. The entropy density of a Maxwellian
- C. The Maxwellian maximizes the entropy

## iv. References

* S. Chapman and T. G. Cowling, The Mathematical Theory of Non-Uniform Gases, third edition,
  Cambridge University Press, 1970: the Maxwellian state, equation (4.1,9) on page 68, and the
  entropy `S = -k H` of a gas, equation (4.2,1) on pages 78 and 79. [ref: chapman_cowling_1970]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory

namespace VelocityDistribution

/-!

## A. The logarithm of a Maxwellian

-/

variable {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature} {n f₀ : ℝ}
  {u : EuclideanSpace ℝ (Fin 3)} {f : VelocityDistribution}
include hm

/-- The logarithm of a Maxwellian is a quadratic function of the velocity. -/
lemma log_maxwellian_div (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (v : EuclideanSpace ℝ (Fin 3)) : Real.log (maxwellian m kB T n u v / f₀) =
      Real.log (n / (√Real.pi * thermalSpeed m kB T) ^ 3 / f₀) -
        ‖v - u‖ ^ 2 / thermalSpeed m kB T ^ 2 := by
  have h := thermalSpeed_pos hm kB T hT
  rw [maxwellian_apply, mul_div_right_comm, Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_exp, ← sub_eq_add_neg]

/-- The logarithm of a Maxwellian is integrable with the weight of a distribution function of finite
density and energy. -/
private lemma integrable_mul_log_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) :
    Integrable fun v => f v * Real.log (maxwellian m kB T n u v / f₀) := by
  simp only [log_maxwellian_div hm kB hT hn hf₀, mul_sub]
  refine (h0.mul_const _).sub
    (((integrable_norm_sub_sq_mul h0 h2 u).div_const (thermalSpeed m kB T ^ 2)).congr
      (Filter.Eventually.of_forall fun v => ?_))
  ring

/-- The mean of the logarithm of a Maxwellian depends only on the density, the mean velocity and
the pressure of the distribution with which the mean is formed. -/
lemma integral_mul_log_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) (hu : meanVelocity f = u) :
    ∫ v, f v * Real.log (maxwellian m kB T n u v / f₀) =
      density f * Real.log (n / (√Real.pi * thermalSpeed m kB T) ^ 3 / f₀) -
        3 / m * pressure f m / thermalSpeed m kB T ^ 2 := by
  have hm0 := hm.ne'
  have hp := pressure_eq_integral m h0 h2
  rw [hu] at hp
  have hi := (integrable_norm_sub_sq_mul h0 h2 u).div_const (thermalSpeed m kB T ^ 2)
  have hv (v : EuclideanSpace ℝ (Fin 3)) : f v * Real.log (maxwellian m kB T n u v / f₀) =
      f v * Real.log (n / (√Real.pi * thermalSpeed m kB T) ^ 3 / f₀) -
        ‖v - u‖ ^ 2 * f v / thermalSpeed m kB T ^ 2 := by
    rw [log_maxwellian_div hm kB hT hn hf₀]
    ring
  simp only [hv]
  rw [integral_sub (h0.mul_const _) hi, integral_mul_const, integral_div, hp,
    integral_eq_density]
  field_simp

/-- The integrand of the relative entropy with respect to a Maxwellian is the difference of the
integrands of the entropy density of `f` and of the mean of the logarithm of the Maxwellian. -/
private lemma mul_log_div_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (v : EuclideanSpace ℝ (Fin 3)) : f v * Real.log (f v / maxwellian m kB T n u v) =
      f v * Real.log (f v / f₀) - f v * Real.log (maxwellian m kB T n u v / f₀) := by
  have hM := maxwellian_pos hm kB (u := u) hT hn v
  rcases eq_or_ne (f v) 0 with h | h
  · simp [h]
  · rw [Real.log_div h hM.ne', Real.log_div h hf₀.ne', Real.log_div hM.ne' hf₀.ne']
    ring

/-- The integral in the relative entropy with respect to a Maxwellian converges for a distribution
of finite density, energy and entropy. -/
lemma integrable_mul_log_div_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hl : Integrable fun v => f v * Real.log (f v / f₀)) :
    Integrable fun v => f v * Real.log (f v / maxwellian m kB T n u v) := by
  simp only [mul_log_div_maxwellian hm kB hT hn hf₀]
  exact hl.sub (integrable_mul_log_maxwellian hm kB hT hn hf₀ h0 h2)

/-!

## B. The entropy density of a Maxwellian

-/

/-- The entropy density of a Maxwellian is `k_B n (3 / 2 - log (n / ((√π v_T)³ f₀)))`, where `v_T`
is the thermal speed. -/
lemma entropyDensity_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀) :
    entropyDensity kB f₀ (maxwellian m kB T n u) =
      kB * (n * (3 / 2 - Real.log (n / (√Real.pi * thermalSpeed m kB T) ^ 3 / f₀))) := by
  have hk := kB.val_pos
  rw [entropyDensity, integral_mul_log_maxwellian hm kB hT hn hf₀ (integrable_maxwellian hm kB hT)
    (integrable_norm_sq_mul_maxwellian hm kB hT) (meanVelocity_maxwellian hm kB hT hn.ne'),
    density_maxwellian hm kB hT, pressure_maxwellian hm kB hT hn.ne', thermalSpeed_sq hm]
  field_simp
  ring

omit hm in
/-- The mean of a function in a canonical ensemble is its integral with the probability density. -/
private lemma integral_μProd {ι : Type} [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)
    (kB : BoltzmannConstant) (T : Temperature) (g : ι → ℝ) :
    ∫ i, g i ∂𝓒.μProd kB T = ∫ i, 𝓒.probability kB T i * g i ∂𝓒.μ := by
  have hE := 𝓒.energy_measurable
  rw [CanonicalEnsemble.μProd, integral_smul_measure, CanonicalEnsemble.μBolt,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), ← integral_smul]
  refine integral_congr_ae (.of_forall fun i => ?_)
  simp only [CanonicalEnsemble.probability, CanonicalEnsemble.mathematicalPartitionFunction,
    CanonicalEnsemble.μBolt, Measure.real, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  ring

/-- The differential entropy of the canonical ensemble of the velocity of one particle is the
entropy density of the Maxwellian of unit density, with the reference value `1`. -/
lemma differentialEntropy_velocityEnsemble (hT : 0 < (T : ℝ)) :
    (velocityEnsemble m u).differentialEntropy kB T =
      entropyDensity kB 1 (maxwellian m kB T 1 u) := by
  have hp (v : EuclideanSpace ℝ (Fin 3)) : maxwellian m kB T 1 u v =
      (velocityEnsemble m u).probability kB T v := by
    rw [maxwellian_eq_mul_probability hm kB hT, one_mul]
  rw [CanonicalEnsemble.differentialEntropy, entropyDensity, integral_μProd, velocityEnsemble_μ]
  simp only [hp, div_one]

/-- The entropy density of a Maxwellian in terms of Physlib's canonical ensemble. It is `n` times
the differential entropy of the velocity of one particle, less `k_B n log (n / f₀)`. -/
lemma entropyDensity_maxwellian_eq_differentialEntropy (hT : 0 < (T : ℝ)) (hn : 0 < n)
    (hf₀ : 0 < f₀) : entropyDensity kB f₀ (maxwellian m kB T n u) =
      n * (velocityEnsemble m u).differentialEntropy kB T - kB * (n * Real.log (n / f₀)) := by
  have hv := thermalSpeed_pos hm kB T hT
  rw [differentialEntropy_velocityEnsemble hm kB hT, entropyDensity_maxwellian hm kB hT hn hf₀,
    entropyDensity_maxwellian hm kB hT one_pos one_pos, div_one, div_right_comm,
    Real.log_div (x := n / f₀) (by positivity) (by positivity),
    Real.log_div one_ne_zero (by positivity), Real.log_one]
  ring

/-!

## C. The Maxwellian maximizes the entropy

-/

/-- The entropy density of a Maxwellian exceeds that of a distribution with the same density, mean
velocity and pressure by `k_B` times the relative entropy. -/
lemma entropyDensity_maxwellian_sub_entropyDensity (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hl : Integrable fun v => f v * Real.log (f v / f₀)) (hd : density f = n)
    (hu : meanVelocity f = u) (hp : pressure f m = n * (kB * T)) :
    entropyDensity kB f₀ (maxwellian m kB T n u) - entropyDensity kB f₀ f =
      kB * relativeEntropy f (maxwellian m kB T n u) := by
  have hMean : ∫ v, f v * Real.log (maxwellian m kB T n u v / f₀) =
      ∫ v, maxwellian m kB T n u v * Real.log (maxwellian m kB T n u v / f₀) := by
    rw [integral_mul_log_maxwellian hm kB hT hn hf₀ h0 h2 hu,
      integral_mul_log_maxwellian hm kB hT hn hf₀ (integrable_maxwellian hm kB hT)
        (integrable_norm_sq_mul_maxwellian hm kB hT) (meanVelocity_maxwellian hm kB hT hn.ne'),
      density_maxwellian hm kB hT, pressure_maxwellian hm kB hT hn.ne', hd, hp]
  rw [relativeEntropy, entropyDensity, entropyDensity, ← hMean]
  simp only [mul_log_div_maxwellian hm kB hT hn hf₀]
  rw [integral_sub hl (integrable_mul_log_maxwellian hm kB hT hn hf₀ h0 h2)]
  ring

/-- Among the distributions with given density, mean velocity and pressure, the Maxwellian has the
largest entropy. -/
lemma entropyDensity_le_entropyDensity_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n)
    (hf₀ : 0 < f₀) (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hl : Integrable fun v => f v * Real.log (f v / f₀)) (hd : density f = n)
    (hu : meanVelocity f = u) (hp : pressure f m = n * (kB * T)) :
    entropyDensity kB f₀ f ≤ entropyDensity kB f₀ (maxwellian m kB T n u) := by
  have hi := integrable_mul_log_div_maxwellian hm kB (u := u) hT hn hf₀ h0 h2 hl
  have h := entropyDensity_maxwellian_sub_entropyDensity hm kB hT hn hf₀ h0 h2 hl hd hu hp
  rw [← sub_nonneg, h]
  exact mul_nonneg kB.val_nonneg (relativeEntropy_nonneg hf (maxwellian_pos hm kB hT hn) h0
    (integrable_maxwellian hm kB hT) (by rw [hd, density_maxwellian hm kB hT]) hi)

/-- Among the distributions with given density, mean velocity and pressure, only the Maxwellian
attains the largest entropy. -/
lemma entropyDensity_eq_entropyDensity_maxwellian_iff (hT : 0 < (T : ℝ)) (hn : 0 < n)
    (hf₀ : 0 < f₀) (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hl : Integrable fun v => f v * Real.log (f v / f₀)) (hd : density f = n)
    (hu : meanVelocity f = u) (hp : pressure f m = n * (kB * T)) :
    entropyDensity kB f₀ f = entropyDensity kB f₀ (maxwellian m kB T n u) ↔
      f =ᵐ[volume] maxwellian m kB T n u := by
  have hi := integrable_mul_log_div_maxwellian hm kB (u := u) hT hn hf₀ h0 h2 hl
  have h := entropyDensity_maxwellian_sub_entropyDensity hm kB hT hn hf₀ h0 h2 hl hd hu hp
  rw [eq_comm, ← sub_eq_zero, h, mul_eq_zero, or_iff_right kB.val_pos.ne']
  exact relativeEntropy_eq_zero_iff hf (maxwellian_pos hm kB hT hn) h0
    (integrable_maxwellian hm kB hT) (by rw [hd, density_maxwellian hm kB hT]) hi

end VelocityDistribution

end KineticTheory
