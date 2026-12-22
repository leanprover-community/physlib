/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
/-!

# The entropy of a velocity distribution

The Maxwellian has the largest entropy at fixed density, momentum and energy.

## i. Overview

The entropy density of a velocity distribution is `-k_B ∫ f log (f / f₀) dv`, where `f₀` is a
constant reference value that makes the argument of the logarithm dimensionless. Collisions
increase the entropy at fixed density, momentum and energy. The Maxwellian is the unique state of
maximal entropy under these constraints.

The proof uses the relative entropy `∫ f log (f / g) dv`. Let `f` be nonnegative and `g`
positive, with equal densities, and let the integrals converge. The relative entropy is then not
negative, and it vanishes only if the distributions agree at almost every velocity. The logarithm
of a Maxwellian is a quadratic function of the velocity, so that its mean is the same for all
distributions with the same density, mean velocity and pressure.

Wherever `f` vanishes the product `f log f` is zero.

## ii. Key results

- `KineticTheory.VelocityDistribution.relativeEntropy_nonneg` : The relative entropy is not
  negative.
- `KineticTheory.VelocityDistribution.relativeEntropy_eq_zero_iff` : It vanishes only for
  distributions that are equal almost everywhere.
- `KineticTheory.entropy_le_entropy_maxwellian` : The Maxwellian maximizes the entropy.
- `KineticTheory.entropy_eq_entropy_maxwellian_iff` : The Maxwellian is the unique
  maximizer.

## iii. Table of contents

- A. The relative entropy
- B. The entropy
- C. The Maxwellian maximizes the entropy

## iv. References

* S. Chapman and T. G. Cowling, The Mathematical Theory of Non-Uniform Gases, third edition,
  Cambridge University Press, 1970: Boltzmann's `H = ∫ f ln f dc`, equation (4.1,2) on page 67,
  the Maxwellian state, equation (4.1,9) on page 68, and the entropy `S = -k H` of a gas,
  equation (4.2,1) on pages 78 and 79. [ref: chapman_cowling_1970]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory InformationTheory

namespace VelocityDistribution

variable {f g : VelocityDistribution}

/-!

## A. The relative entropy

-/

/-- The relative entropy `∫ f log (f / g) dv` of the velocity distribution `f` with respect to
`g`. -/
noncomputable def relativeEntropy (f g : VelocityDistribution) : ℝ :=
  ∫ v, f v * Real.log (f v / g v)

/-- The relative entropy density `b klFun (a / b)` is `a log (a / b) + b - a`. -/
private lemma mul_klFun_div {a b : ℝ} (hb : 0 < b) :
    b * klFun (a / b) = a * Real.log (a / b) + b - a := by
  rw [klFun_apply]
  field_simp

/-- For distributions of equal density the relative entropy is the integral of a nonnegative
function. -/
lemma relativeEntropy_eq_integral_klFun (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g)
    (hl : Integrable fun v => f v * Real.log (f v / g v)) :
    relativeEntropy f g = ∫ v, g v * klFun (f v / g v) := by
  have h : ∫ v, f v = ∫ v, g v := hfg
  simp only [mul_klFun_div (hg _)]
  rw [integral_sub (by exact hl.add hgi) hfi, integral_add hl hgi, h, add_sub_cancel_right,
    relativeEntropy]

/-- The relative entropy of a nonnegative distribution `f` with respect to a positive distribution
`g` of equal density is not negative, if the integrals converge. -/
lemma relativeEntropy_nonneg (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g)
    (hl : Integrable fun v => f v * Real.log (f v / g v)) : 0 ≤ relativeEntropy f g := by
  rw [relativeEntropy_eq_integral_klFun hg hfi hgi hfg hl]
  exact integral_nonneg fun v =>
    mul_nonneg (hg v).le (klFun_nonneg (div_nonneg (hf v) (hg v).le))

/-- The relative entropy of a nonnegative distribution `f` with respect to a positive distribution
`g` of equal density vanishes exactly if they are equal at almost every velocity. The integrals must
converge. The condition `0 < g v` cannot be omitted, because the integrand is zero by convention
where `g` vanishes. -/
lemma relativeEntropy_eq_zero_iff (hf : ∀ v, 0 ≤ f v) (hg : ∀ v, 0 < g v) (hfi : Integrable f)
    (hgi : Integrable g) (hfg : density f = density g)
    (hl : Integrable fun v => f v * Real.log (f v / g v)) :
    relativeEntropy f g = 0 ↔ f =ᵐ[volume] g := by
  have hint : Integrable fun v => g v * klFun (f v / g v) := by
    simp only [mul_klFun_div (hg _)]
    exact (hl.add hgi).sub hfi
  rw [relativeEntropy_eq_integral_klFun hg hfi hgi hfg hl, integral_eq_zero_iff_of_nonneg
    (fun v => mul_nonneg (hg v).le (klFun_nonneg (div_nonneg (hf v) (hg v).le))) hint]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun v => ?_)
  rw [Pi.zero_apply, mul_eq_zero, or_iff_right (hg v).ne',
    klFun_eq_zero_iff (div_nonneg (hf v) (hg v).le), div_eq_one_iff_eq (hg v).ne']

/-!

## B. The entropy

-/

/-- The entropy density `-k_B ∫ f log (f / f₀) dv` of a velocity distribution, with the constant
reference value `f₀` of the distribution function. -/
noncomputable def entropy (kB : BoltzmannConstant) (f₀ : ℝ) (f : VelocityDistribution) : ℝ :=
  -kB * ∫ v, f v * Real.log (f v / f₀)

end VelocityDistribution

/-!

## C. The Maxwellian maximizes the entropy

-/

section Maxwellian

open VelocityDistribution

variable {m : ℝ} (hm : 0 < m) (kB : BoltzmannConstant) {T : Temperature} {n f₀ : ℝ}
  {u : EuclideanSpace ℝ (Fin 3)} {f : VelocityDistribution}
include hm

/-- The logarithm of a Maxwellian is a quadratic function of the velocity. -/
lemma log_maxwellian_div (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (v : EuclideanSpace ℝ (Fin 3)) : Real.log (maxwellian m kB T n u v / f₀) =
      Real.log (n / (√Real.pi * thermalSpeed m kB T) ^ 3 / f₀) -
        ‖v - u‖ ^ 2 / thermalSpeed m kB T ^ 2 := by
  have h := thermalSpeed_pos hm kB T hT
  rw [maxwellian, mul_div_right_comm, Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_exp, ← sub_eq_add_neg]

omit hm in
/-- A distribution function with finite density and energy has a finite second moment about any
velocity `u`. -/
private lemma integrable_norm_sub_sq (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) :
    Integrable fun v => ‖v - u‖ ^ 2 * f v := by
  refine (((integrable_sub_mul_sub_mul h0 h2 u 0 0).add
    (integrable_sub_mul_sub_mul h0 h2 u 1 1)).add
      (integrable_sub_mul_sub_mul h0 h2 u 2 2)).congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply]
  ring

/-- The logarithm of a Maxwellian is integrable with the weight of a distribution function of finite
density and energy. -/
private lemma integrable_mul_log_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) :
    Integrable fun v => f v * Real.log (maxwellian m kB T n u v / f₀) := by
  simp only [log_maxwellian_div hm kB hT hn hf₀, mul_sub]
  refine (h0.mul_const _).sub
    (((integrable_norm_sub_sq (u := u) h0 h2).div_const (thermalSpeed m kB T ^ 2)).congr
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
  have hi := (integrable_norm_sub_sq (u := u) h0 h2).div_const (thermalSpeed m kB T ^ 2)
  have hv (v : EuclideanSpace ℝ (Fin 3)) : f v * Real.log (maxwellian m kB T n u v / f₀) =
      f v * Real.log (n / (√Real.pi * thermalSpeed m kB T) ^ 3 / f₀) -
        ‖v - u‖ ^ 2 * f v / thermalSpeed m kB T ^ 2 := by
    rw [log_maxwellian_div hm kB hT hn hf₀]
    ring
  simp only [hv]
  rw [integral_sub (h0.mul_const _) hi, integral_mul_const, integral_div, hp, density]
  field_simp

/-- The entropy of a Maxwellian exceeds that of a distribution with the same density, mean velocity
and pressure by `k_B` times the relative entropy. -/
lemma entropy_maxwellian_sub_entropy (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hl : Integrable fun v => f v * Real.log (f v / f₀)) (hd : density f = n)
    (hu : meanVelocity f = u) (hp : pressure f m = n * (kB * T)) :
    Integrable (fun v => f v * Real.log (f v / maxwellian m kB T n u v)) ∧
      entropy kB f₀ (maxwellian m kB T n u) - entropy kB f₀ f =
        kB * relativeEntropy f (maxwellian m kB T n u) := by
  have hM := maxwellian_pos hm kB (u := u) hT hn
  have hMi := integrable_mul_log_maxwellian hm kB (u := u) hT hn hf₀ h0 h2
  have hv (v : EuclideanSpace ℝ (Fin 3)) : f v * Real.log (f v / maxwellian m kB T n u v) =
      f v * Real.log (f v / f₀) - f v * Real.log (maxwellian m kB T n u v / f₀) := by
    rcases (hf v).eq_or_lt with h | h
    · simp [← h]
    · rw [Real.log_div h.ne' (hM v).ne', Real.log_div h.ne' hf₀.ne',
        Real.log_div (hM v).ne' hf₀.ne']
      ring
  refine ⟨by simp only [hv]; exact hl.sub hMi, ?_⟩
  have hMean : ∫ v, f v * Real.log (maxwellian m kB T n u v / f₀) =
      ∫ v, maxwellian m kB T n u v * Real.log (maxwellian m kB T n u v / f₀) := by
    rw [integral_mul_log_maxwellian hm kB hT hn hf₀ h0 h2 hu,
      integral_mul_log_maxwellian hm kB hT hn hf₀ (integrable_maxwellian hm kB hT)
        (integrable_norm_sq_mul_maxwellian hm kB hT) (meanVelocity_maxwellian hm kB hT hn.ne'),
      density_maxwellian hm kB hT, pressure_maxwellian hm kB hT hn.ne', hd, hp]
  rw [relativeEntropy, entropy, entropy, ← hMean]
  simp only [hv]
  rw [integral_sub hl hMi]
  ring

/-- Among the distributions with given density, mean velocity and pressure, the Maxwellian has the
largest entropy. -/
lemma entropy_le_entropy_maxwellian (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hl : Integrable fun v => f v * Real.log (f v / f₀)) (hd : density f = n)
    (hu : meanVelocity f = u) (hp : pressure f m = n * (kB * T)) :
    entropy kB f₀ f ≤ entropy kB f₀ (maxwellian m kB T n u) := by
  obtain ⟨hi, h⟩ := entropy_maxwellian_sub_entropy hm kB hT hn hf₀ hf h0 h2 hl hd hu hp
  rw [← sub_nonneg, h]
  exact mul_nonneg kB.val_nonneg (relativeEntropy_nonneg hf (maxwellian_pos hm kB hT hn) h0
    (integrable_maxwellian hm kB hT) (by rw [hd, density_maxwellian hm kB hT]) hi)

/-- Among the distributions with given density, mean velocity and pressure, only the Maxwellian
attains the largest entropy. -/
lemma entropy_eq_entropy_maxwellian_iff (hT : 0 < (T : ℝ)) (hn : 0 < n) (hf₀ : 0 < f₀)
    (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hl : Integrable fun v => f v * Real.log (f v / f₀)) (hd : density f = n)
    (hu : meanVelocity f = u) (hp : pressure f m = n * (kB * T)) :
    entropy kB f₀ f = entropy kB f₀ (maxwellian m kB T n u) ↔
      f =ᵐ[volume] maxwellian m kB T n u := by
  obtain ⟨hi, h⟩ := entropy_maxwellian_sub_entropy hm kB hT hn hf₀ hf h0 h2 hl hd hu hp
  rw [eq_comm, ← sub_eq_zero, h, mul_eq_zero, or_iff_right kB.val_pos.ne']
  exact relativeEntropy_eq_zero_iff hf (maxwellian_pos hm kB hT hn) h0
    (integrable_maxwellian hm kB hT) (by rw [hd, density_maxwellian hm kB hT]) hi

end Maxwellian

end KineticTheory
