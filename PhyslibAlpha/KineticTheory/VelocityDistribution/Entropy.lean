/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.VelocityDistribution.Basic
public import Physlib.StatisticalMechanics.BoltzmannConstant
/-!

# The entropy density of a velocity distribution

The entropy per unit volume of a gas with a given velocity distribution.

## i. Overview

The entropy density of a velocity distribution `f` is `-k_B ∫ f log (f / f₀) dv`. The constant
reference value `f₀` makes the argument of the logarithm dimensionless. Another choice of `f₀`
changes the entropy density by a multiple of the particle density, so that differences of entropy
at equal density do not depend on it. With Planck's constant `h` and the mass `m` of a particle, the
choice `f₀ = e (m / h)³` corresponds to the Sackur-Tetrode entropy of a monatomic ideal gas.

Wherever `f` vanishes the product `f log f` is zero.

## ii. Key results

- `KineticTheory.VelocityDistribution.entropyDensity` : The entropy density.
- `KineticTheory.VelocityDistribution.entropyDensity_eq_add_density` : The dependence on the
  reference value.

## iii. Table of contents

- A. The entropy density

## iv. References

* S. Chapman and T. G. Cowling, The Mathematical Theory of Non-Uniform Gases, third edition,
  Cambridge University Press, 1970: Boltzmann's `H = ∫ f ln f dc`, equation (4.1,2) on page 67,
  and the entropy `S = -k H` of a gas, equation (4.2,1) on pages 78 and 79.
  [ref: chapman_cowling_1970]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory

namespace VelocityDistribution

/-!

## A. The entropy density

-/

/-- The entropy density `-k_B ∫ f log (f / f₀) dv` of a velocity distribution, with the constant
reference value `f₀` of the distribution function. -/
noncomputable def entropyDensity (kB : BoltzmannConstant) (f₀ : ℝ) (f : VelocityDistribution) : ℝ :=
  -kB * ∫ v, f v * Real.log (f v / f₀)

/-- The product `a log (a / b)` as a difference of logarithms with the common reference value `c`.
It holds also for `a = 0`. -/
lemma mul_log_div_eq_sub {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * Real.log (a / b) = a * Real.log (a / c) - a * Real.log (b / c) := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · rw [Real.log_div h hb, Real.log_div h hc, Real.log_div hb hc]
    ring

/-- A change of the reference value from `f₀` to `f₁` adds `k_B n log (f₁ / f₀)` to the entropy
density, where `n` is the density. -/
lemma entropyDensity_eq_add_density (kB : BoltzmannConstant) {f₀ f₁ : ℝ} (hf₀ : 0 < f₀)
    (hf₁ : 0 < f₁) {f : VelocityDistribution} (h0 : Integrable f)
    (hl : Integrable fun v => f v * Real.log (f v / f₀)) :
    entropyDensity kB f₁ f = entropyDensity kB f₀ f + kB * (density f * Real.log (f₁ / f₀)) := by
  simp only [entropyDensity, mul_log_div_eq_sub hf₁.ne' hf₀.ne']
  rw [integral_sub hl (h0.mul_const _), integral_mul_const, integral_eq_density f]
  ring

end VelocityDistribution

end KineticTheory
