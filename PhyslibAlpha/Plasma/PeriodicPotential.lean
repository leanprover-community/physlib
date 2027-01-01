/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import PhyslibAlpha.Plasma.DebyeLength
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
import Mathlib.Algebra.Module.ZLattice.Basic
import PhyslibAlpha.SpaceAndTime.Space.Derivatives.Laplacian
/-!

# Periodic electric potentials in a plasma

A plasma with a uniform background has no periodic potential that varies in space, if its
distribution functions decrease with energy.

## i. Overview

The electric potential `φ` of a plasma satisfies Poisson's equation `-ε₀ Δφ = ρ`. The charge density
`ρ` is that of several species of particles and of a uniform background. The potential is periodic
in space, with three linearly independent periods.

By Poisson's equation the charge density is not negative where the potential is largest, and not
positive where it is smallest. If the charge density is lower where the potential is higher, the
potential must therefore be constant. This is the case if the distribution function of every species
decreases with energy. Species in thermal equilibrium are included, and may have different
temperatures.

A periodic potential that varies in space needs a background that is not uniform, or a species whose
distribution function does not decrease with energy or depends on more than the energy.

## ii. Key results

- `Plasma.isConst_of_periodic_of_chargeDensity_lt` : A periodic potential is constant if the
  charge density is lower where the potential is higher.
- `Plasma.isConst_of_periodic_of_velocityDistributionOfEnergy` : The case of distribution
  functions that decrease with energy.
- `Plasma.isConst_of_periodic_of_equilibriumChargeDensity` : The case of thermal equilibrium.

## iii. Table of contents

- A. The maximum and the minimum of a periodic potential
- B. A charge density that is lower where the potential is higher
- C. Species with a distribution function of the energy

## iv. References

* I. B. Bernstein, J. M. Greene and M. D. Kruskal, Exact Nonlinear Plasma Oscillations, Physical
  Review 108, 546 (1957), <https://doi.org/10.1103/PhysRev.108.546>, for potentials that do vary in
  space, with other distribution functions. [ref: bernstein_greene_kruskal_1957]
-/

@[expose] public section

namespace Plasma

open Space MeasureTheory Electromagnetism KineticTheory.VelocityDistribution

/-!

## A. The maximum and the minimum of a periodic potential

-/

variable {b : Module.Basis (Fin 3) ℝ Space} {φ : Space → ℝ}

private lemma isCompact_range_of_periodic (hφ : Continuous φ)
    (hper : ∀ i, Function.Periodic φ (b i)) : IsCompact (Set.range φ) := by
  refine IsZLattice.isCompact_range_of_periodic (Submodule.span ℤ (Set.range b)) φ hφ
    fun z a ha => ?_
  suffices h : Function.Periodic φ a from h z
  induction ha using Submodule.span_induction with
  | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hper i
  | zero => simp [Function.Periodic]
  | add a c _ _ ha hc => exact ha.add_period hc
  | smul n a _ ha => exact ha.zsmul n

/-!

## B. A charge density that is lower where the potential is higher

-/

variable (𝓕 : FreeSpace)

/-- A periodic electric potential is constant if the charge density is lower where the potential is
higher. -/
lemma isConst_of_periodic_of_chargeDensity_lt (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ i, Function.Periodic φ (b i)) {ρ : Space → ℝ}
    (hρ : ∀ x y, φ x < φ y → ρ y < ρ x) (hP : ∀ x, -𝓕.ε₀ * Δ φ x = ρ x) :
    φ.IsConst := by
  have hε := 𝓕.ε₀_pos
  have hc := isCompact_range_of_periodic hφ.continuous hper
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hc.exists_isGreatest (Set.range_nonempty φ)
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hc.exists_isLeast (Set.range_nonempty φ)
  replace hx (z : Space) : φ z ≤ φ x := hx (Set.mem_range_self z)
  replace hy (z : Space) : φ y ≤ φ z := hy (Set.mem_range_self z)
  have h₁ : 0 ≤ ρ x := by
    rw [← hP]
    nlinarith [laplacian_nonpos_of_isLocalMax hφ (.of_forall hx)]
  have h₂ : ρ y ≤ 0 := by
    rw [← hP]
    nlinarith [laplacian_nonneg_of_isLocalMin hφ (.of_forall hy)]
  have hxy : φ x ≤ φ y := not_lt.mp fun h => ((hρ y x h).trans_le h₂).not_ge h₁
  exact fun z w => le_antisymm ((hx z).trans (hxy.trans (hy w))) ((hx w).trans (hxy.trans (hy z)))

/-!

## C. Species with a distribution function of the energy

-/

variable {ι : Type*} [Fintype ι] [Nonempty ι] {ρ₀ : ℝ}

/-- In a plasma with a uniform background charge a periodic electric potential is constant if the
distribution function of every species decreases with energy. -/
lemma isConst_of_periodic_of_velocityDistributionOfEnergy
    {S : ι → ClassicalMechanics.ChargedParticle} {G : ι → ℝ → ℝ} (hq : ∀ i, (S i).charge ≠ 0)
    (hG : ∀ i, StrictAnti (G i))
    (hint : ∀ i x, Integrable ((S i).velocityDistributionOfEnergy (G i) φ x)) (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ i, Function.Periodic φ (b i))
    (hP : ∀ x, -𝓕.ε₀ * Δ φ x =
      ∑ i, (S i).charge * density ((S i).velocityDistributionOfEnergy (G i) φ x) + ρ₀) :
    φ.IsConst :=
  isConst_of_periodic_of_chargeDensity_lt 𝓕 hφ hper (fun x y h => add_lt_add_left
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      (S i).charge_mul_density_velocityDistributionOfEnergy_lt (hq i) (hG i) (hint i x)
        (hint i y) h) ρ₀) hP

/-- In a plasma with a uniform background charge a periodic electric potential is constant if every
species is in thermal equilibrium. -/
lemma isConst_of_periodic_of_equilibriumChargeDensity {S : ι → PlasmaSpecies}
    (kB : BoltzmannConstant) {T : ι → Temperature} (hT : ∀ i, 0 < (T i : ℝ))
    (hφ : ContDiff ℝ 2 φ) (hper : ∀ i, Function.Periodic φ (b i))
    (hP : ∀ x, -𝓕.ε₀ * Δ φ x = ∑ i, (S i).equilibriumChargeDensity kB (T i) (φ x) + ρ₀) :
    φ.IsConst :=
  isConst_of_periodic_of_chargeDensity_lt 𝓕 hφ hper (fun _ _ h => add_lt_add_left
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      (S i).equilibriumChargeDensity_strictAnti kB (T i) (hT i) h) ρ₀) hP

end Plasma
