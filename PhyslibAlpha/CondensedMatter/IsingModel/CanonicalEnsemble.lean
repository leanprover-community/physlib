/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import PhyslibAlpha.CondensedMatter.IsingModel.Basic

/-!

# Spin reversal in finite Ising ensembles

At zero field, a spin configuration and its global reversal have equal probability.

## i. Overview

Each assignment of up or down spins to the vertices is a microstate. Its energy
is the Ising energy of the whole graph, including the longitudinal field.
We use counting measure because each configuration contributes once to the partition function.

Reversing every spin preserves each pair product and hence the exchange energy.
When the field vanishes, this permutation preserves the entire canonical ensemble
for either sign of the exchange coupling.

The total magnetization is the sum of the spins. Reversing all spins changes its sign
at any field. At zero field a configuration and its reversal have the same probability,
so their contributions to the mean cancel. The same argument works for any observable
that changes sign under spin reversal.

## ii. Key results

- `energy_reversal` applies to each finite region, even on an infinite graph.
- `canonicalEnsemble` makes a finite Ising model a `CanonicalEnsemble`.
- `congr_reversal` gives the spin reversal symmetry of the zero-field ensemble.
- `probability_reversal` gives equal probabilities for each pair of reversed configurations.
- `integral_eq_zero_of_reversal_neg` gives zero mean for every observable odd under reversal.
- `meanMagnetization_eq_zero` applies this symmetry to the total magnetization.

## iii. Table of contents

- A. Global spin reversal
- B. Canonical ensemble
- C. Odd observables and zero-field magnetization

## iv. References

* S. Friedli and Y. Velenik, The Ising Model, §3.1, free boundary conditions.
  [ref: friedli_velenik_ising] https://unige.ch/math/folks/velenik/smbook/Ising_Model.pdf#page=2

-/

@[expose] public section

namespace CondensedMatter.IsingModel

open Finset MeasureTheory

variable {X : Type} {g : SimpleGraph X} (I : IsingModel g)

/-! ## A. Global spin reversal -/

/-- Exchange up and down spins at every vertex. -/
def reversal : I.Configuration ≃ᵐ I.Configuration :=
  MeasurableEquiv.piCongrRight fun _ =>
    MeasurableEquiv.ofInvolutive Bool.not Bool.not_not (measurable_of_finite _)

/-- Global reversal switches the Boolean value at each vertex. -/
@[simp] lemma reversal_apply (σ : I.Configuration) (i : X) : I.reversal σ i = !(σ i) := rfl

/-- Global reversal changes the sign of each spin. -/
lemma spin_reversal (σ : I.Configuration) (i : X) :
    spin (I.reversal σ i) = -spin (σ i) := by
  rw [I.reversal_apply]
  cases σ i <;> norm_num [spin]

/-- Reversing both spins preserves their exchange contribution. -/
lemma pairSpin_reversal (σ : I.Configuration) (x y : X) :
    I.pairSpin (I.reversal σ) x y = I.pairSpin σ x y := by
  simp only [pairSpin, spin_reversal, neg_mul_neg]

/-- In zero field, global spin reversal preserves the energy of every region. -/
lemma energy_reversal (hh : I.h = 0) (Λ : Finset X) (σ : I.Configuration) :
    I.energy Λ (I.reversal σ) = I.energy Λ σ := by
  simp [energy, hh, pairSpin_reversal]

/-! ## B. Canonical ensemble -/

variable [Fintype X]

/-- The canonical ensemble uses the Ising energy of the whole finite graph and counts each
configuration once. -/
@[simps energy]
noncomputable def canonicalEnsemble : CanonicalEnsemble I.Configuration where
  energy := I.energy univ
  dof := 0
  μ := Measure.count
  energy_measurable := measurable_of_finite _

instance [DecidableEq X] : CanonicalEnsemble.IsFinite I.canonicalEnsemble where
  μ_eq_count := rfl
  dof_eq_zero := rfl
  phase_space_unit_eq_one := rfl

/-- Relabelling every configuration by its reversal preserves the zero-field ensemble. -/
lemma congr_reversal (hh : I.h = 0) :
    I.canonicalEnsemble.congr I.reversal = I.canonicalEnsemble := by
  classical
  refine CanonicalEnsemble.ext ?_ rfl rfl ?_
  · funext σ
    simp only [CanonicalEnsemble.energy_congr_apply, canonicalEnsemble_energy, I.energy_reversal hh]
  · simp only [CanonicalEnsemble.IsFinite.μ_eq_count]

/-- Reversed configurations have equal canonical probabilities in zero field. -/
lemma probability_reversal (hh : I.h = 0) (kB : BoltzmannConstant) (T : Temperature)
    (σ : I.Configuration) :
    I.canonicalEnsemble.probability kB T (I.reversal σ) =
      I.canonicalEnsemble.probability kB T σ := by
  rw [← CanonicalEnsemble.probability_congr, I.congr_reversal hh]

/-! ## C. Odd observables and zero-field magnetization -/

variable (kB : BoltzmannConstant) (T : Temperature)

/-- Global spin reversal preserves the canonical probability measure in zero field. -/
lemma measurePreserving_reversal (hh : I.h = 0) :
    MeasurePreserving I.reversal (I.canonicalEnsemble.μProd kB T)
      (I.canonicalEnsemble.μProd kB T) := by
  refine ⟨I.reversal.measurable, ?_⟩
  rw [I.reversal.map_apply_eq_iff_map_symm_apply_eq, ← CanonicalEnsemble.μProd_congr,
    I.congr_reversal hh]

/-- At zero field every observable that changes sign under spin reversal has zero mean. -/
lemma integral_eq_zero_of_reversal_neg (hh : I.h = 0) (A : I.Configuration → ℝ)
    (hA : ∀ σ, A (I.reversal σ) = -A σ) :
    ∫ σ, A σ ∂I.canonicalEnsemble.μProd kB T = 0 := by
  have h := (I.measurePreserving_reversal kB T hh).integral_comp' A
  simp only [hA, integral_neg] at h
  exact CharZero.eq_neg_self_iff.mp h.symm

/-- The total magnetization along the field axis in units of one spin. -/
noncomputable def totalMagnetization (σ : I.Configuration) : ℝ :=
  ∑ i, spin (σ i)

/-- Reversing all spins changes the sign of the total magnetization at any field. -/
lemma totalMagnetization_reversal (σ : I.Configuration) :
    I.totalMagnetization (I.reversal σ) = -I.totalMagnetization σ := by
  simp only [totalMagnetization, spin_reversal, sum_neg_distrib]

/-- The thermal mean of the total magnetization of the finite graph. -/
noncomputable def meanMagnetization : ℝ :=
  ∫ σ, I.totalMagnetization σ ∂I.canonicalEnsemble.μProd kB T

/-- At zero field the mean total magnetization vanishes on every finite graph. -/
lemma meanMagnetization_eq_zero (hh : I.h = 0) : I.meanMagnetization kB T = 0 :=
  I.integral_eq_zero_of_reversal_neg kB T hh I.totalMagnetization I.totalMagnetization_reversal

end CondensedMatter.IsingModel
