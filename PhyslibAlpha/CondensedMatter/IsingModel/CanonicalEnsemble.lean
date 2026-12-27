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

## ii. Key results

- `energy_reversal` applies to each finite region, even on an infinite graph.
- `canonicalEnsemble` makes a finite Ising model a `CanonicalEnsemble`.
- `congr_reversal` gives the spin reversal symmetry of the zero-field ensemble.
- `probability_reversal` gives equal probabilities for each pair of reversed configurations.

## iii. Table of contents

- A. Global spin reversal
- B. Canonical ensemble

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

end CondensedMatter.IsingModel
