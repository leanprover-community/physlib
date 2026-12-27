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

Reversing the longitudinal field preserves the partition function of a finite Ising model.

## i. Overview

Each assignment of up or down spins to the vertices is a microstate. Its energy
is the Ising energy of the whole graph, including the longitudinal field.
We use counting measure because each configuration contributes once to the partition function.

Reversing every spin preserves each pair product and hence the exchange energy.
It changes the sign of the field contribution, just as reversing the field does.
This pairs each configuration at one field with a configuration of equal energy at the
opposite field, so the two partition functions agree.

When the field vanishes, this permutation preserves the entire canonical ensemble
for either sign of the exchange coupling.

## ii. Key results

- `energy_reverseField` relates field reversal to spin reversal on any finite region.
- `energy_reversal` gives the zero-field symmetry, even on an infinite graph.
- `canonicalEnsemble` makes a finite Ising model a `CanonicalEnsemble`.
- `partitionFunction_reverseField` shows that the partition function is even in the field.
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

/-- The same graph and exchange coupling with the longitudinal field reversed. -/
def reverseField : IsingModel g := { I with h := -I.h }

lemma reverseField_eq_self (hh : I.h = 0) : I.reverseField = I := by
  rw [reverseField, CharZero.neg_eq_self_iff.mpr hh]

/-- Reversing the field has the same effect on the energy as reversing all the spins. -/
lemma energy_reverseField (Λ : Finset X) (σ : I.Configuration) :
    I.reverseField.energy Λ σ = I.energy Λ (I.reversal σ) := by
  simp only [energy, pairSpin_reversal, spin_reversal, sum_neg_distrib, reverseField,
    neg_mul, mul_neg]
  rfl

/-- In zero field, global spin reversal preserves the energy of every region. -/
lemma energy_reversal (hh : I.h = 0) (Λ : Finset X) (σ : I.Configuration) :
    I.energy Λ (I.reversal σ) = I.energy Λ σ := by
  rw [← I.energy_reverseField, I.reverseField_eq_self hh]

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

/-- Spin reversal identifies the canonical ensembles at opposite fields. -/
lemma canonicalEnsemble_reverseField :
    I.reverseField.canonicalEnsemble = I.canonicalEnsemble.congr I.reversal := by
  classical
  refine CanonicalEnsemble.ext ?_ rfl rfl ?_
  · funext σ
    exact I.energy_reverseField univ σ
  · simp only [CanonicalEnsemble.IsFinite.μ_eq_count]

/-- The partition function of a finite Ising model is even in the longitudinal field. -/
lemma partitionFunction_reverseField (kB : BoltzmannConstant) (T : Temperature) :
    I.reverseField.canonicalEnsemble.partitionFunction kB T =
      I.canonicalEnsemble.partitionFunction kB T := by
  rw [I.canonicalEnsemble_reverseField, CanonicalEnsemble.partitionFunction_congr]

/-- Relabelling every configuration by its reversal preserves the zero-field ensemble. -/
lemma congr_reversal (hh : I.h = 0) :
    I.canonicalEnsemble.congr I.reversal = I.canonicalEnsemble := by
  rw [← I.canonicalEnsemble_reverseField, I.reverseField_eq_self hh]

/-- Reversed configurations have equal canonical probabilities in zero field. -/
lemma probability_reversal (hh : I.h = 0) (kB : BoltzmannConstant) (T : Temperature)
    (σ : I.Configuration) :
    I.canonicalEnsemble.probability kB T (I.reversal σ) =
      I.canonicalEnsemble.probability kB T σ := by
  rw [← CanonicalEnsemble.probability_congr, I.congr_reversal hh]

end CondensedMatter.IsingModel
