/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import PhyslibAlpha.CondensedMatter.IsingModel.Basic

/-!

# Finite Ising ensembles

Each configuration of a finite Ising graph contributes once to the partition function.

## i. Overview

Each assignment of up or down spins to the vertices is a microstate. Its energy
is the Ising energy of the whole graph, including the longitudinal field.
The counting measure gives each assignment unit weight before the Boltzmann factor
is applied. There are no continuous degrees of freedom.

## ii. Key results

- `canonicalEnsemble` equips Ising configurations with their energy and counting measure.
- The `CanonicalEnsemble.IsFinite` instance lets us sum over spin configurations
  using `CanonicalEnsemble.partitionFunction_of_fintype`.

## iii. Table of contents

- A. Canonical ensemble

## iv. References

* S. Friedli and Y. Velenik, The Ising Model, §3.1, free boundary conditions.
  [ref: friedli_velenik_ising] https://unige.ch/math/folks/velenik/smbook/Ising_Model.pdf#page=2

-/

@[expose] public section

namespace CondensedMatter.IsingModel

open Finset MeasureTheory

/-! ## A. Canonical ensemble -/

variable {X : Type} [Fintype X] {g : SimpleGraph X} (I : IsingModel g)

/-- The finite graph's canonical ensemble, counting each configuration exactly once. -/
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

end CondensedMatter.IsingModel
