/-
Copyright (c) 2026 Melvin Thu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Melvin Thu
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.SpecificCases.TwoState
/-!

# The ideal spin-1/2 paramagnet

The canonical ensemble of `n` non-interacting spin-1/2 magnetic moments in a magnetic field.

## i. Overview

Each moment, of magnitude `μ`, points either along or against a magnetic field of strength `B`.
Aligned with the field it has energy `-μ B`, and anti-aligned it has energy `μ B`, so each spin is
a two-state system. The moments do not interact with each other, so the paramagnet is `n`
independent, distinguishable copies of that two-state system. Its partition function is the
`n`-th power of the single-spin partition function, and its mean energy is `n` times the
single-spin mean energy.

## ii. Key results

- `paramagnet` is the canonical ensemble of `n` spins with moment `μ` in a field `B`.
- `paramagnet_partitionFunction_eq` gives `Z = (2 cosh (β μ B)) ^ n`.
- `paramagnet_helmholtzFreeEnergy_eq` gives `F = - n k_B T log (2 cosh (β μ B))`.
- `paramagnet_meanEnergy_eq` gives `U = - n μ B tanh (β μ B)`.

## iii. Table of contents

- A. The paramagnet
- B. Thermodynamic quantities
  - B.1. The partition function
  - B.2. The Helmholtz free energy
  - B.3. The mean energy

## iv. References

* None.
-/

@[expose] public section

namespace CanonicalEnsemble

open Temperature
open Real MeasureTheory

variable (kB : BoltzmannConstant)

/-!

## A. The paramagnet

-/

/-- The ideal paramagnet: `n` non-interacting spin-1/2 magnetic moments of magnitude `μ` in a
magnetic field of strength `B`. Each spin has energy `-μ B` when aligned with the field and `μ B`
when anti-aligned. -/
noncomputable def paramagnet (n : ℕ) (μ B : ℝ) : CanonicalEnsemble (Fin n → Fin 2) :=
  nsmul n (twoState (-(μ * B)) (μ * B))

/-!

## B. Thermodynamic quantities

### B.1. The partition function

-/

/-- The partition function of the ideal paramagnet of `n` spins with moment `μ` in a field `B` is
`Z = (2 cosh (β μ B)) ^ n`, where `β = 1 / (k_B T)` is the inverse temperature.

Physlib sets `β = 0` at `T = 0`, so there the formula gives `Z = 2 ^ n`. -/
lemma paramagnet_partitionFunction_eq (n : ℕ) (μ B : ℝ) (T : Temperature) :
    (paramagnet n μ B).partitionFunction kB T = (2 * cosh (β kB T * (μ * B))) ^ n := by
  rw [paramagnet, partitionFunction_nsmul, twoState_partitionFunction_apply_eq_cosh,
    neg_add_cancel, sub_neg_eq_add, ← two_mul, mul_zero, zero_div, exp_zero, mul_one]
  ring_nf

/-!

### B.2. The Helmholtz free energy

-/

/-- The Helmholtz free energy of the ideal paramagnet of `n` spins with moment `μ` in a field `B`
is `F = - n k_B T log (2 cosh (β μ B))`, where `β = 1 / (k_B T)` is the inverse temperature. -/
lemma paramagnet_helmholtzFreeEnergy_eq (n : ℕ) (μ B : ℝ) (T : Temperature) :
    (paramagnet n μ B).helmholtzFreeEnergy kB T =
      - n * kB * T.val * log (2 * cosh (β kB T * (μ * B))) := by
  rw [helmholtzFreeEnergy_def, paramagnet_partitionFunction_eq, log_pow]
  ring

/-!

### B.3. The mean energy

-/

/-- The mean energy of the ideal paramagnet of `n` spins with moment `μ` in a field `B` is
`U = - n μ B tanh (β μ B)`, where `β = 1 / (k_B T)` is the inverse temperature. -/
lemma paramagnet_meanEnergy_eq (n : ℕ) (μ B : ℝ) (T : Temperature) :
    (paramagnet n μ B).meanEnergy kB T = - n * (μ * B) * tanh (β kB T * (μ * B)) := by
  rw [paramagnet, meanEnergy_nsmul kB _ n T Integrable.of_finite, twoState_meanEnergy_eq,
    neg_add_cancel, sub_neg_eq_add, ← two_mul]
  ring_nf

end CanonicalEnsemble
