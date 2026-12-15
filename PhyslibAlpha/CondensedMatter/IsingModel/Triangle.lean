/-
Copyright (c) 2026 HyangMin Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HyangMin Jeong
-/
module

public import PhyslibAlpha.CondensedMatter.IsingModel.CanonicalEnsemble

/-!

# Partition function of an Ising triangle

The eight spin configurations of a triangle in zero field fall into two groups.

## i. Overview

The two uniform configurations have three parallel bonds and energy `-3 * J`.
Each of the six remaining configurations has one parallel bond and energy `J`.
For antiferromagnetic exchange (`J < 0`), the triangle cannot have three
antiparallel bonds. This leaves six ground states.

Summing the Boltzmann weights gives the partition function for any exchange
coupling `J`. When `J = 0`, all eight configurations have the same energy.

## ii. Key results

- `energy_triangle` gives the energy according to whether all spins agree.
- `partitionFunction_triangle` sums the contributions of the two groups.

## iii. Table of contents

- A. Energy in zero field
- B. Partition function

## iv. References

* A. Pelizzola and M. Pretti, Properties of some mean-field like approximations for the
  triangular Ising antiferromagnet, p. 1. [ref: pelizzola_pretti_triangle]
  https://arxiv.org/pdf/cond-mat/9902043#page=1

-/

@[expose] public section

namespace CondensedMatter.IsingModel

open Finset Real Temperature

/-! ## A. Energy in zero field -/

/-- The Ising model on three mutually adjacent vertices, without an applied field. -/
def triangle (J : ℝ) : IsingModel (⊤ : SimpleGraph (Fin 3)) := ⟨J, 0⟩

/-- The two uniform configurations have energy `-3 * J` for exchange coupling `J`.
Every other configuration has one parallel bond and energy `J`. -/
lemma energy_triangle (J : ℝ) (σ : Fin 3 → Bool) :
    (triangle J).energy univ σ = if ∀ i, σ i = σ 0 then -3 * J else J := by
  simp only [energy, triangle, pairSpin, SimpleGraph.top_adj, Fin.sum_univ_three,
    Fin.forall_fin_succ]
  cases h₀ : σ 0 <;> cases h₁ : σ 1 <;> cases h₂ : σ 2 <;>
    norm_num [spin, h₀, h₁, h₂] <;> ring

/-! ## B. Partition function -/

/-- The partition function of an Ising triangle in zero field.
The physical formula applies at positive temperature. Substituting zero
for the temperature in Lean gives zero inverse temperature and a sum of eight.
The physical zero-temperature limit requires a separate argument. -/
lemma partitionFunction_triangle (J : ℝ) (kB : BoltzmannConstant) (T : Temperature) :
    (triangle J).canonicalEnsemble.partitionFunction kB T =
      2 * exp (3 * β kB T * J) + 6 * exp (-β kB T * J) := by
  rw [CanonicalEnsemble.partitionFunction_of_fintype]
  simp only [canonicalEnsemble_energy, energy_triangle, mul_ite, apply_ite exp]
  rw [sum_ite]
  have uniform : (univ.filter fun σ : Fin 3 → Bool => ∀ i, σ i = σ 0).card = 2 := by decide
  have mixed : (univ.filter fun σ : Fin 3 → Bool => ¬ ∀ i, σ i = σ 0).card = 6 := by decide
  simp only [sum_const, uniform, mixed, nsmul_eq_mul, Nat.cast_ofNat]
  ring_nf

end CondensedMatter.IsingModel
