/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
/-!

# Two-state canonical ensemble

This module contains the definitions and properties related to the two-state
canonical ensemble.

-/

@[expose] public section

namespace CanonicalEnsemble

open Temperature
open Real MeasureTheory

variable (kB : BoltzmannConstant)

/-- The canonical ensemble corresponding to state system, with one state of energy
  `E₀` and the other state of energy `E₁`. -/
noncomputable def twoState (E₀ E₁ : ℝ) : CanonicalEnsemble (Fin 2) where
  energy := fun | 0 => E₀ | 1 => E₁
  dof := 0
  μ := Measure.count
  energy_measurable := by fun_prop

instance {E₀ E₁} : IsFinite (twoState E₀ E₁) where
  μ_eq_count := rfl
  dof_eq_zero := rfl
  phase_space_unit_eq_one := rfl

lemma twoState_partitionFunction_apply (E₀ E₁ : ℝ) (T : Temperature) :
    (twoState E₀ E₁).partitionFunction kB T = exp (- β kB T * E₀) + exp (- β kB T * E₁) := by
  rw [partitionFunction_of_fintype, twoState]
  simp [Fin.sum_univ_two]

lemma twoState_partitionFunction_apply_eq_cosh (E₀ E₁ : ℝ) (T : Temperature) :
    (twoState E₀ E₁).partitionFunction kB T =
    2 * exp (- β kB T * (E₀ + E₁) / 2) * cosh (β kB T * (E₁ - E₀) / 2) := by
  rw [twoState_partitionFunction_apply, Real.cosh_eq]
  field_simp
  simp only [mul_add, ← exp_add]
  ring_nf

@[simp]
lemma twoState_energy_fst (E₀ E₁ : ℝ) : (twoState E₀ E₁).energy 0 = E₀ := by
  rfl

@[simp]
lemma twoState_energy_snd (E₀ E₁ : ℝ) : (twoState E₀ E₁).energy 1 = E₁ := by
  rfl

/-- Probability of the first state (energy `E₀`) in closed form. -/
lemma twoState_probability_fst (E₀ E₁ : ℝ) (T : Temperature) :
    (twoState E₀ E₁).probability kB T 0 = 1 / 2 * (1 + Real.tanh (β kB T * (E₁ - E₀) / 2)) := by
  set x := β kB T * (E₁ - E₀) / 2
  set C := β kB T * (E₀ + E₁) / 2
  have hE0 : - β kB T * E₀ = x - C := by
    simp [x, C]; ring
  have hE1 : - β kB T * E₁ = -x - C := by
    simp [x, C]; ring
  rw [probability, mathematicalPartitionFunction_of_fintype]
  simp only [twoState, Fin.sum_univ_two, Fin.isValue]
  rw [hE0, hE1]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  simp only [Real.exp_sub, Real.exp_neg]
  field_simp
  ring

/-- Probability of the second state (energy `E₁`) in closed form. -/
lemma twoState_probability_snd (E₀ E₁ : ℝ) (T : Temperature) :
    (twoState E₀ E₁).probability kB T 1 = 1 / 2 * (1 - Real.tanh (β kB T * (E₁ - E₀) / 2)) := by
  set x := β kB T * (E₁ - E₀) / 2
  set C := β kB T * (E₀ + E₁) / 2
  have hE0 : - β kB T * E₀ = x - C := by
    simp [x, C]; ring
  have hE1 : - β kB T * E₁ = -x - C := by
    simp [x, C]; ring
  rw [probability, mathematicalPartitionFunction_of_fintype]
  simp only [twoState, Fin.sum_univ_two, Fin.isValue]
  rw [hE0, hE1]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  simp only [Real.exp_sub, Real.exp_neg]
  field_simp
  ring

lemma twoState_meanEnergy_eq (E₀ E₁ : ℝ) (T : Temperature) :
    (twoState E₀ E₁).meanEnergy kB T =
    (E₀ + E₁) / 2 - (E₁ - E₀) / 2 * Real.tanh (β kB T * (E₁ - E₀) / 2) := by
  rw [meanEnergy_of_fintype]
  simp [Fin.sum_univ_two, twoState_probability_fst, twoState_probability_snd]
  ring

/-- The energy variance of the two-state canonical ensemble in closed form.

Since `β kB 0 = 0`, at `T = 0` the right-hand side is `(E₁ - E₀) ^ 2 / 4`,
the same value as in the infinite-temperature limit. -/
lemma twoState_energyVariance_eq (E₀ E₁ : ℝ) (T : Temperature) :
    (twoState E₀ E₁).energyVariance kB T =
    (E₁ - E₀) ^ 2 / (4 * Real.cosh (β kB T * (E₁ - E₀) / 2) ^ 2) := by
  rw [energyVariance_of_fintype]
  simp only [Fin.sum_univ_two, twoState_energy_fst, twoState_energy_snd,
    twoState_probability_fst, twoState_probability_snd, twoState_meanEnergy_eq]
  set x := β kB T * (E₁ - E₀) / 2
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcoshSq : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp [hcosh]
    exact Real.cosh_sq_sub_sinh_sq x
  have hRHS : (E₁ - E₀) ^ 2 / (4 * Real.cosh x ^ 2) =
      (E₁ - E₀) ^ 2 / 4 * (1 - Real.tanh x ^ 2) := by
    rw [hcoshSq]
    field_simp [hcosh]
  rw [hRHS]
  field_simp
  ring

/-- The heat capacity of the two-state canonical ensemble in closed form: `k_B x² / cosh² x`,
where `x` is half the energy gap divided by the thermal energy `k_B T`. As a function of
temperature it has a peak, known as the Schottky anomaly.

The temperature is taken positive, as required by the fluctuation-dissipation theorem, from
which the result follows. -/
lemma twoState_heatCapacity_eq (E₀ E₁ : ℝ) (T : Temperature) (hT : 0 < T.val) :
    (twoState E₀ E₁).heatCapacity kB T =
    (kB : ℝ) * (β kB T * (E₁ - E₀) / 2) ^ 2 / Real.cosh (β kB T * (E₁ - E₀) / 2) ^ 2 := by
  rw [fluctuation_dissipation_theorem_finite kB _ T hT, twoState_energyVariance_eq]
  have hT' : (T.val : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [show (β kB T : ℝ) = 1 / ((kB : ℝ) * (T.val : ℝ)) from β_toReal kB T]
  field_simp
  ring

/-- A simplification of the `entropy` of the two-state canonical ensemble.

Since `β kB 0 = 0`, at `T = 0` the right-hand side evaluates to `kB * Real.log 2`.
See `twoState_entropy_eq_T_neq_zero` for the same statement carrying `T ≠ 0`. -/
lemma twoState_entropy_eq (E₀ E₁ : ℝ) (T : Temperature) :
    (twoState E₀ E₁).thermodynamicEntropy kB T =
      (kB : ℝ) * (Real.log (2 * Real.cosh (β kB T * (E₁ - E₀) / 2))
        - β kB T * (E₁ - E₀) / 2 * Real.tanh (β kB T * (E₁ - E₀) / 2)) := by
  rw [thermodynamicEntropy_eq_shannonEntropy, shannonEntropy]
  set x := β kB T * (E₁ - E₀) / 2
  have h2c : (2 : ℝ) * Real.cosh x ≠ 0 := by positivity
  have hp0 : (twoState E₀ E₁).probability kB T 0 = Real.exp x / (2 * Real.cosh x) := by
    rw [twoState_probability_fst, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
    ring
  have hp1 : (twoState E₀ E₁).probability kB T 1 = Real.exp (-x) / (2 * Real.cosh x) := by
    rw [twoState_probability_snd, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    field_simp
    ring
  rw [Fin.sum_univ_two, hp0, hp1, Real.log_div (Real.exp_ne_zero _) h2c,
    Real.log_div (Real.exp_ne_zero _) h2c, Real.log_exp, Real.log_exp]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp
  ring

/-- An instance of `twoState_entropy_eq` assuming T ≠ 0 -/
lemma twoState_entropy_eq_T_neq_zero (E₀ E₁ : ℝ) (T : Temperature) (_ : T ≠ 0) :
    (twoState E₀ E₁).thermodynamicEntropy kB T =
      (kB : ℝ) * (Real.log (2 * Real.cosh (β kB T * (E₁ - E₀) / 2))
        - β kB T * (E₁ - E₀) / 2 * Real.tanh (β kB T * (E₁ - E₀) / 2)) :=
  twoState_entropy_eq kB E₀ E₁ T

/-- A simplification of the `helmholtzFreeEnergy` of the two-state canonical ensemble. -/
lemma twoState_helmholtzFreeEnergy_eq (E₀ E₁ : ℝ) (T : Temperature) :
    (twoState E₀ E₁).helmholtzFreeEnergy kB T =
      (β kB T  * (E₀ + E₁) / 2 - Real.log
          (2 * Real.cosh (β kB T * (E₁ - E₀) / 2))) / β kB T  := by
  set x := β kB T * (E₁ - E₀) / 2
  set C := β kB T * (E₀ + E₁) / 2
  have hE0 : -β kB T * E₀ = x +(- C) := by
    simp [x, C]
    ring
  have hE1 : -β kB T * E₁ = -x + (- C) := by
    simp [x, C]
    ring
  rw [helmholtzFreeEnergy, twoState_partitionFunction_apply,
    show (T.val : ℝ) = T.toReal by rfl,hE0, hE1]
  have hfactor :
      Real.exp (x + (- C)) + Real.exp (-x + (- C)) = Real.exp (-C) * (2 * Real.cosh x) := by
    rw [Real.exp_add, Real.exp_add, Real.cosh_eq]
    ring
  rw [hfactor, Real.log_mul
        (Real.exp_pos _).ne'
        (by positivity : 2 * Real.cosh x ≠ 0)]
  simp only [Real.log_exp,Temperature.β_toReal,div_eq_mul_inv, one_mul, inv_inv]
  ring

/-- An instance of `twoState_helmholtzFreeEnergy_eq` assuming T ≠ 0 -/
lemma twoState_helmholtzFreeEnergy_eq_T_neq_zero (E₀ E₁ : ℝ) (T : Temperature) (Th : T ≠ 0) :
    (twoState E₀ E₁).helmholtzFreeEnergy kB T =
      (E₀ + E₁) / 2 - Real.log (2 * Real.cosh (β kB T * (E₁ - E₀) / 2)) / β kB T  := by
  have hTval : T.val ≠ 0 := fun h => Th (Temperature.ext h)
  have hβne : (β kB T : ℝ) ≠ 0 := (Temperature.beta_pos kB T (pos_iff_ne_zero.mpr hTval)).ne'
  rw [twoState_helmholtzFreeEnergy_eq]
  field_simp


end CanonicalEnsemble
