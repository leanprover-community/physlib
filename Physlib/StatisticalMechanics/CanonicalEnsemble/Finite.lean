/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-!
# Finite Canonical Ensemble

This file specializes the general measure-theoretic framework of the canonical ensemble to systems
with a finite number of discrete microstates. This is a common and important case in statistical
mechanics to study models like spin systems (e.g., the Ising model) and other systems with a
discrete quantum state space.

## Main Definitions and Results

The specialization is achieved through the `IsFinite` class, which asserts that:
1. The type of microstates `ι` is a `Fintype`.
2. The measure `μ` on `ι` is the standard counting measure.
3. The number of degrees of freedom `dof` is 0.
4. The `phaseSpaceunit` is 1.

These assumptions correspond to systems where the state space is fundamentally discrete, and no
semi-classical approximation from a continuous phase space is needed. Consequently, the
dimensionless physical quantities are directly equivalent to their mathematical counterparts.

The main results proved in this file are:
- The abstract integral definitions for thermodynamic quantities (partition function, mean energy)
  are shown to reduce to the familiar finite sums found in introductory texts. For example, the
  partition function becomes `Z = ∑ᵢ exp(-β Eᵢ)`.
- The abstract `thermodynamicEntropy`, defined generally for measure-theoretic systems, is proven
  to be equal to the standard `shannonEntropy` (`S = -k_B ∑ᵢ pᵢ log pᵢ`). The semi-classical
  correction terms from the general theory vanish under the `IsFinite` assumptions.
- The **fluctuation-dissipation theorem** in the form `C_V = Var(E) / (k_B T²)`, which connects the
  heat capacity `C_V` to the variance of energy fluctuations, is formally proven for these systems.
- The **maximum entropy principle**: the canonical distribution has the largest entropy among all
  distributions with the same mean energy.
- With a unique ground state, the distribution concentrates on it and entropy vanishes as `T → 0⁺`.

This file also confirms that the `IsFinite` property is preserved under the composition of
systems (addition, `nsmul`, and `congr`).

## References

* L. D. Landau & E. M. Lifshitz, Statistical Physics, Part 1, §31. [ref: landau_statphys1]
* D. Tong, Lectures on Statistical Physics, §1.3. [ref: tong_statistical_physics]
-/

@[expose] public section

namespace CanonicalEnsemble

open Real Temperature MeasureTheory
open scoped Temperature CanonicalEnsemble

variable {ι : Type} [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι)

variable {ι1 : Type} [Fintype ι1] [MeasurableSpace ι1]
  [MeasurableSingletonClass ι1] (𝓒1 : CanonicalEnsemble ι1)

/-- A finite `CanonicalEnsemble` is one whose microstates form a finite type
and whose measure is the counting measure. For such systems, the state space is
inherently discrete and dimensionless, so we require `dof = 0` and
`phaseSpaceUnit = 1`. -/
class IsFinite (𝓒 : CanonicalEnsemble ι) [Fintype ι] : Prop where
  μ_eq_count : 𝓒.μ = Measure.count
  dof_eq_zero : 𝓒.dof = 0
  phase_space_unit_eq_one : 𝓒.phaseSpaceunit = 1

instance [IsFinite 𝓒] [IsFinite 𝓒1] : IsFinite (𝓒 + 𝓒1) where
  μ_eq_count := by
    rw [μ_add]
    rw [IsFinite.μ_eq_count (𝓒:=𝓒), IsFinite.μ_eq_count (𝓒:=𝓒1)]
    refine Measure.prod_eq ?_
    intro s t hs ht
    rw [Measure.count_apply, Measure.count_apply, Measure.count_apply]
    rw [← ENat.toENNReal_mul]
    congr
    simp only [Set.encard_prod]
    · exact ht
    · exact hs
    · exact MeasurableSet.prod hs ht
  dof_eq_zero := by
    simp [IsFinite.dof_eq_zero (𝓒:=𝓒), IsFinite.dof_eq_zero (𝓒:=𝓒1)]
  phase_space_unit_eq_one := by
    simp [IsFinite.phase_space_unit_eq_one (𝓒:=𝓒)]

instance [IsFinite 𝓒] (e : ι1 ≃ᵐ ι) : IsFinite (congr 𝓒 e) where
  μ_eq_count := by
    simp [congr]
    rw [IsFinite.μ_eq_count (𝓒:=𝓒)]
    refine Measure.ext_iff.mpr ?_
    intro s hs
    rw [@MeasurableEquiv.map_apply]
    rw [Measure.count_apply, Measure.count_apply]
    simp only [ENat.toENNReal_inj]
    rw [@MeasurableEquiv.preimage_symm]
    rw [← Set.Finite.cast_ncard_eq, ← Set.Finite.cast_ncard_eq]
    congr 1
    change (e.toEmbedding '' s).ncard = _
    rw [Set.ncard_map]
    · exact Set.toFinite s
    · exact Set.toFinite (⇑e '' s)
    · exact hs
    · exact (MeasurableEquiv.measurableSet_preimage e.symm).mpr hs
  dof_eq_zero := by
    simp [IsFinite.dof_eq_zero (𝓒:=𝓒)]
  phase_space_unit_eq_one := by
    simp [IsFinite.phase_space_unit_eq_one (𝓒:=𝓒)]

instance [IsFinite 𝓒] (n : ℕ) : IsFinite (nsmul n 𝓒) where
  μ_eq_count := by
    induction n with
    | zero =>
      have : Subsingleton (Fin 0 → ι) := ⟨by intro f g; funext i; exact Fin.elim0 i⟩
      have h_cases : ∀ s : Set (Fin 0 → ι), s = ∅ ∨ s = Set.univ := fun s =>
        s.eq_empty_or_nonempty.imp_right fun ⟨y, hy⟩ =>
          Set.eq_univ_of_forall fun x => by rwa [Subsingleton.elim x y]
      refine Measure.ext (fun s _ => ?_)
      rcases h_cases s with hs | hs
      · subst hs
        simp [CanonicalEnsemble.nsmul]
      · subst hs
        simp [CanonicalEnsemble.nsmul, IsFinite.μ_eq_count (𝓒:=𝓒)]
    | succ n ih =>
      have : IsFinite (nsmul n 𝓒) := {
        μ_eq_count := ih
        dof_eq_zero := by
          simp [CanonicalEnsemble.dof_nsmul, IsFinite.dof_eq_zero (𝓒:=𝓒)]
        phase_space_unit_eq_one := by
          simp [CanonicalEnsemble.phase_space_unit_nsmul,
            IsFinite.phase_space_unit_eq_one (𝓒:=𝓒)]
      }
      let : Fintype (Fin (n+1) → ι) := inferInstance
      have h :
        ((𝓒 + nsmul n 𝓒).congr
            (MeasurableEquiv.piFinSuccAbove (fun _ => ι) 0)).μ
          = Measure.count := by rw [IsFinite.μ_eq_count]; aesop
      rw [← h]; rw [← @nsmul_succ]
  dof_eq_zero := by
    simp [CanonicalEnsemble.dof_nsmul, IsFinite.dof_eq_zero (𝓒:=𝓒)]
  phase_space_unit_eq_one := by
    simp [CanonicalEnsemble.phase_space_unit_nsmul,
      IsFinite.phase_space_unit_eq_one (𝓒:=𝓒)]

instance [IsFinite 𝓒] : IsFiniteMeasure (𝓒.μ) := by
  rw [IsFinite.μ_eq_count]
  infer_instance

/-- In the finite (counting) case a nonempty index type gives a nonzero measure. -/
instance [IsFinite 𝓒] [Nonempty ι] : NeZero 𝓒.μ := by
  refine ⟨?_⟩
  intro hμ
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hone : 𝓒.μ {i₀} = 1 := by
    simp [IsFinite.μ_eq_count (𝓒:=𝓒)]
  simp_all only [FunLike.coe_zero, Pi.zero_apply, zero_ne_one]

/-- The Shannon entropy of a finite canonical ensemble.
This is defined by the formula `S = -k_B ∑ pᵢ log pᵢ`. It is proven to be
equivalent to the `differentialEntropy` and the `thermodynamicEntropy` for systems
satisfying the `IsFinite` property. -/
noncomputable def shannonEntropy (T : Temperature) : ℝ :=
  -(kB : ℝ) * ∑ i, 𝓒.probability kB T i * log (𝓒.probability kB T i)

lemma mathematicalPartitionFunction_of_fintype [IsFinite 𝓒] (T : Temperature) :
    𝓒.mathematicalPartitionFunction kB T = ∑ i, exp (- β kB T * 𝓒.energy i) := by
  rw [mathematicalPartitionFunction_eq_integral, MeasureTheory.integral_fintype]
  simp [IsFinite.μ_eq_count]
  · rw [IsFinite.μ_eq_count]
    exact Integrable.of_finite

lemma partitionFunction_of_fintype [IsFinite 𝓒] (T : Temperature) :
    𝓒.partitionFunction kB T = ∑ i, exp (- T.β kB * 𝓒.energy i) := by
  simp [partitionFunction, mathematicalPartitionFunction_of_fintype,
        IsFinite.dof_eq_zero, IsFinite.phase_space_unit_eq_one]

@[simp]
lemma μBolt_of_fintype (T : Temperature) [IsFinite 𝓒] (i : ι) :
    (𝓒.μBolt kB T).real {i} = Real.exp (- β kB T * 𝓒.energy i) := by
  rw [μBolt]
  simp only [neg_mul]
  rw [@measureReal_def]
  simp [IsFinite.μ_eq_count]
  exact Real.exp_nonneg _

instance {T} [IsFinite 𝓒] : IsFiniteMeasure (𝓒.μBolt kB T) := by
  rw [μBolt]
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact HasFiniteIntegral.of_finite

@[simp]
lemma μProd_of_fintype (T : Temperature) [IsFinite 𝓒] (i : ι) :
    (𝓒.μProd kB T).real {i} = 𝓒.probability kB T i := by
  rw [μProd]
  simp [probability]
  rw [inv_mul_eq_div]
  rfl

lemma meanEnergy_of_fintype [IsFinite 𝓒] (T : Temperature) :
    𝓒.meanEnergy kB T = ∑ i, 𝓒.energy i * 𝓒.probability kB T i := by
  simp [meanEnergy]
  rw [MeasureTheory.integral_fintype]
  simp [mul_comm]
  exact Integrable.of_finite

end CanonicalEnsemble
namespace CanonicalEnsemble
open Real Temperature MeasureTheory
open scoped Temperature CanonicalEnsemble

variable {ι : Type} [Fintype ι] [MeasurableSpace ι]
  (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι)

variable {ι1 : Type} [Fintype ι1] [MeasurableSpace ι1]
  (𝓒1 : CanonicalEnsemble ι1)

lemma entropy_of_fintype (T : Temperature) :
    𝓒.shannonEntropy kB T =
      - (kB : ℝ) * ∑ i, 𝓒.probability kB T i * log (𝓒.probability kB T i) := by
  simp [shannonEntropy]

lemma probability_le_one
    [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] (T : Temperature) (i : ι) :
    𝓒.probability kB T i ≤ 1 := by
  have hZpos : 0 < 𝓒.mathematicalPartitionFunction kB T := by
    rw [mathematicalPartitionFunction_of_fintype]
    exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  rw [probability, div_le_one hZpos, mathematicalPartitionFunction_of_fintype]
  simpa [neg_mul] using Finset.single_le_sum
    (f := fun j : ι => Real.exp (- β kB T * 𝓒.energy j)) (fun j _ => Real.exp_nonneg _)
    (Finset.mem_univ i)

/-- Finite specialization: strict positivity of the mathematical partition function. -/
lemma mathematicalPartitionFunction_pos_finite
    [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] (T : Temperature) :
    0 < 𝓒.mathematicalPartitionFunction kB T := by
  simpa using (CanonicalEnsemble.mathematicalPartitionFunction_pos kB (𝓒:=𝓒) T)

/-- Finite specialization: strict positivity of the (physical) partition function. -/
lemma partitionFunction_pos_finite
    [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] (T : Temperature) :
    0 < 𝓒.partitionFunction kB T := by
  simpa [partitionFunction, IsFinite.dof_eq_zero (𝓒:=𝓒),
        IsFinite.phase_space_unit_eq_one (𝓒:=𝓒), pow_zero]
    using mathematicalPartitionFunction_pos_finite kB (𝓒:=𝓒) (T:=T)

/-- The Helmholtz free energy of a finite canonical ensemble at positive temperature is at most
the energy of every microstate, and so at most the ground-state energy. This holds because the
partition function is at least the Boltzmann factor of any single microstate. -/
lemma helmholtzFreeEnergy_le_energy [MeasurableSingletonClass ι] [IsFinite 𝓒]
    (T : Temperature) (hT : 0 < T.val) (i : ι) :
    𝓒.helmholtzFreeEnergy kB T ≤ 𝓒.energy i := by
  have hle : exp (- T.β kB * 𝓒.energy i) ≤ 𝓒.partitionFunction kB T := by
    rw [partitionFunction_of_fintype]
    exact Finset.single_le_sum (f := fun j => exp (- T.β kB * 𝓒.energy j))
      (fun j _ => (exp_pos _).le) (Finset.mem_univ i)
  have hlog := Real.log_le_log (exp_pos _) hle
  rw [log_exp] at hlog
  have hT' : (0 : ℝ) < T.val := by exact_mod_cast hT
  have hkβT : T.val * ((kB : ℝ) * (T.β kB : ℝ)) = 1 := by
    rw [kB_mul_beta kB T hT, mul_one_div, div_self hT'.ne']
  have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos kB.val_pos hT').le
  rw [show (kB : ℝ) * T.val * (- T.β kB * 𝓒.energy i) = - 𝓒.energy i by
    linear_combination (- 𝓒.energy i) * hkβT] at hmul
  rw [helmholtzFreeEnergy_def]
  linarith

/-- Finite specialization: non-negativity (indeed positivity) of probabilities. -/
lemma probability_nonneg_finite
    [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] (T : Temperature) (i : ι) :
    0 ≤ 𝓒.probability kB T i := by
  unfold probability
  have hZpos := mathematicalPartitionFunction_pos_finite kB (𝓒:=𝓒) (T:=T)
  exact div_nonneg (Real.exp_nonneg _) hZpos.le

/-- The sum of probabilities over all microstates is 1. -/
lemma sum_probability_eq_one
    [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] (T : Temperature) :
    ∑ i, 𝓒.probability kB T i = 1 := by
  have hZne : 𝓒.mathematicalPartitionFunction kB T ≠ 0 :=
    (mathematicalPartitionFunction_pos_finite kB 𝓒 T).ne'
  simp_rw [probability, ← Finset.sum_div, ← mathematicalPartitionFunction_of_fintype]
  exact div_self hZne

/-- For any distribution `p` on the microstates with `∑ᵢ pᵢ = 1`,
`∑ᵢ pᵢ log qᵢ = -β ∑ᵢ Eᵢ pᵢ - log Z`, where `qᵢ` is the canonical probability of microstate `i`,
`Eᵢ` its energy and `Z` the partition function. -/
lemma sum_mul_log_probability [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι]
    (T : Temperature) (p : ι → ℝ) (hp1 : ∑ i, p i = 1) :
    ∑ i, p i * log (𝓒.probability kB T i) =
      -(T.β kB : ℝ) * ∑ i, 𝓒.energy i * p i - log (𝓒.mathematicalPartitionFunction kB T) := by
  simp_rw [log_probability, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Gibbs' inequality: for any probability distribution `p` on the microstates,
`∑ᵢ pᵢ log qᵢ ≤ ∑ᵢ pᵢ log pᵢ`, where `qᵢ` is the canonical probability of microstate `i`. -/
lemma sum_mul_log_probability_le [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι]
    (T : Temperature) (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ i, p i * log (𝓒.probability kB T i) ≤ ∑ i, p i * log (p i) := by
  have hq := probability_pos kB 𝓒 T
  have key (i : ι) : p i * log (𝓒.probability kB T i) - p i * log (p i) ≤
      𝓒.probability kB T i - p i := by
    rcases (hp0 i).eq_or_lt with h | h
    · rw [← h]
      simpa using (hq i).le
    · rw [← mul_sub, ← log_div (hq i).ne' h.ne']
      calc p i * log (𝓒.probability kB T i / p i)
          ≤ p i * (𝓒.probability kB T i / p i - 1) :=
            mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hq i) h)) h.le
        _ = 𝓒.probability kB T i - p i := by field_simp
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_probability_eq_one, hp1,
    sub_self] at hsum
  linarith

/-- The entropy of a finite canonical ensemble (Shannon entropy) is non-negative. -/
lemma entropy_nonneg [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] (T : Temperature) :
    0 ≤ 𝓒.shannonEntropy kB T := by
  have hsum : ∑ i, 𝓒.probability kB T i * log (𝓒.probability kB T i) ≤ 0 :=
    Fintype.sum_nonpos fun i =>
      mul_nonpos_iff.2 <| Or.inl ⟨probability_nonneg_finite kB 𝓒 T i,
        Real.log_nonpos (probability_nonneg_finite kB 𝓒 T i) (probability_le_one kB 𝓒 T i)⟩
  rw [shannonEntropy, neg_mul, neg_nonneg]
  exact mul_nonpos_iff.2 <| Or.inl ⟨kB.val_pos.le, hsum⟩

/-- The entropy of a finite canonical ensemble with `N` microstates is at most `kB log N`, which is
  the entropy of `N` equally likely microstates. This is Jensen's inequality for the logarithm. -/
lemma shannonEntropy_le_log_card [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι]
    (T : Temperature) : 𝓒.shannonEntropy kB T ≤ kB * log (Fintype.card ι) := by
  have hpos := probability_pos kB 𝓒 T
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
    (p := fun i => (𝓒.probability kB T i)⁻¹) (fun i _ => (hpos i).le)
    (sum_probability_eq_one kB 𝓒 T) (fun i _ => inv_pos.2 (hpos i))
  simp only [smul_eq_mul, log_inv, mul_neg, Finset.sum_neg_distrib,
    mul_inv_cancel₀ (hpos _).ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hjensen
  rw [shannonEntropy, neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left hjensen kB.val_pos.le

lemma shannonEntropy_eq_differentialEntropy
    [MeasurableSingletonClass ι] [IsFinite 𝓒] (T : Temperature) :
    𝓒.shannonEntropy kB T = 𝓒.differentialEntropy kB T := by
  simp [shannonEntropy, differentialEntropy, integral_fintype, μProd_of_fintype]

/-- In the finite, nonempty case the thermodynamic and Shannon entropies coincide.
All semi-classical correction factors vanish (`dof = 0`, `phaseSpaceUnit = 1`),
so the absolute thermodynamic entropy reduces to the discrete Shannon form. -/
theorem thermodynamicEntropy_eq_shannonEntropy [MeasurableSingletonClass ι] [IsFinite 𝓒]
    (T : Temperature) :-- (hT : 0 < T.val) :
    𝓒.thermodynamicEntropy kB T = 𝓒.shannonEntropy kB T := by
  have h_thermo_eq_diff :
      𝓒.thermodynamicEntropy kB T = 𝓒.differentialEntropy kB T := by
    unfold CanonicalEnsemble.thermodynamicEntropy
      CanonicalEnsemble.differentialEntropy
    have h_log :
        (fun i => Real.log (𝓒.physicalProbability kB T i))
          = (fun i => Real.log (𝓒.probability kB T i)) := by
      funext i
      simp [CanonicalEnsemble.physicalProbability,
            IsFinite.dof_eq_zero (𝓒:=𝓒),
            IsFinite.phase_space_unit_eq_one (𝓒:=𝓒)]
    simp_all only [physicalProbability_def]
  have h_shannon :
      𝓒.shannonEntropy kB T = 𝓒.differentialEntropy kB T :=
    (shannonEntropy_eq_differentialEntropy kB (𝓒:=𝓒) T)
  calc
    𝓒.thermodynamicEntropy kB T
        = 𝓒.differentialEntropy kB T := h_thermo_eq_diff
    _ = 𝓒.shannonEntropy kB T := h_shannon.symm

open Real Temperature MeasureTheory
open scoped Temperature CanonicalEnsemble BigOperators ENNReal NNReal

/-! ## Fluctuations in Finite Systems -/

section FluctuationsFinite

lemma meanSquareEnergy_of_fintype [MeasurableSingletonClass ι] [IsFinite 𝓒] (T : Temperature) :
    𝓒.meanSquareEnergy kB T = ∑ i, (𝓒.energy i)^2 * 𝓒.probability kB T i := by
  simp [CanonicalEnsemble.meanSquareEnergy]
  rw [MeasureTheory.integral_fintype]
  simp [μProd_of_fintype, mul_comm]
  exact Integrable.of_finite

lemma energyVariance_of_fintype
    [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] (T : Temperature) :
    𝓒.energyVariance kB T =
      (∑ i, (𝓒.energy i)^2 * 𝓒.probability kB T i) - (𝓒.meanEnergy kB T)^2 := by
  have hE_int := Integrable.of_finite (f := 𝓒.energy) (μ := 𝓒.μProd kB T)
  have hE2_int := Integrable.of_finite (f := fun i => (𝓒.energy i)^2) (μ := 𝓒.μProd kB T)
  rw [CanonicalEnsemble.energyVariance_eq_meanSquareEnergy_sub_meanEnergy_sq kB 𝓒 T hE_int hE2_int]
  rw [meanSquareEnergy_of_fintype]

/-! ## β-parameterization for finite systems -/

/-- The finite-sum partition function as a real function of the inverse temperature `b = β`,
defined by `Z(b) = ∑ i exp (-b * 𝓒.energy i)`. -/
noncomputable def mathematicalPartitionFunctionBetaReal (b : ℝ) : ℝ :=
  ∑ i, Real.exp (-b * 𝓒.energy i)

lemma mathematicalPartitionFunctionBetaReal_pos [Nonempty ι] (b : ℝ) :
    0 < 𝓒.mathematicalPartitionFunctionBetaReal b := by
  apply Finset.sum_pos
  · intro i _; exact Real.exp_pos _
  · exact Finset.univ_nonempty

/-- For inverse temperature `b = β`, the (real-valued) Boltzmann probability of microstate `i`,
given by `exp (-b * E i) / Z(b)` where `Z(b) = ∑ i exp (-b * E i)`. -/
noncomputable def probabilityBetaReal (b : ℝ) (i : ι) : ℝ :=
  Real.exp (-b * 𝓒.energy i) / 𝓒.mathematicalPartitionFunctionBetaReal b

/-- The mean energy as a function of inverse temperature `b = β` in the finite case,
defined by `U(b) = ∑ i, E i * p_b i` with `p_b i = exp (-b * E i) / Z(b)` and `Z(b) = ∑ i,
exp (-b * E i)`. -/
noncomputable def meanEnergyBetaReal (b : ℝ) : ℝ :=
  ∑ i, 𝓒.energy i * 𝓒.probabilityBetaReal b i

lemma meanEnergy_Beta_eq_finite [MeasurableSingletonClass ι] [IsFinite 𝓒] (b : ℝ) (hb : 0 < b) :
    𝓒.meanEnergyBeta kB b = 𝓒.meanEnergyBetaReal b := by
  let T := Temperature.ofβ kB (Real.toNNReal b)
  have hT_beta : (T.β kB : ℝ) = b := by
    simp [T, Real.toNNReal_of_nonneg hb.le]
  rw [meanEnergyBeta, meanEnergy_of_fintype kB 𝓒 T, meanEnergyBetaReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [CanonicalEnsemble.probability, probabilityBetaReal,
        mathematicalPartitionFunction_of_fintype, mathematicalPartitionFunctionBetaReal, hT_beta]

lemma differentiable_meanEnergyBetaReal
    [Nonempty ι] : Differentiable ℝ 𝓒.meanEnergyBetaReal := by
  unfold meanEnergyBetaReal probabilityBetaReal mathematicalPartitionFunctionBetaReal
  refine Differentiable.fun_sum (by
    intro i _
    refine (Differentiable.div ?_ ?_ ?_).const_mul (𝓒.energy i)
    · apply Differentiable.exp; simp
    · refine Differentiable.fun_sum ?_; intro j _; apply Differentiable.exp; simp
    · intro x; exact (mathematicalPartitionFunctionBetaReal_pos 𝓒 x).ne')

/-! Derivatives of Z and numerator -/

lemma differentiable_mathematicalPartitionFunctionBetaReal :
    Differentiable ℝ 𝓒.mathematicalPartitionFunctionBetaReal := by
  unfold mathematicalPartitionFunctionBetaReal
  refine Differentiable.fun_sum ?_; intro i _; simp

/-- The numerator in the finite-sum expression of the mean energy as a function of the
inverse temperature `b = β`,
namely `∑ i, E i * exp (-b * E i)` (so that `U(b) = meanEnergyNumerator b / Z(b)`). -/
noncomputable def meanEnergyNumerator (b : ℝ) : ℝ :=
  ∑ i, 𝓒.energy i * Real.exp (-b * 𝓒.energy i)

lemma differentiable_meanEnergyNumerator :
    Differentiable ℝ 𝓒.meanEnergyNumerator := by
  unfold meanEnergyNumerator
  refine Differentiable.fun_sum ?_; intro i _; apply Differentiable.const_mul; simp

lemma deriv_mathematicalPartitionFunctionBetaReal (b : ℝ) :
    deriv 𝓒.mathematicalPartitionFunctionBetaReal b = -𝓒.meanEnergyNumerator b := by
  unfold mathematicalPartitionFunctionBetaReal meanEnergyNumerator
  have hd : ∀ c : ℝ, HasDerivAt (fun x => Real.exp (-x * c)) (-c * Real.exp (-b * c)) b := by
    intro c
    have h : HasDerivAt (fun x => -x * c) (-c) b := by
      simpa using (hasDerivAt_id b).neg.mul_const c
    simpa [mul_comm] using h.exp
  have h_sum : HasDerivAt (fun x => ∑ i, Real.exp (-x * 𝓒.energy i))
      (∑ i, -𝓒.energy i * Real.exp (-b * 𝓒.energy i)) b :=
    HasDerivAt.fun_sum fun i _ => hd (𝓒.energy i)
  simpa [Finset.sum_neg_distrib] using h_sum.deriv

lemma deriv_meanEnergyNumerator (b : ℝ) :
    deriv 𝓒.meanEnergyNumerator b =
      -∑ i, (𝓒.energy i)^2 * Real.exp (-b * 𝓒.energy i) := by
  unfold meanEnergyNumerator
  have hd : ∀ c : ℝ, HasDerivAt (fun x => Real.exp (-x * c)) (-c * Real.exp (-b * c)) b := by
    intro c
    have h : HasDerivAt (fun x => -x * c) (-c) b := by
      simpa using (hasDerivAt_id b).neg.mul_const c
    simpa [mul_comm] using h.exp
  have h_sum : HasDerivAt (fun x => ∑ i, 𝓒.energy i * Real.exp (-x * 𝓒.energy i))
      (∑ i, -(𝓒.energy i)^2 * Real.exp (-b * 𝓒.energy i)) b := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa [sq, mul_comm, mul_left_comm, mul_assoc] using
      (hd (𝓒.energy i)).const_mul (𝓒.energy i)
  simpa [Finset.sum_neg_distrib, sq, mul_comm, mul_left_comm, mul_assoc] using h_sum.deriv

/-! Quotient rule: dU/db = U^2 - ⟨E^2⟩_β -/

variable [Nonempty ι]

lemma deriv_meanEnergyBetaReal (b : ℝ) :
    deriv 𝓒.meanEnergyBetaReal b =
    (𝓒.meanEnergyBetaReal b)^2 - ∑ i, (𝓒.energy i)^2 * 𝓒.probabilityBetaReal b i := by
  have hN_diff := (differentiable_meanEnergyNumerator 𝓒) b
  have hZ_diff := (differentiable_mathematicalPartitionFunctionBetaReal 𝓒) b
  have hZ_ne : 𝓒.mathematicalPartitionFunctionBetaReal b ≠ 0 :=
    (mathematicalPartitionFunctionBetaReal_pos 𝓒 b).ne'
  have hU : 𝓒.meanEnergyBetaReal
      = 𝓒.meanEnergyNumerator / 𝓒.mathematicalPartitionFunctionBetaReal := by
    funext x
    simp [meanEnergyBetaReal, probabilityBetaReal, meanEnergyNumerator,
          mathematicalPartitionFunctionBetaReal, Pi.div_apply, Finset.sum_div, mul_div_assoc]
  have hprob : ∑ i, (𝓒.energy i)^2 * 𝓒.probabilityBetaReal b i
      = (∑ i, (𝓒.energy i)^2 * Real.exp (-b * 𝓒.energy i))
          / 𝓒.mathematicalPartitionFunctionBetaReal b := by
    simp [probabilityBetaReal, Finset.sum_div, mul_div_assoc]
  rw [hprob, hU, deriv_div hN_diff hZ_diff hZ_ne, deriv_meanEnergyNumerator,
      deriv_mathematicalPartitionFunctionBetaReal, Pi.div_apply]
  set S2 := ∑ i, (𝓒.energy i) ^ 2 * Real.exp (-b * 𝓒.energy i)
  field_simp
  ring

/-- (∂U/∂β) = -Var(E) for finite systems. -/
lemma derivWithin_meanEnergy_Beta_eq_neg_variance
    [MeasurableSingletonClass ι][𝓒.IsFinite] (T : Temperature) (hT_pos : 0 < T.val) :
    derivWithin (𝓒.meanEnergyBeta kB) (Set.Ioi 0) (T.β kB : ℝ) = - 𝓒.energyVariance kB T := by
  let β₀ := (T.β kB : ℝ)
  have hβ₀_pos : 0 < β₀ := beta_pos kB T hT_pos
  have h_eq_on : Set.EqOn (𝓒.meanEnergyBeta kB) 𝓒.meanEnergyBetaReal (Set.Ioi 0) := by
    intro b hb; exact meanEnergy_Beta_eq_finite kB 𝓒 b hb
  rw [derivWithin_congr h_eq_on (h_eq_on hβ₀_pos)]
  have h_diff : DifferentiableAt ℝ 𝓒.meanEnergyBetaReal β₀ :=
    (differentiable_meanEnergyBetaReal 𝓒) β₀
  rw [h_diff.derivWithin (uniqueDiffOn_Ioi 0 β₀ hβ₀_pos)]
  rw [deriv_meanEnergyBetaReal 𝓒 β₀]
  have h_U_eq : 𝓒.meanEnergyBetaReal β₀ = 𝓒.meanEnergy kB T := by
    rw [← meanEnergy_Beta_eq_finite kB 𝓒 β₀ hβ₀_pos]
    simp [meanEnergyBeta]
    simp_all only [NNReal.coe_pos, toNNReal_coe, ofβ_β, β₀]
  have h_prob_eq (i : ι) : 𝓒.probabilityBetaReal β₀ i = 𝓒.probability kB T i := by
    unfold probabilityBetaReal CanonicalEnsemble.probability
    congr 1
    · unfold mathematicalPartitionFunctionBetaReal
      rw [mathematicalPartitionFunction_of_fintype]
  rw [h_U_eq]
  simp_rw [h_prob_eq]
  rw [energyVariance_of_fintype kB 𝓒 T]
  ring

/-- FDT for finite canonical ensembles: C_V = Var(E) / (k_B T²). -/
theorem fluctuation_dissipation_theorem_finite
    [MeasurableSingletonClass ι] [𝓒.IsFinite] (T : Temperature) (hT_pos : 0 < T.val) :
    𝓒.heatCapacity kB T = 𝓒.energyVariance kB T / ((kB : ℝ) * (T.val : ℝ)^2) := by
  have hβ₀_pos : 0 < (T.β kB : ℝ) := beta_pos kB T hT_pos
  let β₀ := (T.β kB : ℝ)
  have h_diff_U_beta : DifferentiableWithinAt ℝ (𝓒.meanEnergyBeta kB) (Set.Ioi 0) β₀ := by
    have h_eq_on : Set.EqOn (𝓒.meanEnergyBeta kB) 𝓒.meanEnergyBetaReal (Set.Ioi 0) := by
      intro b hb; exact meanEnergy_Beta_eq_finite kB 𝓒 b hb
    have h_diff' := (differentiable_meanEnergyBetaReal 𝓒) (T.β kB : ℝ)
    exact DifferentiableWithinAt.congr_of_eventuallyEq h_diff'.differentiableWithinAt
      (eventuallyEq_nhdsWithin_of_eqOn h_eq_on) (h_eq_on hβ₀_pos)
  have h_Var_eq_neg_dUdβ := derivWithin_meanEnergy_Beta_eq_neg_variance kB 𝓒 T hT_pos
  exact CanonicalEnsemble.fluctuation_dissipation_energy_parametric kB 𝓒 T hT_pos
    (by simp_all only [NNReal.coe_pos, neg_neg, β₀]) h_diff_U_beta

/-- The heat capacity of a finite canonical ensemble is non-negative at positive temperature.
By the fluctuation-dissipation theorem it is the energy variance divided by `k_B T²`. -/
lemma heatCapacity_nonneg
    [MeasurableSingletonClass ι] [𝓒.IsFinite] (T : Temperature) (hT_pos : 0 < T.val) :
    0 ≤ 𝓒.heatCapacity kB T := by
  rw [fluctuation_dissipation_theorem_finite kB 𝓒 T hT_pos]
  exact div_nonneg (energyVariance_nonneg kB 𝓒 T) (mul_nonneg kB.val_nonneg (sq_nonneg _))

end FluctuationsFinite

/-! ## The maximum entropy principle -/

section MaximumEntropy

variable [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι]

/-- The maximum entropy principle: among all probability distributions `p` on the microstates
with the same mean energy as the canonical ensemble at temperature `T`, the canonical
distribution has the largest entropy `-k_B ∑ᵢ pᵢ log pᵢ`, where `pᵢ` is the probability that `p`
gives to microstate `i` and `k_B` is Boltzmann's constant. This includes `T = 0`, where `β = 0`
and the canonical distribution is uniform. -/
theorem maximum_entropy_principle (T : Temperature) (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (hE : ∑ i, 𝓒.energy i * p i = 𝓒.meanEnergy kB T) :
    -(kB : ℝ) * ∑ i, p i * log (p i) ≤ 𝓒.shannonEntropy kB T := by
  have h := mul_le_mul_of_nonneg_left (sum_mul_log_probability_le kB 𝓒 T p hp0 hp1) kB.val_pos.le
  rw [sum_mul_log_probability kB 𝓒 T p hp1, hE] at h
  rw [shannonEntropy_eq_differentialEntropy,
    differentialEntropy_eq_kB_beta_meanEnergy_add_kB_log_mathZ kB 𝓒 T .of_finite]
  linarith

end MaximumEntropy

/-! ## Zero-temperature limit -/

section ZeroTemperatureLimit

open Filter Topology

variable [MeasurableSingletonClass ι] [IsFinite 𝓒] (i₀ : ι)
  (hmin : ∀ j, j ≠ i₀ → 𝓒.energy i₀ < 𝓒.energy j)

include hmin

/-- The probability of each excited state tends to zero as `T → 0⁺`. -/
lemma tendsto_probability_excited_state (j : ι) (hj : j ≠ i₀) :
    Tendsto (fun t : ℝ => 𝓒.probability kB (ofNNReal t.toNNReal) j) (𝓝[>] 0) (𝓝 0) := by
  let : Nonempty ι := ⟨i₀⟩
  have hgap := (tendsto_betaFromReal_nhdsWithin_zero kB).atTop_mul_const_of_neg
    (sub_neg.mpr (hmin j hj))
  refine squeeze_zero (fun t => 𝓒.probability_nonneg_finite kB _ j) ?_
    (tendsto_exp_atBot.comp hgap)
  intro t
  have h := log_nonpos (𝓒.probability_nonneg_finite kB (ofNNReal t.toNNReal) i₀)
    (𝓒.probability_le_one kB _ _)
  apply le_exp_of_log_le
  rw [log_probability] at h
  simp only [log_probability, betaFromReal]
  linarith only [h]

/-- The probability of the unique ground state tends to one as `T → 0⁺`. -/
lemma tendsto_probability_unique_ground_state :
    Tendsto (fun t : ℝ => 𝓒.probability kB (ofNNReal t.toNNReal) i₀) (𝓝[>] 0) (𝓝 1) := by
  classical
  let : Nonempty ι := ⟨i₀⟩
  let p := fun j (t : ℝ) => 𝓒.probability kB (ofNNReal t.toNNReal) j
  have hsum := tendsto_finsetSum (f := p) (a := fun _ => 0) (Finset.univ.erase i₀)
    (fun j hj => 𝓒.tendsto_probability_excited_state kB i₀ hmin j (Finset.ne_of_mem_erase hj))
  rw [Finset.sum_const_zero] at hsum
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  rw [sub_zero] at h
  refine h.congr fun t => sub_eq_of_eq_add ?_
  exact ((Finset.add_sum_erase Finset.univ (𝓒.probability kB _) (Finset.mem_univ i₀)).trans
    (𝓒.sum_probability_eq_one kB _)).symm

/-- The mean energy tends to the energy of the unique ground state as `T → 0⁺`. -/
lemma tendsto_meanEnergy_unique_ground_state :
    Tendsto (fun t : ℝ => 𝓒.meanEnergy kB (ofNNReal t.toNNReal)) (𝓝[>] 0) (𝓝 (𝓒.energy i₀)) := by
  classical
  simp_rw [meanEnergy_of_fintype]
  have h : (∑ j : ι, if j = i₀ then 𝓒.energy i₀ else 0) = 𝓒.energy i₀ := by simp
  rw [← h]
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases hj : j = i₀
  · subst j
    simpa using (𝓒.tendsto_probability_unique_ground_state kB i₀ hmin).const_mul (𝓒.energy i₀)
  simpa [hj] using (𝓒.tendsto_probability_excited_state kB i₀ hmin j hj).const_mul (𝓒.energy j)

/-- For a unique ground state, the Shannon entropy tends to zero as `T → 0⁺`. -/
lemma tendsto_shannonEntropy_unique_ground_state :
    Tendsto (fun t : ℝ => 𝓒.shannonEntropy kB (ofNNReal t.toNNReal)) (𝓝[>] 0) (𝓝 0) := by
  let p := fun j (t : ℝ) => 𝓒.probability kB (ofNNReal t.toNNReal) j
  have h (j : ι) : Tendsto (fun t => p j t * log (p j t)) (𝓝[>] 0) (𝓝 0) := by
    by_cases hj : j = i₀
    · subst j
      simpa only [Function.comp_def, log_one, mul_zero] using
        (continuous_mul_log.tendsto 1).comp (𝓒.tendsto_probability_unique_ground_state kB i₀ hmin)
    simpa only [Function.comp_def, zero_mul] using
      (continuous_mul_log.tendsto 0).comp (𝓒.tendsto_probability_excited_state kB i₀ hmin j hj)
  simpa only [shannonEntropy, Finset.sum_const_zero, mul_zero] using
    (tendsto_finsetSum Finset.univ (fun j _ => h j)).const_mul (-(kB : ℝ))

/-- For a unique ground state, the thermodynamic entropy tends to zero as `T → 0⁺`. -/
lemma tendsto_thermodynamicEntropy_unique_ground_state :
    Tendsto (fun t : ℝ => 𝓒.thermodynamicEntropy kB (ofNNReal t.toNNReal)) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [thermodynamicEntropy_eq_shannonEntropy]
  exact 𝓒.tendsto_shannonEntropy_unique_ground_state kB i₀ hmin

end ZeroTemperatureLimit

end CanonicalEnsemble
