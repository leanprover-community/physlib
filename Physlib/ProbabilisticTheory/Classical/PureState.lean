/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.NormalState
public import Physlib.Mathematics.ForMathlib.ZeroOneMeasure

/-!
# Classical states decompose uniquely into pure states

Every normal classical state is a mixture of pure states in exactly one way.

## i. Overview

A normal state is a probability distribution over configurations. When countably many events tell
the configurations apart the pure normal states are exactly the Dirac states `δₓ`, one for each
configuration `x`. A normal state is therefore a probability distribution over pure states. Its
expectation value of an observable is the average of the expectation values in these pure states.

## ii. Key results

- `ProbabilisticTheory.Classical.mixtureEquiv` : every normal state is the mixture of exactly one
  probability distribution on the pure normal states.
- `ProbabilisticTheory.Classical.mixtureEquiv_apply` : the mixture of `ν` assigns each observable
  the average `∫ ω(f) dν(ω)` of its expectation values.
- `ProbabilisticTheory.Classical.configurationEquiv` : when countably many events tell the
  configurations apart the pure normal states are the configurations, as measurable spaces.
- `ProbabilisticTheory.Classical.isZeroOneMeasure_of_isPure` : the distribution of a pure normal
  state only takes the values `0` and `1`.

## iii. Table of contents

- A. Conditioning cannot split a pure state
- B. The pure normal states are the configurations
- C. Every normal state is the mixture of exactly one distribution of pure states

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-! ## A. Conditioning cannot split a pure state -/

/-- Conditioning the distribution of a pure state on an event of probability strictly between `0`
and `1` does not change it. -/
lemma cond_eq_of_isPure (h : (ofDistribution μ).IsPure) {s : Set X} (hs : MeasurableSet s)
    (h0 : μ s ≠ 0) (h1 : μ sᶜ ≠ 0) : μ[|s] = μ := by
  have := cond_isProbabilityMeasure h0
  have := cond_isProbabilityMeasure h1
  have hmix : Channel.mix (ofDistribution μ[|s]) (ofDistribution μ[|sᶜ])
      ⟨μ.real s, measureReal_nonneg, measureReal_le_one⟩ = ofDistribution μ := by
    ext f
    change μ.real s * ∫ x, f x ∂μ[|s] + (1 - μ.real s) * ∫ x, f x ∂μ[|sᶜ] = ∫ x, f x ∂μ
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← measureReal_def, ← probReal_compl_eq_one_sub hs]
    rw [mul_inv_cancel_left₀ ((measureReal_ne_zero_iff).mpr h0),
      mul_inv_cancel_left₀ ((measureReal_ne_zero_iff).mpr h1),
      integral_add_compl hs (integrable f _)]
  exact ofDistribution_injective _ (Channel.isExtreme_iff_forall_mix_eq.mp h _ _ _
    (ENNReal.toReal_pos h0 (measure_ne_top _ _)) (show μ.real s < 1 from sub_pos.mp <|
      probReal_compl_eq_one_sub hs (μ := μ) ▸ ENNReal.toReal_pos h1 (measure_ne_top _ _)) hmix)

/-- The distribution of a pure state only takes the values `0` and `1`. -/
lemma isZeroOneMeasure_of_isPure (h : (ofDistribution μ).IsPure) : IsZeroOneMeasure μ where
  zero_one₀ s hs := by
    by_contra! hne
    have h1 : μ sᶜ ≠ 0 := by
      rw [prob_compl_eq_one_sub hs]
      exact (tsub_pos_of_lt (lt_of_le_of_ne prob_le_one hne.2)).ne'
    have := congrArg (· s) (cond_eq_of_isPure μ h hs hne.1 h1)
    exact hne.2 (by simpa [cond_apply_self, hne.1] using this.symm)

/-! ## B. The pure normal states are the configurations -/

variable [MeasurableSpace.CountablySeparated X]

/-- When countably many events tell the configurations apart every pure normal state is a Dirac
state. -/
lemma exists_eq_dirac_of_isPure {ω : State (measurable X)} (hn : ω.IsNormal) (hp : ω.IsPure) :
    ∃ x, ω = dirac _ x := by
  have := isZeroOneMeasure_of_isPure _ (by rw [ofDistribution_distribution ω hn]; exact hp)
  obtain ⟨x, hx⟩ := IsZeroOneMeasure.exists_eq_dirac_of_countablySeparated (μ := distribution ω hn)
  use x
  apply ext_of_isNormal hn (isNormal_dirac x)
  intro s
  rw [← measureReal_distribution ω hn s, hx, ← ofDistribution_indicator, ofDistribution_dirac]

/-- When countably many events tell the configurations apart the configurations of a classical
system are its pure normal states, as measurable spaces. -/
noncomputable def configurationEquiv :
    X ≃ᵐ {ω : State (measurable X) // ω.IsNormal ∧ ω.IsPure} where
  toFun x := ⟨dirac _ x, isNormal_dirac x, isPure_dirac x⟩
  invFun ω := (exists_eq_dirac_of_isPure ω.2.1 ω.2.2).choose
  left_inv x := by
    have := MeasurableSpace.measurableSingletonClass_of_countablySeparated (α := X)
    exact (dirac_injective
      (exists_eq_dirac_of_isPure (isNormal_dirac x) (isPure_dirac x)).choose_spec).symm
  right_inv ω := Subtype.ext (exists_eq_dirac_of_isPure ω.2.1 ω.2.2).choose_spec.symm
  measurable_toFun := (measurable_state_iff.mpr measurable_coe).subtype_mk
  measurable_invFun := by
    intro s hs
    convert (measurable_state_iff.mp measurable_id _).comp
      measurable_subtype_coe (measurableSet_singleton 1) using 1
    ext ω
    change (exists_eq_dirac_of_isPure ω.2.1 ω.2.2).choose ∈ s ↔
      ω.1 (indicator ⟨s, hs⟩) ∈ ({1} : Set ℝ)
    rw [DFunLike.congr_fun (exists_eq_dirac_of_isPure ω.2.1 ω.2.2).choose_spec, dirac_apply,
      coe_indicator, Set.mem_singleton_iff, Set.indicator_eq_one_iff_mem]

/-- In the configuration of a pure normal state every observable takes its expectation value. -/
@[simp]
lemma apply_configurationEquiv_symm (ω : {ω : State (measurable X) // ω.IsNormal ∧ ω.IsPure})
    (f : Observables (measurable X)) :
    f (configurationEquiv.symm ω) = ω.1 f :=
  (DFunLike.congr_fun (exists_eq_dirac_of_isPure ω.2.1 ω.2.2).choose_spec f).symm

/-! ## C. Every normal state is the mixture of exactly one distribution of pure states -/

/-- Every normal state decomposes uniquely into pure normal states. It is the mixture of exactly
one probability distribution on the pure normal states. -/
noncomputable def mixtureEquiv :
    ProbabilityMeasure {ω : State (measurable X) // ω.IsNormal ∧ ω.IsPure} ≃
      {ω : State (measurable X) // ω.IsNormal} where
  toFun ν := distributionEquiv.symm (ν.map configurationEquiv.symm)
  invFun ω := (distributionEquiv ω).map configurationEquiv
  left_inv ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp
  right_inv ω := by
    rw [distributionEquiv.symm_apply_eq]
    apply ProbabilityMeasure.toMeasure_injective
    simp

/-- The mixture of `ν` assigns each observable the average of its expectation values in the pure
normal states. -/
lemma mixtureEquiv_apply
    (ν : ProbabilityMeasure {ω : State (measurable X) // ω.IsNormal ∧ ω.IsPure})
    (f : Observables (measurable X)) :
    (mixtureEquiv ν).1 f = ∫ ω : {ω : State (measurable X) // ω.IsNormal ∧ ω.IsPure}, ω.1 f ∂ν := by
  change ∫ x, f x ∂(ν : Measure _).map configurationEquiv.symm = _
  simp [integral_map_equiv]

end ProbabilisticTheory.Classical
