/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.NormalState

/-!
# Classical states decompose uniquely into pure states

Every normal classical state is a mixture of pure states in exactly one way.

## i. Overview

On a finite configuration space the normal states form a simplex. Each is the convex sum
`∑ₓ tₓ δₓ` of Dirac states for exactly one probability vector `t`. On a standard Borel
configuration space a probability distribution `ν` on the pure normal states takes the place of
the probability vector. Each normal state is the mixture `f ↦ ∫ ω(f) dν(ω)` for exactly one `ν`.
The pure normal states are the Dirac states because conditioning cannot split a pure state.

## ii. Key results

- `ProbabilisticTheory.Classical.mixtureEquiv` : every normal state is the mixture of exactly one
  probability distribution on the pure normal states.
- `ProbabilisticTheory.Classical.mixtureEquiv_apply` : the mixture of `ν` assigns each observable
  the average `∫ ω(f) dν(ω)` of its expectation values.
- `ProbabilisticTheory.Classical.configurationEquiv` : on a standard Borel space the pure normal
  states are the configurations, as measurable spaces.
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

variable (X) in
/-- The pure normal states of the classical system with configuration space `X`. -/
abbrev PureNormalState : Type _ := {ω : State (measurable X) // ω.IsNormal ∧ ω.IsPure}

variable [StandardBorelSpace X]

/-- On a standard Borel space every pure normal state is a Dirac state. -/
lemma PureNormalState.exists_dirac_eq (ω : PureNormalState X) :
    ∃ x, dirac _ x = (ω : State (measurable X)) := by
  have := isZeroOneMeasure_of_isPure _ (by rw [ofDistribution_distribution ω.1 ω.2.1]; exact ω.2.2)
  obtain ⟨x, hx⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := distribution ω.1 ω.2.1)
  use x
  apply ext_of_isNormal (isNormal_dirac x) ω.2.1
  intro s
  rw [← measureReal_distribution ω.1 ω.2.1 s, hx, ← ofDistribution_indicator,
    ofDistribution_dirac]

/-- The configuration in which a pure normal state is concentrated. -/
noncomputable def PureNormalState.configuration (ω : PureNormalState X) : X :=
  ω.exists_dirac_eq.choose

/-- A pure normal state is the Dirac state of its configuration. -/
lemma PureNormalState.dirac_configuration (ω : PureNormalState X) :
    dirac _ ω.configuration = (ω : State (measurable X)) :=
  ω.exists_dirac_eq.choose_spec

/-- On a standard Borel configuration space the configurations of a classical system are its
pure normal states, as measurable spaces. -/
noncomputable def configurationEquiv : X ≃ᵐ PureNormalState X where
  toFun x := ⟨dirac _ x, isNormal_dirac x, isPure_dirac x⟩
  invFun := PureNormalState.configuration
  left_inv x :=
    dirac_injective (PureNormalState.dirac_configuration ⟨_, isNormal_dirac x, isPure_dirac x⟩)
  right_inv ω := Subtype.ext ω.dirac_configuration
  measurable_toFun := (measurable_state_iff.mpr measurable_coe).subtype_mk
  measurable_invFun := by
    intro s hs
    convert (measurable_state_iff.mp measurable_id _).comp
      measurable_subtype_coe (measurableSet_singleton 1) using 1
    ext ω
    change ω.configuration ∈ s ↔ (ω : State (measurable X)) (indicator ⟨s, hs⟩) ∈ ({1} : Set ℝ)
    rw [← DFunLike.congr_fun ω.dirac_configuration, dirac_apply, coe_indicator,
      Set.mem_singleton_iff, Set.indicator_eq_one_iff_mem]

/-- In the configuration of a pure normal state every observable takes its expectation value. -/
@[simp]
lemma apply_configurationEquiv_symm (ω : PureNormalState X) (f : Observables (measurable X)) :
    f (configurationEquiv.symm ω) = (ω : State (measurable X)) f :=
  DFunLike.congr_fun ω.dirac_configuration f

/-! ## C. Every normal state is the mixture of exactly one distribution of pure states -/

/-- Every normal state decomposes uniquely into pure normal states. It is the mixture of exactly
one probability distribution on the pure normal states. -/
noncomputable def mixtureEquiv :
    ProbabilityMeasure (PureNormalState X) ≃ {ω : State (measurable X) // ω.IsNormal} where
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
lemma mixtureEquiv_apply (ν : ProbabilityMeasure (PureNormalState X))
    (f : Observables (measurable X)) :
    (mixtureEquiv ν : State (measurable X)) f =
      ∫ ω : PureNormalState X, (ω : State (measurable X)) f ∂ν := by
  change ∫ x, f x ∂(ν : Measure _).map configurationEquiv.symm = _
  simp [integral_map_equiv]

end ProbabilisticTheory.Classical
