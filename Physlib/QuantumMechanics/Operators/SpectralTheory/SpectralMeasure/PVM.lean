/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Measurement.POVM
public import Physlib.QuantumMechanics.HilbertSpaces.Effect.Limit
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SpectralMeasure.Basic

/-!
# Projection-valued measures of quantum systems

The projective measurements of a quantum system are its spectral measures.

## i. Overview

A projective measurement assigns a sharp effect to every event. The sharp effects of a quantum
system are the projections on its Hilbert space. So a projective measurement is a spectral measure
`μS`. The probability of the event `A` is the expectation value of the projection `μS A`.

## ii. Key results

- `SpectralMeasure.toPVM` : the projection-valued measure of a spectral measure.
- `SpectralMeasure.ofPVM` : the spectral measure of a projection-valued measure.
- `SpectralMeasure.equivPVM` : the spectral measures are the projection-valued measures.

## iii. Table of contents

- A. The projection-valued measure of a spectral measure
- B. The spectral measure of a projection-valued measure

## iv. References

* None.

-/

@[expose] public section

open ContinuousLinearMap Function MeasureTheory ProbabilisticTheory QuantumMechanics
open ProbabilisticTheory.Classical (Event)

variable? {X H : Type*} [MeasurableSpace X] [QuantumHilbertSpace H] =>
  {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace SpectralMeasure

/-! ## A. The projection-valued measure of a spectral measure -/

/-- The projection-valued measure of a spectral measure `μS`. The effect of an event `A` is the
projection `μS A`. -/
noncomputable def toPVM (μS : SpectralMeasure X H) : (quantum H).PVM X where
  effect A := Effect.ofProjection (μS.isStarProjection A)
  effect_top := Subtype.ext (Subtype.ext μS.univ)
  effect_union {A B} h := Subtype.ext (μS.of_union h A.2 B.2)
  isLUB_sum_effect hA := Effect.isLUB_sum_iff_hasSum_apply.mpr
    (μS.hasSum_apply (fun _ ↦ Subtype.property _) hA)
  isSharp A := Effect.isSharp_ofProjection (μS.isStarProjection A)

/-! ## B. The spectral measure of a projection-valued measure -/

open scoped Classical in
/-- The spectral measure of a projection-valued measure. The projection of a measurable set is the
effect of the event. -/
noncomputable def ofPVM (E : (quantum H).PVM X) : SpectralMeasure X H where
  measureOf' A := if hA : MeasurableSet A then
    toUniformConvergenceCLM _ _ _ (E.effect ⟨A, hA⟩ : 𝓑(H)) else 0
  empty' := (dite_eq_left .empty).trans
    (congrArg (toUniformConvergenceCLM _ _ _) (congrArg Subtype.val E.effect_bot))
  not_measurable' _ hA := dite_eq_right hA
  m_iUnion' A hA h := by
    simp only [hA, MeasurableSet.iUnion hA, dite_true]
    refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun x ↦ ?_
    simpa [HasSum, Event.iUnion] using
      Effect.isLUB_sum_iff_hasSum_apply.mp (E.isLUB_sum_effect (s := fun n ↦ ⟨A n, hA n⟩) h) x
  isStarProjection' A := by
    split_ifs with hA
    · exact (Effect.isSharp_iff_isStarProjection _).mp (E.isSharp ⟨A, hA⟩)
    · simp
  univ' := (congrArg (toUniformConvergenceCLM _ _ _).symm (dite_eq_left .univ)).trans
    (congrArg (fun e : (quantum H).Effect ↦ (e : 𝓑(H))) E.effect_top)

@[simp]
lemma ofPVM_apply (E : (quantum H).PVM X) (A : Event X) : ofPVM E A = E.effect A :=
  congrArg (toUniformConvergenceCLM _ _ _).symm (dite_eq_left A.2)

/-- The spectral measures on a Hilbert space are the projection-valued measures of its quantum
system. -/
noncomputable def equivPVM : SpectralMeasure X H ≃ (quantum H).PVM X where
  toFun := toPVM
  invFun := ofPVM
  left_inv μS := SpectralMeasure.ext fun A hA ↦ ofPVM_apply μS.toPVM ⟨A, hA⟩
  right_inv E := PVM.ext (funext fun A ↦ Subtype.ext (Subtype.ext (ofPVM_apply E A)))

end SpectralMeasure
