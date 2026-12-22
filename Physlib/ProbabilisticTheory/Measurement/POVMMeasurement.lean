/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Measurement.Distribution
public import Physlib.ProbabilisticTheory.Measurement.POVMChannel

/-!
# The measurement of a POVM

Every POVM is the POVM of exactly one measurement.

## i. Overview

The channel of a POVM `E` is normal, so it is a measurement. Its POVM is `E`. Measurements are
therefore the same as POVMs and projective measurements are the same as PVMs.

## ii. Key results

- `ProbabilisticTheory.POVM.isNormal_toChannel` : the channel of a POVM is normal.
- `ProbabilisticTheory.POVM.toMeasurement` : the measurement of a POVM.
- `ProbabilisticTheory.Measurement.povmEquiv` : measurements are the same as POVMs.
- `ProbabilisticTheory.Measurement.pvmEquiv` : projective measurements are the same as PVMs.

## iii. Table of contents

- A. The channel of a POVM is normal
- B. The measurement of a POVM
- C. Measurements are the same as POVMs

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory ProbabilisticTheory.Classical

namespace ProbabilisticTheory

variable {P : ProbabilisticTheory} {X : Type*} [MeasurableSpace X] [CompleteSpace P.Observables]

namespace POVM

variable (E : P.POVM X)

/-! ## A. The channel of a POVM is normal -/

/-- The channel of a POVM is normal. -/
lemma isNormal_toChannel : E.toChannel.IsNormal := by
  intro f g hf hg
  refine ⟨Set.forall_mem_range.mpr fun n ↦ OrderHomClass.mono _ (hg.1 ⟨n, rfl⟩), ?_⟩
  intro b hb
  refine sub_nonpos.mp (le_zero_of_forall_pos_smul_one_le _ ?_)
  intro ε hε
  have hK : 0 < ‖g - f 0‖ + 1 := by positivity
  refine sub_nonpos.mp ((smul_le_smul_iff_of_pos_left (inv_pos.mpr hK)).mp ?_)
  refine ((E.isGLB_complement_effect (monotone_eventSubLe hf) (iUnion_eventSubLe hg hε)).2
    ?_).trans_eq (smul_zero _).symm
  rintro _ ⟨n, rfl⟩
  have h := OrderHomClass.mono E.toChannel (sub_le_add_smul_one_sub_indicator (g := g)
    (hf (Nat.zero_le n)) hε.le (le_add_of_nonneg_right zero_le_one))
  simp only [map_sub, map_add, map_smul, map_one, toChannel_indicator] at h
  exact (inv_smul_le_iff_of_pos hK).mpr (sub_le_iff_le_add'.mpr
    ((sub_le_sub_left (hb ⟨n, rfl⟩) _).trans h))

/-! ## B. The measurement of a POVM -/

/-- The measurement whose effects are the effects of the POVM. -/
noncomputable def toMeasurement : P.Measurement X where
  toChannel := E.toChannel
  isNormal := E.isNormal_toChannel

@[simp]
lemma effect_toMeasurement (s : Event X) : E.toMeasurement.effect s = E.effect s :=
  Subtype.ext (E.toChannel_indicator s)

@[simp]
lemma povm_toMeasurement : E.toMeasurement.povm = E := POVM.ext (funext E.effect_toMeasurement)

end POVM

/-- The measurement of a PVM is projective. -/
lemma PVM.isProjective_toMeasurement (E : P.PVM X) : E.toMeasurement.IsProjective := by
  intro s
  rw [POVM.effect_toMeasurement]
  exact E.isSharp s

/-! ## C. Measurements are the same as POVMs -/

/-- Measurements with outcomes in `X` are the same as POVMs on `X`. -/
noncomputable def Measurement.povmEquiv : P.Measurement X ≃ P.POVM X where
  toFun := povm
  invFun E := E.toMeasurement
  left_inv M := povm_injective M.povm.povm_toMeasurement
  right_inv E := E.povm_toMeasurement

/-- Projective measurements with outcomes in `X` are the same as PVMs on `X`. -/
noncomputable def Measurement.pvmEquiv : {M : P.Measurement X // M.IsProjective} ≃ P.PVM X where
  toFun M := M.1.pvm M.2
  invFun E := ⟨E.toMeasurement, E.isProjective_toMeasurement⟩
  left_inv M := Subtype.ext (povm_injective M.1.povm.povm_toMeasurement)
  right_inv E := PVM.ext (funext E.effect_toMeasurement)

end ProbabilisticTheory
