/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.NormalChannel

/-!
# Koopman channels

A deterministic change of the configuration acts on observables by composition.

## i. Overview

A measurable map `φ` sends the configuration `y` of one system to the configuration `φ y` of
another. An observable `f` of the second system then reads `f (φ y)`, so `φ` gives the channel
`f ↦ f ∘ φ`. This is the Koopman channel of `φ`. It is the channel of the deterministic Markov
kernel of `φ`.

## ii. Key results

- `ProbabilisticTheory.Classical.koopman` : the channel `f ↦ f ∘ φ` of a measurable map `φ`.
- `ProbabilisticTheory.Classical.ofKernel_deterministic` : it is the channel of the deterministic
  Markov kernel of `φ`.

## iii. Table of contents

- A. Koopman channels

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open MeasureTheory ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## A. Koopman channels -/

/-- The Koopman channel of a measurable map `φ` of configurations turns `f` into `f ∘ φ`. -/
noncomputable def koopman (φ : Y → X) (hφ : Measurable φ) : Channel (measurable X) (measurable Y) :=
  .ofLinearMap
    { toFun f := ofFun (f ∘ φ) ((measurable_coe f).comp hφ)
        (by
          obtain ⟨C, hC⟩ := exists_abs_le f
          use C
          intro x
          exact hC (φ x))
      map_add' _ _ := DFunLike.coe_injective rfl
      map_smul' c f := by
        apply DFunLike.ext
        intro x
        simp only [RingHom.id_apply, coe_ofFun, Function.comp_apply, smul_apply] }
    (by
      intro f hf
      rw [le_def]
      intro x
      exact le_def.mp hf (φ x))
    (DFunLike.coe_injective rfl)

@[simp]
lemma coe_koopman (φ : Y → X) (hφ : Measurable φ) (f : Observables (measurable X)) :
    ⇑(koopman φ hφ f) = f ∘ φ := rfl

/-- The Koopman channel of `φ` is the channel of the deterministic Markov kernel of `φ`. -/
lemma ofKernel_deterministic (φ : Y → X) (hφ : Measurable φ) :
    ofKernel (Kernel.deterministic φ hφ) = koopman φ hφ := by
  ext f
  apply DFunLike.ext
  intro x
  rw [ofKernel_apply, Kernel.deterministic_apply,
    integral_dirac' _ _ (measurable_coe f).stronglyMeasurable, coe_koopman, Function.comp_apply]

end ProbabilisticTheory.Classical
