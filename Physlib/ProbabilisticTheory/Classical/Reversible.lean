/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.Koopman
public import Physlib.ProbabilisticTheory.Classical.PureState
public import Physlib.ProbabilisticTheory.State.Symmetry

/-!
# Reversible classical dynamics

The reversible transformations of a classical system are the measurable bijections of its
configuration space.

## i. Overview

A measurable bijection `φ` gives the reversible transformation `f ↦ f ∘ φ`. Conversely every
reversible transformation `T` arises this way. `T` pulls pure normal states back to pure normal
states. On a standard Borel space these are the Dirac states, so `T` moves configurations by a
measurable bijection.

## ii. Key results

- `ProbabilisticTheory.Classical.ofMeasurableEquiv` : the reversible transformation of a
  measurable bijection.
- `ProbabilisticTheory.Classical.toMeasurableEquiv` : the measurable bijection of a reversible
  transformation.
- `ProbabilisticTheory.Classical.reversibleEquiv` : reversible transformations are measurable
  bijections.

## iii. Table of contents

- A. From measurable bijections to reversible transformations
- B. From reversible transformations to measurable bijections
- C. Reversible transformations are measurable bijections

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open MeasureTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-! ## A. From measurable bijections to reversible transformations -/

/-- The reversible transformation of a measurable bijection `φ` turns `f` into `f ∘ φ`. -/
noncomputable def ofMeasurableEquiv (φ : Y ≃ᵐ X) : Reversible (measurable X) (measurable Y) :=
  .ofChannels (koopman φ φ.measurable) (koopman φ.symm φ.symm.measurable)
    (by
      intro f
      apply DFunLike.coe_injective
      simp [Function.comp_assoc])
    (by
      intro f
      apply DFunLike.coe_injective
      simp [Function.comp_assoc])

@[simp]
lemma coe_ofMeasurableEquiv (φ : Y ≃ᵐ X) (f : Observables (measurable X)) :
    ⇑(ofMeasurableEquiv φ f) = f ∘ φ := rfl

/-- Moving configurations along `φ` and then `ψ` acts on observables by `ψ` and then `φ`. -/
lemma ofMeasurableEquiv_trans (φ : Z ≃ᵐ Y) (ψ : Y ≃ᵐ X) :
    ofMeasurableEquiv (φ.trans ψ) = (ofMeasurableEquiv ψ).trans (ofMeasurableEquiv φ) := by
  ext f
  exact DFunLike.coe_injective rfl

/-! ## B. From reversible transformations to measurable bijections -/

variable [StandardBorelSpace X] [StandardBorelSpace Y]
  (T : Reversible (measurable X) (measurable Y))

/-- `T` pulls the pure normal states of `Y` back to the pure normal states of `X`. -/
noncomputable def pureNormalEquiv : {ω : State (measurable Y) // ω.IsNormal ∧ ω.IsPure} ≃
    {ω : State (measurable X) // ω.IsNormal ∧ ω.IsPure} where
  toFun ω := ⟨ω.1.comap T.toChannel, T.isNormal_toChannel.comp ω.2.1, ω.2.2.comap T⟩
  invFun ω := ⟨ω.1.comap T.symm.toChannel, T.symm.isNormal_toChannel.comp ω.2.1,
    ω.2.2.comap T.symm⟩
  left_inv ω := by
    ext f
    simp
  right_inv ω := by
    ext f
    simp

/-- The bijection of configurations of `T`: it moves the Dirac state at `y` to the Dirac state at
`toEquiv T y`. -/
noncomputable def toEquiv : Y ≃ X :=
  configurationEquiv.toEquiv.trans ((pureNormalEquiv T).trans configurationEquiv.symm.toEquiv)

/-- `T` composes each observable with its bijection of configurations. -/
lemma apply_eq_comp (f : Observables (measurable X)) : ⇑(T f) = f ∘ toEquiv T := by
  ext y
  have h : dirac _ (toEquiv T y) = (dirac _ y).comap T.toChannel :=
    congrArg Subtype.val (configurationEquiv.apply_symm_apply _)
  exact (DFunLike.congr_fun h f).symm

lemma measurable_toEquiv : Measurable (toEquiv T) := by
  intro s hs
  rw [← measurable_indicator_const_iff (1 : ℝ)]
  convert measurable_coe (T (indicator ⟨s, hs⟩))
  ext y
  simp only [apply_eq_comp, coe_indicator, Function.comp_apply]
  exact Set.indicator_comp_right (g := (1 : X → ℝ)) _

/-- The measurable bijection of configurations of a reversible transformation. Its inverse is the
bijection of the inverse transformation. -/
noncomputable def toMeasurableEquiv : Y ≃ᵐ X where
  toEquiv := toEquiv T
  measurable_toFun := measurable_toEquiv T
  measurable_invFun := measurable_toEquiv T.symm

/-! ## C. Reversible transformations are measurable bijections -/

/-- On standard Borel spaces the reversible transformations are the measurable bijections. -/
noncomputable def reversibleEquiv : Reversible (measurable X) (measurable Y) ≃ (Y ≃ᵐ X) where
  toFun T := toMeasurableEquiv T
  invFun φ := ofMeasurableEquiv φ
  left_inv T := by
    ext f
    exact DFunLike.coe_injective (apply_eq_comp T f).symm
  right_inv φ := by
    ext y
    apply dirac_injective
    ext f
    exact (congrFun (apply_eq_comp _ f) y).symm

end ProbabilisticTheory.Classical
