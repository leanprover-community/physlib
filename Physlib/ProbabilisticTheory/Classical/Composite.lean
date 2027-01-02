/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.Koopman
public import Physlib.ProbabilisticTheory.Composite.Basic
public import Physlib.ProbabilisticTheory.State.Extension
public import Physlib.ProbabilisticTheory.State.Metric

/-!
# Composite classical systems

Two classical systems compose by the cartesian product of their configuration spaces.

## i. Overview

The configuration space of two classical systems together is the cartesian product `X × Y` of
their configuration spaces. The product of the observables `f` and `g` is the function
`(x, y) ↦ f x * g y`.

Any two states `α` and `β` of the two systems have a product state. Its expectation values are
obtained by averaging over `y` in the state `β` and then over `x` in the state `α`.

## ii. Key results

- `ProbabilisticTheory.Classical.composite` : the composite of two classical systems.

## iii. Table of contents

- A. The average over the second system
- B. The cartesian product of configuration spaces

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## A. The average over the second system -/

/-- The average of an observable `h` of two systems over the second system in the state `β`. Its
value at `x` is the expectation value of `y ↦ h (x, y)` in the state `β`. -/
noncomputable def averageRight (β : State (measurable Y)) :
    Channel (measurable (X × Y)) (@measurable X ⊤) :=
  .ofLinearMap
    { toFun h := @ofFun X ⊤ (fun x ↦ β.comap (koopman (Prod.mk x) measurable_prodMk_left) h)
        measurable_from_top ⟨orderUnitNorm h, fun _ ↦ State.abs_apply_le_orderUnitNorm _ h⟩
      map_add' _ _ := DFunLike.ext _ _ (by simp)
      map_smul' _ _ := DFunLike.ext _ _ (by simp) }
    (fun _ hh ↦ le_def.mpr fun _ ↦ map_nonneg β (map_nonneg (koopman _ _) hh))
    (DFunLike.ext _ _ (by simp))

/-- The average of `f x * g y` over the second system is `f x * β g`. -/
lemma averageRight_mul (β : State (measurable Y))
    (f : Observables (measurable X)) (g : Observables (measurable Y)) :
    averageRight β (koopman Prod.fst measurable_fst f * koopman Prod.snd measurable_snd g) =
      β g • @koopman X X _ ⊤ id measurable_from_top f := by
  apply DFunLike.ext
  intro x
  have hx : koopman (Prod.mk x) measurable_prodMk_left
      (koopman Prod.fst measurable_fst f * koopman Prod.snd measurable_snd g) = f x • g :=
    DFunLike.ext _ _ (by simp)
  exact (congrArg β hx).trans (by simp [mul_comm])

/-! ## B. The cartesian product of configuration spaces -/

variable (X Y) in
/-- The composite of two classical systems is the classical system on the cartesian product of
their configuration spaces. The product of `f` and `g` has the value `f x * g y` at `(x, y)`. -/
noncomputable def composite : Composite (measurable X) (measurable Y) (measurable (X × Y)) where
  prod := (LinearMap.mul ℝ (Observables (measurable (X × Y)))).compl₁₂
    (koopman Prod.fst measurable_fst).toLinearMap (koopman Prod.snd measurable_snd).toLinearMap
  prod_nonneg hf hg := mul_nonneg (map_nonneg (koopman _ _) hf) (map_nonneg (koopman _ _) hg)
  prod_one_one := by simp
  exists_state α β := by
    obtain ⟨α, rfl⟩ := State.exists_comap_eq (Φ := @koopman X X _ ⊤ id measurable_from_top)
      (fun h ↦ le_def.mpr fun x ↦ le_def.mp h x) α
    exact ⟨α.comap (averageRight β), fun f g ↦ by simp [averageRight_mul, mul_comm (β g)]⟩

end ProbabilisticTheory.Classical
