/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.LpStarOrder
public import Physlib.ProbabilisticTheory.CStarAlgebra.Basic
public import Physlib.ProbabilisticTheory.Effect.Basic

/-!
# Classical probabilistic theories

In a classical system every observable has a definite value in each configuration.

## i. Overview

An observable of a classical system with configurations `X` is a bounded real function on `X`.
A closed algebra `S` of bounded functions fixes which functions count as observables. On a
measurable space these are the bounded measurable functions.

The observables in `S` form the probabilistic theory `classical S`. Observables add, multiply and
compare value by value. Their algebra is commutative, which is characteristic of classical
systems.

## ii. Key results

- `ProbabilisticTheory.classical` : the classical theory of a closed algebra of bounded functions.
- `ProbabilisticTheory.Classical.instFunLike` : the value of an observable in a configuration.
- `ProbabilisticTheory.Classical.le_def` : observables are ordered by their values.
- `ProbabilisticTheory.Classical.mem_effect_iff` : effects are observables with values between `0`
  and `1`.
- `ProbabilisticTheory.Classical.isLUB_range_of_apply` : the pointwise supremum of a family of
  observables is their least upper bound.
- `ProbabilisticTheory.Classical.norm_le_iff` : the norm of an observable is its largest absolute
  value.

## iii. Table of contents

- A. The classical theory
- B. Values of observables
- C. The norm of an observable

## iv. References

-/

@[expose] public section

open Set
open scoped ENNReal ComplexOrder

namespace ProbabilisticTheory

/-! ## A. The classical theory -/

/-- The classical theory whose observables are the real functions in a closed algebra `S` of
bounded functions. -/
noncomputable def classical {X : Type*} (S : StarSubalgebra ℂ (lp (fun _ : X ↦ ℂ) ∞))
    [IsClosed (S : Set (lp (fun _ : X ↦ ℂ) ∞))] : ProbabilisticTheory :=
  ofCStarAlgebra S

end ProbabilisticTheory

namespace ProbabilisticTheory.Classical

variable {X : Type*} {S : StarSubalgebra ℂ (lp (fun _ : X ↦ ℂ) ∞)}
  [IsClosed (S : Set (lp (fun _ : X ↦ ℂ) ∞))]

/-- The observables of a classical system are complete. -/
instance : CompleteSpace (Observables (classical S)) := instCompleteSpaceObservables (𝒜 := S)

/-! ## B. Values of observables -/

/-- An observable as a real function in `S`. -/
def toSelfAdjoint : Observables (classical S) ≃ selfAdjoint S :=
  Equiv.refl _

/-- Observables multiply value by value. -/
noncomputable instance : CommRing (Observables (classical S)) :=
  let R : CommRing (selfAdjoint S) := inferInstance
  { R with
    toAddCommGroup := (classical S).addCommGroup
    toOne := (classical S).one }

/-- The value of an observable in a configuration. -/
noncomputable instance instFunLike : FunLike (Observables (classical S)) X ℝ where
  coe f x := (((toSelfAdjoint f).1 : lp (fun _ : X ↦ ℂ) ∞) x).re
  coe_injective f g h := toSelfAdjoint.injective <| Subtype.ext <| Subtype.ext <| lp.ext <|
    funext fun x ↦ by
      have re (f : Observables (classical S)) := Complex.conj_eq_iff_re.mp
        (congrFun (congrArg (⇑) (congrArg Subtype.val (toSelfAdjoint f).2)) x)
      rw [← re f, ← re g]; exact congrArg Complex.ofReal (congrFun h x)

/-- Observables with the same value in every configuration are equal. -/
@[ext]
lemma ext {f g : Observables (classical S)} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The function of an observable takes real values. -/
lemma ofReal_apply (f : Observables (classical S)) (x : X) :
    (f x : ℂ) = ((toSelfAdjoint f).1 : lp (fun _ : X ↦ ℂ) ∞) x :=
  Complex.conj_eq_iff_re.mp (congrFun (congrArg (⇑) (congrArg Subtype.val (toSelfAdjoint f).2)) x)

instance : IsZeroApply (Observables (classical S)) where

instance : IsOneApply (Observables (classical S)) where

instance : IsAddApply (Observables (classical S)) where

instance : IsSubApply (Observables (classical S)) where

instance : IsNegApply (Observables (classical S)) where

instance : IsSMulApply ℝ (Observables (classical S)) where
  smul_apply _ _ _ := Complex.re_ofReal_mul _ _

instance : IsMulApply (Observables (classical S)) where
  mul_apply f g x := Complex.ofReal_injective <| by
    rw [Complex.ofReal_mul, ofReal_apply, ofReal_apply, ofReal_apply]; rfl

instance : IsScalarTower ℝ (Observables (classical S)) (Observables (classical S)) where
  smul_assoc c f g := DFunLike.ext _ _ fun x ↦ by simp [mul_assoc]

instance : SMulCommClass ℝ (Observables (classical S)) (Observables (classical S)) where
  smul_comm c f g := DFunLike.ext _ _ fun x ↦ by simp [mul_left_comm]

/-- The observables of a classical system are a real algebra. -/
noncomputable instance : Algebra ℝ (Observables (classical S)) :=
  .ofModule smul_mul_assoc mul_smul_comm

instance : IsPowApply ℕ (Observables (classical S)) where
  pow_apply f n x := by induction n <;> simp [pow_succ, *]

/-- Observables are ordered by their values. -/
lemma le_def {f g : Observables (classical S)} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  forall_congr' fun x ↦ by rw [← Complex.real_le_real, ofReal_apply, ofReal_apply]; rfl

instance : ZeroLEOneClass (Observables (classical S)) where
  zero_le_one := by
    rw [le_def]
    intro x
    simp

/-- The product of positive observables is positive. -/
instance : IsOrderedRing (Observables (classical S)) := by
  apply IsOrderedRing.of_mul_nonneg
  intro f g hf hg
  rw [le_def] at *
  intro x
  simpa using mul_nonneg (hf x) (hg x)

/-- The effects of a classical theory are the observables with values between `0` and `1`. -/
lemma mem_effect_iff {f : Observables (classical S)} :
    f ∈ Effect (classical S) ↔ ∀ x, f x ∈ Icc 0 1 := by
  simp [Effect, le_def, forall_and]

/-- The square of an observable is positive. -/
lemma sq_nonneg' (f : Observables (classical S)) : 0 ≤ f ^ 2 :=
  le_def.mpr fun x ↦ by simpa using sq_nonneg (f x)

/-- The pointwise supremum of a family of observables is their least upper bound. -/
lemma isLUB_range_of_apply {ι : Type*} {f : ι → Observables (classical S)}
    {g : Observables (classical S)}
    (h : ∀ x, IsLUB (range (f · x)) (g x)) : IsLUB (range f) g :=
  ⟨forall_mem_range.mpr fun i ↦ le_def.mpr fun x ↦ (h x).1 ⟨i, rfl⟩,
    fun _ hu ↦ le_def.mpr fun x ↦ (h x).2 (forall_mem_range.mpr fun i ↦ le_def.mp (hu ⟨i, rfl⟩) x)⟩

/-! ## C. The norm of an observable -/

/-- The norm of an observable is its largest absolute value. -/
lemma norm_le_iff {f : Observables (classical S)} {r : ℝ} (hr : 0 ≤ r) :
    ‖f‖ ≤ r ↔ ∀ x, |f x| ≤ r := by
  refine orderUnitNorm_le_iff.trans ?_
  simp [hr, le_def, abs_le, forall_and]

end ProbabilisticTheory.Classical
