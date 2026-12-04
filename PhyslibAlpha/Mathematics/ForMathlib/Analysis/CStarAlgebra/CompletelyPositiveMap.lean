/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Algebra.MulExponential
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Algebra.LieProductFormula

/-!

# Completely positive bounded maps between C⋆-algebras

Bounded linear maps between C⋆-algebras that are completely positive, and the operations
that preserve complete positivity.

## i. Overview

A bounded linear map `f : A →L[ℂ] B` is completely positive when it maps positive `k × k`
matrices over `A` to positive matrices over `B`, entry by entry. Completely positive maps form a
closed convex cone. On `A →L[ℂ] A` the cone is closed under composition, so it also contains the
exponential of each of its members. The congruence `a ↦ V⋆ a V` is completely positive.

## ii. Key results

- `ContinuousLinearMap.IsCompletelyPositive` : complete positivity of `f : A →L[ℂ] B`.
- `ContinuousLinearMap.isClosed_setOf_isCompletelyPositive` : the completely positive maps form a
  closed set.
- `ContinuousLinearMap.IsCompletelyPositive.exp` : the exponential of a completely positive map is
  completely positive.
- `ContinuousLinearMap.isCompletelyPositive_mulLeftRight_star` : `a ↦ V⋆ a V` is completely
  positive.
- `ContinuousLinearMap.isCompletelyPositive_exp_mul_star_add_flip` : the exponential of
  `a ↦ K⋆ a + a K` is completely positive.
- `ContinuousLinearMap.isCompletelyPositive_exp_add` : if `exp (r X)` and `exp (r Y)` are
  completely positive for all `r ≥ 0`, so is `exp (X + Y)`.

## iii. Table of contents

- A. Complete positivity
- B. Algebraic operations
- C. Closedness and the exponential
- D. Congruences
- E. Exponentials of `a ↦ K⋆ a + a K`
- F. The Lie product formula

## iv. References

* None.

-/

@[expose] public section

open scoped ComplexOrder

namespace ContinuousLinearMap

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Needed for `NormedSpace.exp_add_of_commute` on `A →L[ℂ] A`. -/
noncomputable local instance : NormedAlgebra ℚ (A →L[ℂ] A) :=
  .restrictScalars ℚ ℂ (A →L[ℂ] A)

/-! ## A. Complete positivity -/

/-- A bounded linear map `f : A →L[ℂ] B` is completely positive when applying it to every entry
of a positive `k × k` matrix over `A` gives a positive matrix over `B`. -/
def IsCompletelyPositive (f : A →L[ℂ] B) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map f

/-- A completely positive bounded map as a Mathlib completely positive map. -/
noncomputable def IsCompletelyPositive.toCompletelyPositiveMap {f : A →L[ℂ] B}
    (hf : f.IsCompletelyPositive) : CompletelyPositiveMap A B where
  toLinearMap := f.toLinearMap
  map_cstarMatrix_nonneg' := hf

/-- The bundled map acts as the original map. -/
@[simp]
lemma IsCompletelyPositive.toCompletelyPositiveMap_apply {f : A →L[ℂ] B}
    (hf : f.IsCompletelyPositive) (a : A) : hf.toCompletelyPositiveMap a = f a :=
  rfl

/-! ## B. Algebraic operations -/

/-- The zero map is completely positive. -/
lemma isCompletelyPositive_zero : (0 : A →L[ℂ] B).IsCompletelyPositive := fun _ M _ => by
  rw [show M.map (0 : A →L[ℂ] B) = 0 from CStarMatrix.ext fun _ _ => rfl]

/-- The sum of two completely positive maps is completely positive. -/
lemma IsCompletelyPositive.add {f g : A →L[ℂ] B} (hf : f.IsCompletelyPositive)
    (hg : g.IsCompletelyPositive) : (f + g).IsCompletelyPositive := fun k M hM => by
  have h : M.map (f + g) = M.map f + M.map g := CStarMatrix.ext fun i j => by
    simp [CStarMatrix.map_apply]
  rw [h]
  exact add_nonneg (hf k M hM) (hg k M hM)

/-- A nonnegative multiple of a completely positive map is completely positive. -/
lemma IsCompletelyPositive.smul {f : A →L[ℂ] B} (hf : f.IsCompletelyPositive) {c : ℂ}
    (hc : 0 ≤ c) : (c • f).IsCompletelyPositive := fun k M hM => by
  have h : M.map (c • f) = c • M.map f := CStarMatrix.ext fun i j => by
    simp [CStarMatrix.map_apply]
  rw [h]
  exact smul_nonneg hc (hf k M hM)

/-- A finite sum of completely positive maps is completely positive. -/
lemma IsCompletelyPositive.sum {ι : Type*} {s : Finset ι} {f : ι → A →L[ℂ] B}
    (hf : ∀ i ∈ s, (f i).IsCompletelyPositive) : (∑ i ∈ s, f i).IsCompletelyPositive :=
  Finset.sum_induction _ IsCompletelyPositive (fun _ _ => IsCompletelyPositive.add)
    isCompletelyPositive_zero hf

/-- The identity is completely positive. -/
lemma isCompletelyPositive_one : (1 : A →L[ℂ] A).IsCompletelyPositive := fun _ M hM => by
  rwa [show M.map (1 : A →L[ℂ] A) = M from CStarMatrix.ext fun _ _ => rfl]

/-- The composition of completely positive maps is completely positive. -/
lemma IsCompletelyPositive.mul {S T : A →L[ℂ] A} (hS : S.IsCompletelyPositive)
    (hT : T.IsCompletelyPositive) : (S * T).IsCompletelyPositive := fun k M hM =>
  hS k (M.map T) (hT k M hM)

/-- A power of a completely positive map is completely positive. -/
lemma IsCompletelyPositive.pow {T : A →L[ℂ] A} (hT : T.IsCompletelyPositive) (n : ℕ) :
    (T ^ n).IsCompletelyPositive := by
  induction n with
  | zero => simpa using isCompletelyPositive_one
  | succ n ih => simpa [pow_succ] using ih.mul hT

/-! ## C. Closedness and the exponential -/

/-- The completely positive maps form a closed set. -/
lemma isClosed_setOf_isCompletelyPositive :
    IsClosed {f : A →L[ℂ] B | f.IsCompletelyPositive} := by
  simp only [IsCompletelyPositive, Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun M => isClosed_iInter fun _ => ?_
  exact (CStarAlgebra.isClosed_nonneg (A := CStarMatrix (Fin k) (Fin k) B)).preimage
    (f := fun f : A →L[ℂ] B => M.map f)
    (continuous_pi fun i => continuous_pi fun j => (apply ℂ B (M i j)).continuous)

/-- The exponential of a completely positive map is completely positive. -/
lemma IsCompletelyPositive.exp {T : A →L[ℂ] A} (hT : T.IsCompletelyPositive) :
    (NormedSpace.exp T).IsCompletelyPositive := by
  refine isClosed_setOf_isCompletelyPositive.mem_of_tendsto
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).tendsto_sum_nat
    (Filter.Eventually.of_forall fun n => IsCompletelyPositive.sum fun m _ => (hT.pow m).smul ?_)
  rw [show ((m.factorial : ℂ))⁻¹ = (((m.factorial : ℝ))⁻¹ : ℝ) by push_cast; rfl]
  exact Complex.zero_le_real.2 (by positivity)

/-! ## D. Congruences -/

/-- The congruence `a ↦ V⋆ a V` is completely positive. -/
lemma isCompletelyPositive_mulLeftRight_star (V : A) :
    (mulLeftRight ℂ A (star V) V).IsCompletelyPositive := fun k M hM => by
  let D : CStarMatrix (Fin k) (Fin k) A := CStarMatrix.ofMatrix (Matrix.diagonal fun _ => V)
  convert star_left_conjugate_nonneg hM D using 1
  refine CStarMatrix.ext fun i j => ?_
  simp [D, CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    mulLeftRight_apply, Matrix.diagonal_apply, apply_ite star, ite_mul, mul_ite]

/-! ## E. Exponentials of `a ↦ K⋆ a + a K` -/

/-- The exponential of `a ↦ K⋆ a + a K` is the congruence by `exp K`, so it is completely
positive. -/
lemma isCompletelyPositive_exp_mul_star_add_flip (K : A) :
    (NormedSpace.exp (mul ℂ A (star K) + (mul ℂ A).flip K)).IsCompletelyPositive := by
  have hc : Commute (mul ℂ A (star K)) ((mul ℂ A).flip K) := by
    ext a
    simp [mul_assoc]
  rw [NormedSpace.exp_add_of_commute hc, exp_mul_left, exp_mul_right, ← NormedSpace.star_exp]
  convert isCompletelyPositive_mulLeftRight_star (NormedSpace.exp K) using 1
  ext a
  simp [mulLeftRight_apply, mul_assoc]

/-! ## F. The Lie product formula -/

/-- If `exp (r X)` and `exp (r Y)` are completely positive for every `r ≥ 0`, so is
`exp (X + Y)`. -/
lemma isCompletelyPositive_exp_add {X Y : A →L[ℂ] A}
    (hX : ∀ r : ℝ, 0 ≤ r → (NormedSpace.exp ((r : ℂ) • X)).IsCompletelyPositive)
    (hY : ∀ r : ℝ, 0 ≤ r → (NormedSpace.exp ((r : ℂ) • Y)).IsCompletelyPositive) :
    (NormedSpace.exp (X + Y)).IsCompletelyPositive := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro k M hM
    rwa [show M.map _ = M from CStarMatrix.ext fun _ _ => Subsingleton.elim _ _]
  refine isClosed_setOf_isCompletelyPositive.mem_of_tendsto
    (NormedSpace.tendsto_exp_mul_exp_pow X Y) (Filter.Eventually.of_forall fun n => ?_)
  have hr (Z : A →L[ℂ] A) : NormedSpace.exp ((n : ℝ)⁻¹ • Z) =
      NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • Z) := by
    refine congrArg NormedSpace.exp ?_
    ext a
    simp only [smul_apply]
    exact (Complex.coe_smul _ _).symm
  simp only [Set.mem_ofPred_eq, hr]
  exact ((hX _ (by positivity)).mul (hY _ (by positivity))).pow n

end ContinuousLinearMap
