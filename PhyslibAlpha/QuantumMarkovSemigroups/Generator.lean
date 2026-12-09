/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.CStarAlgebra.CompletelyPositiveMap
public import PhyslibAlpha.QuantumMarkovSemigroups.ExponentialSemigroup

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Generators of completely positive semigroups

The generator of a unital completely positive semigroup is conditionally completely positive.

## i. Overview

Conditional complete positivity is the infinitesimal form of complete positivity
for a semigroup on a unital C⋆-algebra.

Adapted from `archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/Semigroup.lean` and
`archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/ChristensenEvans/P2.lean` at
`6bdd7cb48`.

## ii. Key results

* `existsUnique_generator_of_ucp_semigroup` extracts the bounded generator of a
  norm-continuous unital completely positive semigroup, with its infinitesimal properties.

## iii. Table of contents

- A. Complete positivity and dissipative kernels
- B. Differentiating completely positive semigroups

## iv. References

D. E. Evans, *Conditionally completely positive maps on operator algebras*,
Quart. J. Math. 28 (1977), 271–283.
-/

@[expose] public section

open Filter NormedSpace Set
open scoped CStarAlgebra Topology

namespace ContinuousLinearMap

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-! ## A. Complete positivity and dissipative kernels -/

/-- A bounded map is completely positive when its underlying linear map is completely positive. -/
def IsCompletelyPositive (f : A →L[ℂ] B) : Prop :=
  ∀ (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) A), 0 ≤ M → 0 ≤ M.map f

/-- Bundle a completely positive bounded map as a Mathlib completely positive map. -/
def IsCompletelyPositive.toCompletelyPositiveMap {f : A →L[ℂ] B}
    (hf : f.IsCompletelyPositive) : A →CP B :=
  { f.toLinearMap with map_cstarMatrix_nonneg' := hf }

@[simp]
lemma IsCompletelyPositive.toCompletelyPositiveMap_apply {f : A →L[ℂ] B}
    (hf : f.IsCompletelyPositive) (a : A) : hf.toCompletelyPositiveMap a = f a :=
  rfl

/-- Complete positivity applied to a Gram matrix and tested against a column. -/
lemma IsCompletelyPositive.sum_star_mul_apply_star_mul_nonneg {f : A →L[ℂ] B}
    (hf : f.IsCompletelyPositive) (n : ℕ) (a : Fin n → A) (b : Fin n → B) :
    0 ≤ ∑ i, ∑ j, star (b i) * f (star (a i) * a j) * b j := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    let X : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) A :=
      CStarMatrix.ofMatrix fun i j => if i = 0 then a j else 0
    let Y : CStarMatrix (Fin (n + 1)) (Fin (n + 1)) B :=
      CStarMatrix.ofMatrix fun i j => if j = 0 then b i else 0
    have hX (i j : Fin (n + 1)) : (star X * X) i j = star (a i) * a j := by
      rw [CStarMatrix.mul_apply]
      simp only [CStarMatrix.star_apply]
      change (∑ k, star (if k = 0 then a i else 0) * (if k = 0 then a j else 0)) = _
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    have hY (i : Fin (n + 1)) : Y i 0 = b i := by
      change (if (0 : Fin (n + 1)) = 0 then b i else 0) = _
      simp
    have h := CStarMatrix.nonneg_apply_self (star_left_conjugate_nonneg
      (hf (n + 1) (star X * X) (star_mul_self_nonneg X)) Y) 0
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.map_apply,
      hX, hY, Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    exact h

/-- Conditional complete positivity of a bounded endomorphism. The sum is tested on
families satisfying the cancellation constraint `∑ i, a i * b i = 0`. -/
def IsConditionallyCompletelyPositive (L : A →L[ℂ] A) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → A), (∑ i, a i * b i) = 0 →
    0 ≤ ∑ i, ∑ j, star (b i) * L (star (a i) * a j) * b j

/-- The dissipative kernel associated to a bounded linear map. -/
def dissipationKernel (L : A →L[ℂ] A) (a b : A) : A :=
  L (star a * b) - star (L a) * b - star a * L b

omit [StarOrderedRing A] in
/-- Conditional complete positivity gives a positive dissipative kernel. The unit
can be added to a test family to impose the cancellation constraint. -/
lemma IsConditionallyCompletelyPositive.sum_dissipationKernel_nonneg {L : A →L[ℂ] A}
    (hL : L.IsConditionallyCompletelyPositive) (hone : L 1 = 0)
    (hstar : ∀ a, L (star a) = star (L a))
    (n : ℕ) (a b : Fin n → A) :
    0 ≤ ∑ i, ∑ j, star (b i) * L.dissipationKernel (a i) (a j) * b j := by
  let c : A := ∑ i, a i * b i
  let a' : Fin (n + 1) → A := Fin.cons 1 a
  let b' : Fin (n + 1) → A := Fin.cons (-c) b
  have hc : (∑ i, a' i * b' i) = 0 := by
    simp [Fin.sum_univ_succ, a', b', c]
  have h := hL (n + 1) a' b' hc
  simp only [a', b', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, star_one, one_mul, mul_one,
    hone, hstar, star_zero, mul_zero, zero_mul, zero_add, star_neg, neg_mul, mul_neg,
    Finset.sum_neg_distrib, Finset.sum_add_distrib] at h
  have hleft :
      (∑ i, ∑ j, star (b i) * (star (a i) * L (a j)) * b j) =
        ∑ j, star c * L (a j) * b j := by
    rw [Finset.sum_comm]
    simp only [c, star_sum, star_mul, Finset.sum_mul, mul_assoc]
  have hright :
      (∑ i, ∑ j, star (b i) * (star (L (a i)) * a j) * b j) =
        ∑ i, star (b i) * star (L (a i)) * c := by
    simp only [c, Finset.mul_sum, mul_assoc]
  simp only [dissipationKernel, mul_sub, sub_mul, Finset.sum_sub_distrib, hleft, hright]
  convert h using 1
  abel

/-! ## B. Differentiating completely positive semigroups -/

variable {T : ℝ → A →L[ℂ] A} {L : A →L[ℂ] A}

omit [PartialOrder A] [StarOrderedRing A] in
private lemma hasDerivWithinAt_apply (h : HasDerivWithinAt T L (Ici 0) 0) (a : A) :
    HasDerivWithinAt (fun t => T t a) (L a) (Ici 0) 0 :=
  ((ContinuousLinearMap.apply ℂ A a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h

omit [PartialOrder A] [StarOrderedRing A] in
/-- The derivative at zero of a curve of unital maps annihilates the unit. -/
lemma generator_map_one_eq_zero (h : HasDerivWithinAt T L (Ici 0) 0)
    (hone : ∀ t : ℝ, 0 ≤ t → T t 1 = 1) : L 1 = 0 := by
  have hc : HasDerivWithinAt (fun t => T t 1) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (1 : A)).congr (fun t ht => hone t ht) (hone 0 le_rfl)
  exact ((hasDerivWithinAt_apply h 1).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hc.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- The derivative at zero of a curve of completely positive maps preserves the involution. -/
lemma generator_map_star (h : HasDerivWithinAt T L (Ici 0) 0)
    (hcp : ∀ t : ℝ, 0 ≤ t → (T t).IsCompletelyPositive) (a : A) :
    L (star a) = star (L a) := by
  have heq (t : ℝ) (ht : t ∈ Ici 0) : T t (star a) = star (T t a) :=
    map_star (hcp t ht).toCompletelyPositiveMap a
  have hs := (hasDerivWithinAt_apply h a).star.congr heq (heq 0 le_rfl)
  exact ((hasDerivWithinAt_apply h (star a)).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hs.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- The right derivative of completely positive maps at the identity is
conditionally completely positive. -/
lemma generator_isConditionallyCompletelyPositive (h : HasDerivWithinAt T L (Ici 0) 0)
    (hzero : T 0 = 1) (hcp : ∀ t : ℝ, 0 ≤ t → (T t).IsCompletelyPositive) :
    L.IsConditionallyCompletelyPositive := by
  classical
  intro n a b hab
  let f (t : ℝ) := ∑ i, ∑ j, star (b i) * T t (star (a i) * a j) * b j
  have hf0 : f 0 = 0 := by
    have h := congrArg (fun x : A => star x * x) hab
    rw [star_sum, Finset.sum_mul] at h
    simpa [f, hzero, star_mul, Finset.mul_sum, mul_assoc] using h
  have hd : HasDerivWithinAt f (∑ i, ∑ j, star (b i) * L (star (a i) * a j) * b j)
      (Ici 0) 0 := by
    apply HasDerivWithinAt.fun_sum
    intro i _
    apply HasDerivWithinAt.fun_sum
    intro j _
    exact ((hasDerivWithinAt_apply h (star (a i) * a j)).const_mul (star (b i))).mul_const (b j)
  let : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hlim := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun t ht =>
      ⟨le_of_lt ht, ne_of_gt ht⟩))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_module, sub_zero, hf0, sub_zero]
  exact smul_nonneg (inv_nonneg.mpr ht.le) ((hcp t ht.le).sum_star_mul_apply_star_mul_nonneg n a b)

/-- A norm-continuous unital completely positive semigroup has a unique bounded generator.
The generator preserves the involution, annihilates the unit and is conditionally
completely positive. The original semigroup is its exponential. -/
lemma existsUnique_generator_of_ucp_semigroup (T : ℝ → A →L[ℂ] A)
    (hT : ContinuousOn T (Ici 0)) (hzero : T 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t)
    (hone : ∀ t : ℝ, 0 ≤ t → T t 1 = 1)
    (hcp : ∀ t : ℝ, 0 ≤ t → (T t).IsCompletelyPositive) :
    ∃! L : A →L[ℂ] A, HasDerivWithinAt T L (Ici 0) 0 ∧
      (∀ t : ℝ, 0 ≤ t → T t = exp (t • L)) ∧ L 1 = 0 ∧
      (∀ a, L (star a) = star (L a)) ∧ L.IsConditionallyCompletelyPositive := by
  obtain ⟨L, ⟨hd, hexp⟩, huniq⟩ :=
    NormedAlgebra.existsUnique_generator_of_continuous_semigroup T hT hzero hadd
  exact ⟨L, ⟨hd, hexp, generator_map_one_eq_zero hd hone, generator_map_star hd hcp,
    generator_isConditionallyCompletelyPositive hd hzero hcp⟩, fun M hM => huniq M ⟨hM.1, hM.2.1⟩⟩

end ContinuousLinearMap
