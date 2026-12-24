/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Physlib.QFT.PerturbationTheory.WickAlgebra.WicksTheorem
public import PhyslibAlpha.QFT.Wick.PartialWickEquiv

/-!
# Time-ordered products of labelled fields

Recover the time-ordered product by summing Wick terms with matching field statistics.

## i. Overview

The enumerator checks field statistics before recursing. Physlib’s
time contraction vanishes for a mixed pair, so this pruning preserves the sum.

## ii. Key results

- `wickTerms` lists the signed Wick terms for all statistically compatible partial pairings.
- `wickTerms_sum` evaluates the statistically filtered list in the Wick algebra.

## iii. Table of contents

- A. Time ordering

## iv. References

- Physlib, `FieldSpecification.wicks_theorem` and
  `WickContraction.timeContract_of_not_gradingCompliant`.
-/

@[expose] public section
namespace QFT.Wick
open WickContraction

/-!
## A. Time ordering
-/

open FieldSpecification FieldSpecification.WickAlgebra
variable {𝓕 : FieldSpecification} (φs : List 𝓕.FieldOp)

/-- Allow two operators to contract when their field statistics agree. -/
def sameStatistic (i j : Fin φs.length) : Bool :=
  decide (𝓕.fieldOpStatistic (φs.get i) = 𝓕.fieldOpStatistic (φs.get j))

lemma mem_partialPairings_sameStatistic (c : WickContraction φs.length) :
    c.toInvolution.val ∈ partialPairings (sameStatistic φs) ↔ GradingCompliant φs c := by
  rw [toInvolution_mem_partialPairings_iff]
  simp only [sameStatistic, decide_eq_true_eq, List.get_eq_getElem]
  constructor
  · intro h a
    apply h
    rw [← finset_eq_fstFieldOfContract_sndFieldOfContract]
    exact a.property
  · intro h i j hij
    let a : c.val := ⟨{i, j}, hij⟩
    have hi : i ∈ a.val := by simp [a]
    have hj : j ∈ a.val := by simp [a]
    rw [finset_eq_fstFieldOfContract_sndFieldOfContract] at hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj]
    · exact h a
    · exact (h a).symm

/-- Each native Wick term includes the contraction sign, the product of time contractions
and the normal-ordered word of uncontracted fields. -/
noncomputable def wickTerms : List 𝓕.WickAlgebra :=
  (partialPairings (sameStatistic φs)).attach.map fun p =>
    (partialWickEquiv (sameStatistic φs) p).val.wickTerm

/-- Summing over the generated partner maps gives the time-ordered product. -/
lemma wickTerms_sum : (wickTerms φs).sum = 𝓣(ofFieldOpList φs) := by
  classical
  rw [wicks_theorem, wickTerms, ← List.sum_toFinset _ (partialPairings_nodup _).attach]
  let e := partialWickEquiv (sameStatistic φs)
  refine Finset.sum_of_injOn (fun p => (e p).val)
    (Subtype.val_injective.comp e.injective).injOn (fun _ _ => Finset.mem_univ _)
    ?_ (fun _ _ => rfl)
  intro c _ hc
  have h : ¬ GradingCompliant φs c := by
    intro hg
    have hm := (mem_partialPairings_sameStatistic φs c).mpr hg
    let w : {c : WickContraction φs.length // ∀ i j, {i, j} ∈ c.val →
      sameStatistic φs i j = true} := ⟨c, (toInvolution_mem_partialPairings_iff _ c).mp hm⟩
    exact hc ⟨e.symm w, by simp, congrArg Subtype.val (e.apply_symm_apply w)⟩
  simp [wickTerm, timeContract_of_not_gradingCompliant φs c h]

end QFT.Wick
