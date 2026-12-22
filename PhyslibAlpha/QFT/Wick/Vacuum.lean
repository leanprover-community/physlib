/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.WickEquiv
public import PhyslibAlpha.QFT.Wick.WickTerms

/-!
# Vacuum expectation of Wick terms

Evaluate time-ordered words as scalar sums over complete pairings.

## i. Overview

A single time contraction acts as a scalar under vacuum expectation.
Applying this rule one pair at a time leaves a normal-ordered word.
Only the empty word contributes, and its coefficient retains the Wick sign.

## ii. Key results

- `Vacuum.timeOrder_eq_sum` expresses a correlator in terms of two-point functions.
- `Vacuum.timeOrder_eq_pairings` indexes the same sum by generated partner maps.

## iii. Table of contents

- A. Vacuum expectation and two-point functions
- B. Full contractions

## iv. References

- Physlib, `FieldSpecification.wicks_theorem` and `WickContraction.wickTerm`.
-/

@[expose] public noncomputable section
namespace QFT.Wick
open FieldSpecification FieldSpecification.WickAlgebra WickContraction

/-!
## A. Vacuum expectation and two-point functions
-/

/-- A normalized linear functional annihilating nonempty normal products and
factoring out a single time contraction on the left. -/
structure Vacuum (𝓕 : FieldSpecification) where
  /-- Expectation on the Wick algebra. -/
  expect : 𝓕.WickAlgebra →ₗ[ℂ] ℂ
  /-- The empty word has unit expectation. -/
  one : expect 1 = 1
  /-- Nonempty normal products have zero vacuum expectation. -/
  normal : ∀ φs : List 𝓕.FieldOp, φs ≠ [] → expect (𝓝(ofFieldOpList φs)) = 0
  /-- A contracted pair acts by its scalar expectation. -/
  contract_mul : ∀ (φ ψ : 𝓕.FieldOp) (X : 𝓕.WickAlgebra),
    expect (WickAlgebra.timeContract φ ψ * X) = expect (WickAlgebra.timeContract φ ψ) * expect X

namespace Vacuum
variable {𝓕 : FieldSpecification} (v : Vacuum 𝓕)

/-- Vacuum expectation of the time-ordered two-field word. -/
def twoPoint (φ ψ : 𝓕.FieldOp) : ℂ := v.expect (𝓣(ofFieldOpList [φ, ψ]))

/-- The ordering relation selects the raw product. Exchanging two fields contributes
their statistics sign, independently of the sign of the full pairing. -/
lemma twoPoint_eq_ite (φ ψ : 𝓕.FieldOp) :
    v.twoPoint φ ψ = if timeOrderRel φ ψ then v.expect (ofFieldOp φ * ofFieldOp ψ)
      else FieldStatistic.exchangeSign (𝓕.fieldOpStatistic φ) (𝓕.fieldOpStatistic ψ) *
        v.expect (ofFieldOp ψ * ofFieldOp φ) := by
  rw [twoPoint, ofFieldOpList_cons, ofFieldOpList_singleton]
  split
  · rename_i h
    rw [timeOrder_ofFieldOp_ofFieldOp_ordered h]
  · rename_i h
    rw [timeOrder_ofFieldOp_ofFieldOp_not_ordered h, Algebra.smul_mul_assoc, map_smul,
      smul_eq_mul]

lemma expect_timeContract (φ ψ : 𝓕.FieldOp) :
    v.expect (WickAlgebra.timeContract φ ψ) = v.twoPoint φ ψ := by
  have h := v.normal [φ, ψ] (by simp)
  rw [ofFieldOpList_cons, ofFieldOpList_singleton] at h
  rw [WickAlgebra.timeContract, map_sub, h, sub_zero, twoPoint,
    ofFieldOpList_cons, ofFieldOpList_singleton]

variable {φs : List 𝓕.FieldOp}

/-- Strip off all contractions while leaving the remaining operator untouched. -/
lemma expect_timeContract_mul (c : WickContraction φs.length) (X : 𝓕.WickAlgebra) :
    v.expect (↑c.timeContract * X) =
      (∏ a : c.val, v.twoPoint (φs.get (c.fstFieldOfContract a))
        (φs.get (c.sndFieldOfContract a))) * v.expect X := by
  rw [WickContraction.timeContract]
  induction (Finset.univ : Finset c.val) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Subalgebra.coe_mul, mul_assoc,
      v.contract_mul, v.expect_timeContract, ih, mul_assoc]

/-!
## B. Full contractions
-/

lemma uncontractedListGet_eq_nil_iff (c : WickContraction φs.length) :
    [c]ᵘᶜ = [] ↔ c.IsFull := by
  rw [uncontractedListGet, List.map_eq_nil_iff, IsFull,
    List.eq_nil_iff_forall_not_mem, Finset.eq_empty_iff_forall_notMem]
  simp only [uncontractedList_mem_iff]

/-- A Wick term contributes precisely its signed product when all slots are paired. -/
lemma expect_wickTerm (c : WickContraction φs.length) :
    v.expect c.wickTerm = if c.IsFull then
      c.sign * ∏ a : c.val, v.twoPoint (φs.get (c.fstFieldOfContract a))
        (φs.get (c.sndFieldOfContract a)) else 0 := by
  rw [wickTerm, Algebra.smul_mul_assoc, map_smul, smul_eq_mul, v.expect_timeContract_mul]
  split
  · rename_i h
    rw [(uncontractedListGet_eq_nil_iff c).mpr h, normalOrder_ofFieldOpList_nil, v.one, mul_one]
  · rename_i h
    rw [v.normal _ (mt (uncontractedListGet_eq_nil_iff c).mp h), mul_zero, mul_zero]

/-- The vacuum Wick expansion in native full contractions. -/
lemma timeOrder_eq_sum (φs : List 𝓕.FieldOp) :
    v.expect (𝓣(ofFieldOpList φs)) =
      ∑ c : {c : WickContraction φs.length // c.IsFull},
        c.val.sign * ∏ a : c.val.val, v.twoPoint (φs.get (c.val.fstFieldOfContract a))
          (φs.get (c.val.sndFieldOfContract a)) := by
  rw [wicks_theorem, map_sum]
  symm
  refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro c _ hc
    rw [v.expect_wickTerm, ite_eq_right (fun h => hc ⟨⟨c, h⟩, Finset.mem_univ _, rfl⟩)]
  · intro c _
    rw [v.expect_wickTerm, ite_eq_left c.property]

/-- Enumerate the scalar expansion by the partner maps returned by `pairings`. -/
lemma timeOrder_eq_pairings (φs : List 𝓕.FieldOp) :
    v.expect (𝓣(ofFieldOpList φs)) =
      ((pairings (n := φs.length) (fun _ _ => true)).attach.map fun p =>
        let c := (unrestrictedEquiv φs.length p).val
        c.sign * ∏ a : c.val, v.twoPoint (φs.get (c.fstFieldOfContract a))
          (φs.get (c.sndFieldOfContract a))).sum := by
  classical
  rw [v.timeOrder_eq_sum, ← List.sum_toFinset _ (pairings_nodup _).attach,
    ← Equiv.sum_comp (unrestrictedEquiv φs.length)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext
  simp

/-- Evaluating the enumerated Wick terms gives the same scalar sum as complete pairings. -/
lemma wickTerms_expect_sum (φs : List 𝓕.FieldOp) :
    ((wickTerms φs).map v.expect).sum =
      ∑ c : {c : WickContraction φs.length // c.IsFull},
        c.val.sign * ∏ a : c.val.val, v.twoPoint (φs.get (c.val.fstFieldOfContract a))
          (φs.get (c.val.sndFieldOfContract a)) := by
  rw [← map_list_sum, wickTerms_sum, v.timeOrder_eq_sum]

end Vacuum
end QFT.Wick
