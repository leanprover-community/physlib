/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Physlib.QFT.PerturbationTheory.WickContraction.Involutions
public import Physlib.QFT.PerturbationTheory.WickContraction.Uncontracted
public import PhyslibAlpha.QFT.Wick.Partial

/-!
# Partial partner maps and native Wick contractions

Identify the enumerated partner maps with Physlib Wick contractions satisfying the pairing rule.

## i. Overview

A fixed position represents an uncontracted field. The translation to disjoint
pairs respects the eligibility test in both directions.

## ii. Key results

- `partialWickEquiv` identifies the two descriptions.
- `mem_uncontracted_iff` identifies the normal-ordered remainder.

## iii. Table of contents

- A. Partial contractions

## iv. References

- Physlib, `WickContraction.equivInvolution`.
-/

@[expose] public section
namespace QFT.Wick
open WickContraction

/-!
## A. Partial contractions
-/

variable {n : ℕ}

lemma toInvolution_mem_partialPairings_iff (ok : Fin n → Fin n → Bool) (c : WickContraction n) :
    c.toInvolution.val ∈ partialPairings ok ↔ ∀ i j, {i, j} ∈ c.val → ok i j = true := by
  rw [mem_partialPairings, and_iff_right c.toInvolution.property]
  constructor
  · intro h i j hij
    have hd := (c.getDual?_eq_some_iff_mem i j).mpr hij
    specialize h i
    simpa [toInvolution, hd, Ne.symm (c.getDual?_eq_some_neq i j hd)] using h
  · intro h i hi
    simp only [toInvolution] at hi ⊢
    split
    · exact h _ _ (c.self_getDual?_get_mem i _)
    · simp_all

/-- Partner maps correspond to Wick contractions whose pairs satisfy the rule in both directions. -/
def partialWickEquiv (ok : Fin n → Fin n → Bool) :
    {p // p ∈ partialPairings ok} ≃
      {c : WickContraction n // ∀ i j, {i, j} ∈ c.val → ok i j = true} where
  toFun p :=
    let f := (⟨p.val, (mem_partialPairings.mp p.property).1⟩ :
      {f : Fin n → Fin n // Function.Involutive f})
    ⟨fromInvolution f, by
      rw [← toInvolution_mem_partialPairings_iff, fromInvolution_toInvolution]
      exact p.property⟩
  invFun c := ⟨c.val.toInvolution.val,
    (toInvolution_mem_partialPairings_iff ok c.val).mpr c.property⟩
  left_inv p := by apply Subtype.ext; simp [fromInvolution_toInvolution]
  right_inv c := by apply Subtype.ext; simp [toInvolution_fromInvolution]

variable {ok : Fin n → Fin n → Bool}

@[simp] lemma partialWickEquiv_symm_val
    (c : {c : WickContraction n // ∀ i j, {i, j} ∈ c.val → ok i j = true}) :
    ((partialWickEquiv ok).symm c).val = c.val.toInvolution.val := rfl

@[simp] lemma partialWickEquiv_toInvolution (p : {p // p ∈ partialPairings ok}) :
    (partialWickEquiv ok p).val.toInvolution.val = p.val :=
  congrArg Subtype.val ((partialWickEquiv ok).symm_apply_apply p)

/-- Reconstruct a native contraction from its eligible partner map. -/
@[simp] lemma partialWickEquiv_of_toInvolution (c : WickContraction n)
    (h : c.toInvolution.val ∈ partialPairings ok) :
    (partialWickEquiv ok ⟨c.toInvolution.val, h⟩).val = c :=
  toInvolution_fromInvolution c

/-- The normal-ordered remainder keeps exactly the fixed positions. -/
@[simp] lemma mem_uncontracted_iff (p : {p // p ∈ partialPairings ok})
    (i : Fin n) : i ∈ (partialWickEquiv ok p).val.uncontracted ↔ p.val i = i := by
  rw [← getDual?_eq_none_iff_mem_uncontracted, ← Option.not_isSome_iff_eq_none]
  simp [partialWickEquiv]

end QFT.Wick
