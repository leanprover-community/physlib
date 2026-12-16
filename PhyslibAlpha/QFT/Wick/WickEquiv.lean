/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Physlib.QFT.PerturbationTheory.WickContraction.IsFull
public import PhyslibAlpha.QFT.Wick.PartialWickEquiv

/-!
# Complete Wick contractions of labelled slots

Connect the executable enumeration with Physlib Wick contractions.

## i. Overview

The equivalence in the main library identifies a full contraction with a
fixed-point-free involution. This file restricts it to the specified pairing rule.

## ii. Key results

- `wickEquiv` identifies the generated partner maps with all eligible full contractions.
- `toFullContraction` gives the native Wick contraction of an eligible partner map.
- `length_pairings_of_even` and `length_pairings_of_odd` count unrestricted full contractions
  of n labelled fields. There are (n − 1)!! for even n and none for odd n.

## iii. Table of contents

- A. The dictionary
- B. Counting contractions

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick
open Nat

/-!
## A. The dictionary
-/

variable {n : ℕ}

/-- A native contraction occurs in the full enumeration exactly when every slot
is paired and every pair is allowed in both orientations. -/
lemma toInvolution_mem_pairings_iff (ok : Fin n → Fin n → Bool) (c : WickContraction n) :
    c.toInvolution.val ∈ pairings ok ↔
      c.IsFull ∧ ∀ i j, {i, j} ∈ c.val → ok i j = true := by
  rw [mem_pairings_iff_mem_partialPairings, toInvolution_mem_partialPairings_iff,
    WickContraction.isFull_iff_equivInvolution_no_fixed_point, and_comm]
  rfl

/-- Eligible matchings with their native Physlib full-contraction data. -/
def wickEquiv (ok : Fin n → Fin n → Bool) :
    {p // p ∈ pairings ok} ≃
      {c : {w : WickContraction n // w.IsFull} //
        ∀ i, ok i (WickContraction.isFullInvolutionEquiv c |>.1 i) = true} where
  toFun p :=
    let q := (⟨p.val, (mem_pairings_iff_mem_partialPairings.mp p.property).1⟩ :
      {q // q ∈ partialPairings ok})
    let c := (partialWickEquiv ok q).val
    have hc : c.toInvolution.val = p.val := partialWickEquiv_toInvolution q
    have hm : c.toInvolution.val ∈ pairings ok := hc.symm ▸ p.property
    ⟨⟨c, ((toInvolution_mem_pairings_iff ok c).mp hm).1⟩, (mem_pairings.mp hm).2.2⟩
  invFun c :=
    let f := WickContraction.isFullInvolutionEquiv c.1
    ⟨f.1, mem_pairings.mpr ⟨f.2.1, f.2.2, c.2⟩⟩
  left_inv p := by
    apply Subtype.ext
    exact partialWickEquiv_toInvolution _
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact partialWickEquiv_of_toInvolution c.val.val _

variable {ok : Fin n → Fin n → Bool} {p : Fin n → Fin n}

@[simp] lemma wickEquiv_symm_val
    (c : {c : {w : WickContraction n // w.IsFull} //
      ∀ i, ok i (WickContraction.isFullInvolutionEquiv c |>.1 i) = true}) :
    ((wickEquiv ok).symm c).val = c.val.val.toInvolution.val := rfl

@[simp] lemma wickEquiv_toInvolution (q : {q // q ∈ pairings ok}) :
    (wickEquiv ok q).val.val.toInvolution.val = q.val :=
  congrArg Subtype.val ((wickEquiv ok).symm_apply_apply q)

/-- Forget the eligibility and fullness certificates to use Physlib's Wick operations. -/
def toFullContraction (hp : p ∈ pairings ok) : WickContraction n :=
  (wickEquiv ok ⟨p, hp⟩).val.val

@[simp] lemma toFullContraction_isFull (hp : p ∈ pairings ok) :
    (toFullContraction hp).IsFull :=
  (wickEquiv ok ⟨p, hp⟩).val.property

@[simp] lemma toFullContraction_toInvolution (hp : p ∈ pairings ok) :
    (toFullContraction hp).toInvolution.val = p :=
  wickEquiv_toInvolution ⟨p, hp⟩

@[simp] lemma toFullContraction_of_toInvolution (c : WickContraction n)
    (h : c.toInvolution.val ∈ pairings ok) : toFullContraction h = c :=
  partialWickEquiv_of_toInvolution c _

/-- A full pairing represents the same native contraction in both enumerations. -/
lemma partialWickEquiv_of_pairing (hp : p ∈ pairings ok) :
    (partialWickEquiv ok ⟨p, (mem_pairings_iff_mem_partialPairings.mp hp).1⟩).val =
      toFullContraction hp := rfl

/-!
## B. Counting contractions
-/

/-- Without species restrictions every full contraction is allowed. -/
def unrestrictedEquiv (n : ℕ) :
    {p // p ∈ pairings (n := n) (fun _ _ => true)} ≃
      {w : WickContraction n // w.IsFull} :=
  (wickEquiv _).trans (Equiv.subtypeUnivEquiv (fun _ _ => rfl))

lemma length_pairings_eq_card_isFull (n : ℕ) :
    (pairings (n := n) (fun _ _ => true)).length =
      Fintype.card {w : WickContraction n // w.IsFull} := by
  rw [← Fintype.card_congr (unrestrictedEquiv n)]
  simp [← List.mem_toFinset, List.toFinset_card_of_nodup (pairings_nodup _)]

lemma length_pairings_of_even (h : Even n) :
    (pairings (n := n) (fun _ _ => true)).length = (n - 1)‼ :=
  (length_pairings_eq_card_isFull n).trans (WickContraction.card_of_isfull_even h)

lemma length_pairings_of_odd (h : Odd n) :
    (pairings (n := n) (fun _ _ => true)).length = 0 :=
  (length_pairings_eq_card_isFull n).trans (WickContraction.card_of_isfull_odd h)

end QFT.Wick
