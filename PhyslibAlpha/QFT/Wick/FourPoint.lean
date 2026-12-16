/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Vacuum

/-!
# Four-point Wick expansion

Compute the three contributions with their exchange signs.

## i. Overview

The direct pairing requires no exchanges. The crossed pairing moves the third
operator past the second. The nested pairing moves the fourth past both.

## ii. Key results

- `Vacuum.fourPoint` evaluates a time-ordered four-field word.

## iii. Table of contents

- A. Full pairings of four slots
- B. Exchange signs
- C. Four-point function

## iv. References

- Physlib, `WickContraction.sign` and `WickContraction.card_of_isfull_even`.
-/

@[expose] public noncomputable section
open FieldSpecification FieldStatistic FieldSpecification.WickAlgebra
namespace QFT.Wick
namespace FourPoint

/-!
## A. Full pairings of four slots
-/

/-- A complete pairing of four ordered slots. -/
abbrev FullFour := {c : WickContraction 4 // c.IsFull}

/-- Consecutive pairs. -/
def direct : FullFour := ⟨⟨{{0, 1}, {2, 3}}, by decide⟩, by unfold WickContraction.IsFull; decide⟩

/-- Interleaved pairs. -/
def crossed : FullFour := ⟨⟨{{0, 2}, {1, 3}}, by decide⟩, by unfold WickContraction.IsFull; decide⟩

/-- The outer pair encloses the inner pair. -/
def nested : FullFour := ⟨⟨{{0, 3}, {1, 2}}, by decide⟩, by unfold WickContraction.IsFull; decide⟩

lemma fullFour_univ : (Finset.univ : Finset FullFour) = {direct, crossed, nested} := by
  symm
  apply Finset.eq_univ_of_card
  rw [WickContraction.card_of_isfull_even (by decide)]
  decide

private lemma prod_pairs (z : FullFour) (i j k l : Fin 4)
    (h : z.val.val = {{i, j}, {k, l}}) (hne : ({i, j} : Finset _) ≠ {k, l})
    (hij : i < j) (hkl : k < l) (f : Fin 4 → Fin 4 → ℂ) :
    ∏ p, f (z.val.fstFieldOfContract p) (z.val.sndFieldOfContract p) = f i j * f k l := by
  let p : z.val.val := ⟨{i, j}, by simp [h]⟩
  let q : z.val.val := ⟨{k, l}, by simp [h]⟩
  have hpq : p ≠ q := fun e => hne (congrArg Subtype.val e)
  have hu : (Finset.univ : Finset z.val.val) = {p, q} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hpq, Fintype.card_coe, h, Finset.card_pair hne]
  rw [hu, Finset.prod_pair hpq,
    z.val.eq_fstFieldOfContract_of_mem p i j (by simp [p]) (by simp [p]) hij,
    z.val.eq_sndFieldOfContract_of_mem p i j (by simp [p]) (by simp [p]) hij,
    z.val.eq_fstFieldOfContract_of_mem q k l (by simp [q]) (by simp [q]) hkl,
    z.val.eq_sndFieldOfContract_of_mem q k l (by simp [q]) (by simp [q]) hkl]

/-!
## B. Exchange signs
-/

variable {𝓕 : FieldSpecification} (a b c d : 𝓕.FieldOp)

lemma sign_direct :
    WickContraction.sign [a, b, c, d] direct.val = 1 := by
  refine (prod_pairs direct 0 1 2 3 rfl (by decide) (by decide)
    (by decide) (fun i j =>
      𝓢(𝓕 |>ₛ [a, b, c, d].get j, 𝓕 |>ₛ ⟨[a, b, c, d].get, direct.val.signFinset i j⟩))).trans ?_
  rw [show direct.val.signFinset 0 1 = ∅ by decide,
    show direct.val.signFinset 2 3 = ∅ by decide]
  simp

lemma sign_crossed :
    WickContraction.sign [a, b, c, d] crossed.val = 𝓢(𝓕 |>ₛ c, 𝓕 |>ₛ b) := by
  refine (prod_pairs crossed 0 2 1 3 rfl (by decide) (by decide)
    (by decide) (fun i j =>
      𝓢(𝓕 |>ₛ [a, b, c, d].get j, 𝓕 |>ₛ ⟨[a, b, c, d].get, crossed.val.signFinset i j⟩))).trans ?_
  rw [show crossed.val.signFinset 0 2 = {1} by decide,
    show crossed.val.signFinset 1 3 = ∅ by decide]
  simp [ofFinset_singleton]

lemma sign_nested :
    WickContraction.sign [a, b, c, d] nested.val = 𝓢(𝓕 |>ₛ d, (𝓕 |>ₛ b) * (𝓕 |>ₛ c)) := by
  refine (prod_pairs nested 0 3 1 2 rfl (by decide) (by decide)
    (by decide) (fun i j =>
      𝓢(𝓕 |>ₛ [a, b, c, d].get j, 𝓕 |>ₛ ⟨[a, b, c, d].get, nested.val.signFinset i j⟩))).trans ?_
  rw [show nested.val.signFinset 0 3 = {1, 2} by decide,
    show nested.val.signFinset 1 2 = ∅ by decide]
  have h : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
  rw [ofFinset_insert _ [a, b, c, d] {2} 1 h]
  simp [ofFinset_singleton]

end FourPoint

/-!
## C. Four-point function
-/

open FourPoint

/-- Wick expansion for four fields of arbitrary statistics. -/
lemma Vacuum.fourPoint {𝓕 : FieldSpecification} (v : Vacuum 𝓕) (a b c d : 𝓕.FieldOp) :
    v.expect (𝓣(ofFieldOpList [a, b, c, d])) =
      v.twoPoint a b * v.twoPoint c d +
      𝓢(𝓕 |>ₛ c, 𝓕 |>ₛ b) * (v.twoPoint a c * v.twoPoint b d) +
      𝓢(𝓕 |>ₛ d, (𝓕 |>ₛ b) * (𝓕 |>ₛ c)) * (v.twoPoint a d * v.twoPoint b c) := by
  let f := fun i j : Fin 4 => v.twoPoint ([a, b, c, d].get i) ([a, b, c, d].get j)
  rw [v.timeOrder_eq_sum]
  change (∑ z : FullFour, WickContraction.sign [a, b, c, d] z.val *
    ∏ p, f (z.val.fstFieldOfContract p) (z.val.sndFieldOfContract p)) = _
  rw [fullFour_univ,
    Finset.sum_insert (show direct ∉ ({crossed, nested} : Finset FullFour) by decide),
    Finset.sum_pair (show crossed ≠ nested by decide), sign_direct, sign_crossed, sign_nested,
    prod_pairs direct 0 1 2 3 rfl (by decide) (by decide) (by decide) f,
    prod_pairs crossed 0 2 1 3 rfl (by decide) (by decide) (by decide) f,
    prod_pairs nested 0 3 1 2 rfl (by decide) (by decide) (by decide) f,
    one_mul, ← add_assoc]
  rfl

end QFT.Wick
