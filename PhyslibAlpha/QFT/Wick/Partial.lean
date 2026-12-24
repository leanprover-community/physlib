/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Pairing

/-!
# Partial Wick contractions

Enumerate labelled contractions with any number of uncontracted fields.

## i. Overview

A partner map fixes each uncontracted position. The first unused position chooses
itself or an eligible partner, and recursion removes the chosen positions.
The value at that first position distinguishes the branches, so enumeration
requires no comparison of completed maps.

## ii. Key results

- `enumeratePartial` can leave a position unpaired. `partialPairings` starts with all slots.
- `mem_partialPairings` characterizes the output by involutivity and compatibility.
- `partialPairings_nodup` gives multiplicity one for every labelled contraction.
- `pairings_perm_filter_partialPairings` recovers the full terms with their multiplicities.

## iii. Table of contents

- A. Choosing a partner
- B. Enumeration without repetition
- C. Partial and complete contractions

## iv. References

- Physlib, `Physlib.QFT.PerturbationTheory.WickContraction.Basic`, disjoint pairs of positions.
-/

@[expose] public section

namespace QFT.Wick

variable {α : Type} [DecidableEq α] {ok : α → α → Bool} {xs : List α} {f : α → α}

/-!
## A. Choosing a partner
-/

/-- Partner maps supported on the available slots, with both ends of each line eligible. -/
private def PartialOn (ok : α → α → Bool) (xs : List α) (f : α → α) : Prop :=
  Function.Involutive f ∧ ∀ i, f i ≠ i → i ∈ xs ∧ ok i (f i) = true

private lemma PartialOn.fixed (h : PartialOn ok xs f) {i : α} (hi : i ∉ xs) : f i = i := by
  by_contra e
  exact hi (h.2 i e).1

private lemma PartialOn.link {x y : α} (hn : (x :: xs).Nodup)
    (hy : y ∈ x :: xs) (ho : y = x ∨ ok x y = true ∧ ok y x = true)
    (h : PartialOn ok (xs.erase y) f) : PartialOn ok (x :: xs) (Wick.link x y f) := by
  obtain ⟨hx, hd⟩ := List.nodup_cons.mp hn
  have fx := h.fixed (i := x) (fun m => hx (List.mem_of_mem_erase m))
  have fy := h.fixed (i := y) hd.not_mem_erase
  simp only [PartialOn, Function.Involutive, ← forall_and]
  intro i
  by_cases ix : i = x
  · subst i
    rw [link_left, link_right]
    exact ⟨rfl, fun ne => ⟨List.mem_cons_self, (ho.resolve_left ne).1⟩⟩
  by_cases iy : i = y
  · subst i
    rw [link_right, link_left]
    exact ⟨rfl, fun _ => ⟨hy, (ho.resolve_left ix).2⟩⟩
  rw [link_of_ne _ ix iy]
  refine ⟨?_, fun hi => ?_⟩
  · rw [link_of_ne, h.1 i]
    · rwa [Ne, h.1.eq_iff, fx]
    · rwa [Ne, h.1.eq_iff, fy]
  · obtain ⟨m, o⟩ := h.2 i hi
    exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_erase m), o⟩

private lemma PartialOn.remove {x : α} (hn : xs.Nodup) (h : PartialOn ok (x :: xs) f) :
    PartialOn ok (xs.erase (f x)) (fun i => if i = x ∨ i = f x then i else f i) := by
  simp only [PartialOn, Function.Involutive, ← forall_and]
  intro i
  by_cases e : i = x ∨ i = f x
  · simp [e]
  have ne : ¬(f i = x ∨ f i = f x) := by
    rwa [h.1.eq_iff, h.1.injective.eq_iff, or_comm]
  simp only [ite_eq_right e, ite_eq_right ne, h.1 i, true_and]
  intro hi
  obtain ⟨m, o⟩ := h.2 i hi
  obtain ⟨hx, hy⟩ := not_or.mp e
  exact ⟨hn.mem_erase_iff.mpr ⟨hy, (List.mem_cons.mp m).resolve_left hx⟩, o⟩

/-!
## B. Enumeration without repetition
-/

/-- Allow k choices, counting each pair and each field left uncontracted once. -/
def enumeratePartial (ok : α → α → Bool) : ℕ → List α → List (α → α)
  | _, [] => [id]
  | 0, _ :: _ => []
  | k + 1, x :: xs =>
    ((x :: xs).filter fun y => decide (y = x) || (ok x y && ok y x)).flatMap fun y =>
      (enumeratePartial ok k (xs.erase y)).map (link x y)

variable {k : ℕ}

private lemma mem_enumeratePartial (hn : xs.Nodup) (hk : xs.length ≤ k) :
    f ∈ enumeratePartial ok k xs ↔ PartialOn ok xs f := by
  induction k generalizing xs f with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst xs
    simp only [enumeratePartial, List.mem_singleton]
    exact ⟨by rintro rfl; simp [PartialOn, Function.Involutive],
      fun h => funext fun _ => h.fixed (by simp)⟩
  | succ k ih =>
    cases xs with
    | nil => simpa [enumeratePartial] using ih (f := f) hn (by simp)
    | cons x xs =>
      have hd := (List.nodup_cons.mp hn).2
      have recStep (y : α) (g : α → α) := ih (f := g) (hd.erase y)
        (List.length_erase_le.trans (Nat.le_of_succ_le_succ hk))
      simp only [enumeratePartial, List.mem_flatMap, List.mem_filter, Bool.or_eq_true,
        decide_eq_true_eq, Bool.and_eq_true, List.mem_map]
      constructor
      · rintro ⟨y, ⟨hy, ho⟩, g, hg, rfl⟩
        exact ((recStep y g).mp hg).link hn hy ho
      intro h
      have legal : f x ∈ x :: xs ∧ (f x = x ∨ ok x (f x) = true ∧ ok (f x) x = true) := by
        by_cases e : f x = x
        · simp [e]
        have r := h.2 (f x) (fun a => e (h.1.injective a))
        rw [h.1 x] at r
        exact ⟨r.1, .inr ⟨(h.2 x e).2, r.2⟩⟩
      refine ⟨f x, legal, _, (recStep _ _).mpr (h.remove hd), ?_⟩
      funext i
      by_cases e : i = x
      · simp [link, e]
      by_cases d : i = f x
      · simp [link, d, h.1 x, show f x ≠ x by rwa [d] at e]
      simp [link, e, d]

private lemma enumeratePartial_nodup (ok : α → α → Bool) (hn : xs.Nodup)
    (hk : xs.length ≤ k) : (enumeratePartial ok k xs).Nodup := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [enumeratePartial]
  | succ k ih =>
    cases xs with
    | nil => simp [enumeratePartial]
    | cons x xs =>
      rw [enumeratePartial]
      have hd := (List.nodup_cons.mp hn).2
      have hk' (y : α) : (xs.erase y).length ≤ k :=
        List.length_erase_le.trans (Nat.le_of_succ_le_succ hk)
      apply nodup_flatMap_link x (hn.filter _) _ (fun y _ => ih (hd.erase y) (hk' y))
      intro y _ f hf
      have h := (mem_enumeratePartial (hd.erase y) (hk' y)).mp hf
      exact ⟨h.fixed (fun m => (List.nodup_cons.mp hn).1 (List.mem_of_mem_erase m)),
        h.fixed hd.not_mem_erase⟩

/-!
## C. Partial and complete contractions
-/

variable {n : ℕ}

/-- Labelled partial contractions. A fixed point denotes an uncontracted field. -/
def partialPairings (ok : Fin n → Fin n → Bool) : List (Fin n → Fin n) :=
  enumeratePartial ok n (List.finRange n)

/-- Each labelled choice of disjoint pairs occurs at most once. -/
lemma partialPairings_nodup (ok : Fin n → Fin n → Bool) : (partialPairings ok).Nodup :=
  enumeratePartial_nodup (k := n) ok (List.nodup_finRange n) (by simp)

variable {ok : Fin n → Fin n → Bool} {p : Fin n → Fin n}

/-- Eligibility is tested at both ends of each pair and ignored at uncontracted fields. -/
@[simp] lemma mem_partialPairings :
    p ∈ partialPairings ok ↔ Function.Involutive p ∧ ∀ i, p i ≠ i → ok i (p i) = true := by
  rw [partialPairings, mem_enumeratePartial (k := n) (List.nodup_finRange n) (by simp)]
  simp [PartialOn]

/-- A fully contracted term is a partial contraction with no uncontracted fields. -/
lemma mem_pairings_iff_mem_partialPairings :
    p ∈ pairings ok ↔ p ∈ partialPairings ok ∧ ∀ i, p i ≠ i := by
  rw [mem_pairings, mem_partialPairings]
  exact ⟨fun ⟨hi, hn, ho⟩ => ⟨⟨hi, fun i _ => ho i⟩, hn⟩,
    fun ⟨⟨hi, ho⟩, hn⟩ => ⟨hi, hn, fun i => ho i (hn i)⟩⟩

/-- Discarding terms with uncontracted fields recovers the complete pairings up to list order. -/
lemma pairings_perm_filter_partialPairings (ok : Fin n → Fin n → Bool) :
    (pairings ok).Perm ((partialPairings ok).filter fun p => decide (∀ i, p i ≠ i)) := by
  apply (List.perm_ext_iff_of_nodup (pairings_nodup ok) ((partialPairings_nodup ok).filter _)).mpr
  intro p
  simp only [List.mem_filter, decide_eq_true_eq, mem_pairings_iff_mem_partialPairings]

end QFT.Wick
