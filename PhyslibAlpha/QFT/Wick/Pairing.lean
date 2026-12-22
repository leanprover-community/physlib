/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Lemma

/-!
# Complete Wick pairings

Pair every field occurrence with one other occurrence allowed by the contraction rule.

## i. Overview

The first unused position chooses a partner. Recursion only visits the remaining
positions. A filter at each step can rule out contractions between different
species before expanding further. Labelling each occurrence preserves the
multiplicity of contractions that give the same propagator product.
The partner of the first position distinguishes the branches. Each recursive
map fixes the removed positions, so inserting their pair loses no information.
The same enumeration works before choosing a time contour.

## ii. Key results

- `enumerate` pairs the remaining positions, and `pairings` starts with all labelled slots.
- `mem_pairings` proves soundness and completeness for a prescribed pairing rule.
- `pairings_nodup` counts labelled contractions only once.

## iii. Table of contents

- A. Pairing unused positions
- B. Full contractions

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick
variable {α : Type} [DecidableEq α]

/-!
## A. Pairing unused positions
-/

/-- Insert a pair at the two positions just removed from the work list. -/
def link (x y : α) (f : α → α) (i : α) : α :=
  if i = x then y else if i = y then x else f i

@[simp] lemma link_left (x y : α) (f : α → α) : link x y f x = y := by
  simp [link]

@[simp] lemma link_right (x y : α) (f : α → α) : link x y f y = x := by
  simp [link]

lemma link_of_ne {i x y : α} (f : α → α) (hx : i ≠ x) (hy : i ≠ y) :
    link x y f i = f i := by
  simp [link, hx, hy]

/-- Distinct partners give disjoint branches. Within each branch the recursive
maps can be recovered because they fix both endpoints. -/
lemma nodup_flatMap_link (x : α) {ys : List α} (hy : ys.Nodup)
    (choices : α → List (α → α)) (hn : ∀ y ∈ ys, (choices y).Nodup)
    (hf : ∀ y ∈ ys, ∀ f ∈ choices y, f x = x ∧ f y = y) :
    (ys.flatMap fun y => (choices y).map (link x y)).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro y m
    apply (hn y m).map_on
    intro f a g b e
    funext i
    by_cases hx : i = x
    · rw [hx, (hf y m f a).1, (hf y m g b).1]
    by_cases h : i = y
    · rw [h, (hf y m f a).2, (hf y m g b).2]
    simpa only [link_of_ne _ hx h] using congrFun e i
  · apply hy.imp
    intro y z ne p hp hq
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, _, e⟩ := List.mem_map.mp hq
    exact ne (by simpa only [link_left] using congrFun e.symm x)

/-- Choose a partner for the first remaining field, allowing at most k pairs. -/
def enumerate (ok : α → α → Bool) : ℕ → List α → List (α → α)
  | _, [] => [id]
  | 0, _ :: _ => []
  | k+1, x :: xs =>
    (xs.filter (fun y => ok x y && ok y x)).flatMap fun y =>
      (enumerate ok k (xs.erase y)).map (link x y)

/-- The partner map restricts to a permitted full contraction on the list. -/
def Covers (ok : α → α → Bool) (xs : List α) (f : α → α) : Prop :=
  ∀ i ∈ xs, f i ∈ xs ∧ f i ≠ i ∧ f (f i) = i ∧ ok i (f i) = true

variable {ok : α → α → Bool} {k : ℕ} {xs : List α} {f : α → α}

/-- A partner map leaves every position outside the work list unchanged. -/
lemma enumerate_fixed_of_not_mem (h : f ∈ enumerate ok k xs) {i : α} (hi : i ∉ xs) :
    f i = i := by
  induction k generalizing xs f with
  | zero => cases xs <;> simp_all [enumerate]
  | succ k ih =>
    cases xs with
    | nil => simp_all [enumerate]
    | cons x xs =>
      rw [enumerate] at h
      obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      rw [List.mem_cons, not_or] at hi
      obtain ⟨hx, hs⟩ := hi
      have ny : i ≠ y := by rintro rfl; exact hs (List.mem_filter.mp hy).1
      rw [link_of_ne _ hx ny]
      exact ih hg (fun m => hs (List.mem_of_mem_erase m))

/-- The recursive enumeration generates each labelled contraction at most once,
even when the recursion budget is smaller than the list length. -/
lemma enumerate_nodup (ok : α → α → Bool) (k : ℕ) (hn : xs.Nodup) :
    (enumerate ok k xs).Nodup := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [enumerate]
  | succ k ih =>
    cases xs with
    | nil => simp [enumerate]
    | cons x xs =>
      obtain ⟨hx, hd⟩ := List.nodup_cons.mp hn
      rw [enumerate]
      apply nodup_flatMap_link x (hd.filter _) _ (fun y _ => ih (hd.erase y))
      intro y _ f hf
      exact ⟨enumerate_fixed_of_not_mem hf (fun m => hx (List.mem_of_mem_erase m)),
        enumerate_fixed_of_not_mem hf hd.not_mem_erase⟩

lemma covers_of_mem (hn : xs.Nodup) (h : f ∈ enumerate ok k xs) : Covers ok xs f := by
  induction k generalizing xs f with
  | zero =>
    cases xs <;> simp_all [enumerate, Covers]
  | succ k ih =>
    cases xs with
    | nil => simp [Covers]
    | cons x xs =>
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
      simp only [enumerate, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
        List.mem_map] at h
      obtain ⟨y, ⟨hy, hxy, hyx⟩, g, hg, rfl⟩ := h
      have hyx' : y ≠ x := by rintro rfl; contradiction
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [link, hy, hyx', hxy]
      by_cases e : i = y
      · subst i
        simp [link, hyx', Ne.symm hyx', hyx]
      obtain ⟨hg', hne, hgg, ho⟩ := ih (hn.erase y) hg i (hn.mem_erase_iff.mpr ⟨e, hi⟩)
      obtain ⟨hgy, hm⟩ := hn.mem_erase_iff.mp hg'
      have nx : i ≠ x := by rintro rfl; contradiction
      have ngx : g i ≠ x := by rintro rfl; contradiction
      simp [link, e, nx, ngx, hgy, hm, hne, hgg, ho]

/-- Removing a field and its partner leaves a complete contraction on the remaining slots. -/
lemma Covers.remove {x : α} (h : Covers ok (x :: xs) f) (hx : x ∉ xs) (hn : xs.Nodup) :
    Covers ok (xs.erase (f x)) f := by
  have inv := (h x (by simp)).2.2.1
  intro i hi
  obtain ⟨ei, hi⟩ := hn.mem_erase_iff.mp hi
  obtain ⟨m, n, v, o⟩ := h i (List.mem_cons_of_mem _ hi)
  have n₁ : f i ≠ x := by intro e; rw [e] at v; exact ei v.symm
  have n₂ : f i ≠ f x := by
    intro e
    rw [e, inv] at v
    exact hx (v.symm ▸ hi)
  exact ⟨hn.mem_erase_iff.mpr ⟨n₂, (List.mem_cons.mp m).resolve_left n₁⟩, n, v, o⟩

lemma exists_mem_of_covers (hn : xs.Nodup) (hk : xs.length ≤ k)
    (h : Covers ok xs f) : ∃ g ∈ enumerate ok k xs, ∀ i ∈ xs, g i = f i := by
  induction k generalizing xs with
  | zero =>
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    simp [this, enumerate]
  | succ k ih =>
    cases xs with
    | nil => simp [enumerate]
    | cons x xs =>
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
      obtain ⟨hm, ne, inv, ho⟩ := h x (by simp)
      have hy := (List.mem_cons.mp hm).resolve_left ne
      have hb := (h (f x) hm).2.2.2
      rw [inv] at hb
      obtain ⟨g,hg,eg⟩ := ih (hn.erase _) (List.length_erase_le.trans
        (Nat.le_of_succ_le_succ hk)) (h.remove hx hn)
      refine ⟨link x (f x) g, ?_, ?_⟩
      · rw [enumerate]
        exact List.mem_flatMap.mpr ⟨f x, List.mem_filter.mpr ⟨hy, by simp [ho,hb]⟩,
          List.mem_map.mpr ⟨g,hg,rfl⟩⟩
      intro i hi
      by_cases e : i = x
      · simp [link,e]
      by_cases o : i = f x
      · simp [link,o,ne,inv]
      exact (show link x (f x) g i = g i by simp [link,e,o]).trans
        (eg i (hn.mem_erase_iff.mpr ⟨o,(List.mem_cons.mp hi).resolve_left e⟩))

/-!
## B. Full contractions
-/

variable {n : ℕ}

/-- All labelled contractions of n slots allowed in both orientations. -/
def pairings (ok : Fin n → Fin n → Bool) : List (Fin n → Fin n) :=
  enumerate ok n (List.finRange n)

lemma pairings_nodup (ok : Fin n → Fin n → Bool) : (pairings ok).Nodup :=
  enumerate_nodup ok n (List.nodup_finRange n)

@[simp] lemma dedup_pairings (ok : Fin n → Fin n → Bool) : (pairings ok).dedup = pairings ok :=
  (pairings_nodup ok).dedup

@[simp] lemma mem_pairings {ok : Fin n → Fin n → Bool} {p : Fin n → Fin n} :
    p ∈ pairings ok ↔ Function.Involutive p ∧ (∀ i, p i ≠ i) ∧ ∀ i, ok i (p i) = true := by
  rw [pairings]
  constructor
  · intro h
    have c (i : Fin n) := covers_of_mem (List.nodup_finRange n) h i (List.mem_finRange i)
    exact ⟨fun i => (c i).2.2.1, fun i => (c i).2.1, fun i => (c i).2.2.2⟩
  rintro ⟨hi,hf,ho⟩
  obtain ⟨g,hg,eg⟩ := exists_mem_of_covers (f := p) (ok := ok)
    (List.nodup_finRange n) (by simp : (List.finRange n).length ≤ n)
    (fun i _ => ⟨List.mem_finRange _, hf i, hi i, ho i⟩)
  exact (show g = p from funext fun i => eg i (List.mem_finRange _)) ▸ hg

end QFT.Wick
