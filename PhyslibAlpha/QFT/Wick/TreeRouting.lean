/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.CutFlow
public import Mathlib.Data.Fintype.BigOperators

/-!
# Routing external momenta through a connected Wick contraction

## i. Overview

Keep all field and derivative labels on the word and put one momentum on each
slot. Opposite slots carry opposite momenta. To route a conserved list of
external momenta, send each one along the graph to a common vertex. This works
at every loop order and over any additive commutative group.

On a tree, a vertex colouring is equivalent to its value at the root together
with the changes of colour on the internal lines. Connectivity gives injectivity
and the edge count gives surjectivity. A single change thus isolates any line.

## ii. Key results

- `connected_induction` propagates a vertex property along internal lines.
- `colouring` constructs a cut through a specified internal line.
- `exists_flow` routes all external momenta at once.
- `existsUnique` proves that the routing is unique for a tree.
- `route_flow` verifies the executable cut search.

## iii. Table of contents

- A. Connectivity
- B. Cuts of a tree
- C. Superposition of paths
- D. Uniqueness on a tree

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick.TreeRouting

variable {α : Type} {n ℓ : ℕ} {w : Word α n} {p : Partners w} {r : PairingRule α}

/-!
## A. Connectivity
-/

/-- Starting at any vertex, every vertex can be reached along internal lines. -/
lemma connected_induction (hp : p ∈ r.select ℓ w) (P : Fin n → Prop)
    (root : Fin n) (h : P root)
    (step : ∀ i a b, (w.get i).site = some a → (w.get (p i)).site = some b → P a → P b) :
    ∀ v, P v := by
  classical
  obtain ⟨⟨hi, _, _⟩, _, hc⟩ := PairingRule.mem_select.mp hp
  let s := (List.finRange n).filter (fun v => decide (P v))
  have hs : s.Sublist (List.finRange n) := List.filter_sublist
  have mem (v : Fin n) : v ∈ s ↔ P v := by simp [s]
  have ne : s ≠ [] := List.ne_nil_of_mem ((mem root).mpr h)
  by_cases he : s.length = n
  · have eq := hs.eq_of_length (by simpa using he)
    intro v
    exact (mem v).mp (eq.symm ▸ List.mem_finRange v)
  obtain ⟨⟨a,b⟩, hab, hne⟩ := (connected_iff _).mp hc s hs ne he
  obtain ⟨i, _, e⟩ := List.mem_filterMap.mp hab
  cases ha : (w.get i).site <;> cases hb : (w.get (p i)).site <;>
    simp [-List.get_eq_getElem, ha, hb] at e
  obtain ⟨rfl, rfl⟩ := e
  rename_i a b
  have iff : a ∈ s ↔ b ∈ s := by
    rw [mem, mem]
    exact ⟨step i a b ha hb, step (p i) b a hb (by rw [hi, ha])⟩
  exact (hne (by simp [iff])).elim

/-!
## B. Cuts of a tree
-/

private def reps (w : Word α n) (p : Partners w) :=
  ((lines w p).filter fun i => (w.get i).site.isSome &&
    (w.get (p i)).site.isSome).toFinset

private lemma card_reps (w : Word α n) (p : Partners w) :
    (reps w p).card = (internal w p).length := by
  have hn : (lines w p).Nodup := (List.nodup_finRange _).filter _
  rw [reps, List.toFinset_card_of_nodup (hn.filter _), internal]
  induction lines w p with
  | nil => rfl
  | cons i l ih =>
    cases ha : (w.get i).site <;> cases hb : (w.get (p i)).site <;>
      simp [-List.get_eq_getElem, ha, hb, ih]

private def colours (w : Word α n) (p : Partners w) (root : Fin n) (c : Fin n → Bool) :
    ((↥(reps w p)) → Bool) × Bool :=
  (fun i => c ((w.get i.val).site.getD root) ^^ c ((w.get (p i.val)).site.getD root),
    c root)

private lemma diff (hp : p ∈ r.select ℓ w) (root : Fin n) (i : Fin w.length)
    {a b : Fin n} (ha : (w.get i).site = some a) (hb : (w.get (p i)).site = some b) :
    ∃ j : ↥(reps w p), j.val = min i (p i) ∧
      ∀ c, (colours w p root c).1 j = (c a ^^ c b) := by
  obtain ⟨⟨hi, hf, _⟩, _⟩ := PairingRule.mem_select.mp hp
  rcases lt_or_gt_of_ne (hf i) with h | h
  · refine ⟨⟨p i, by simp [reps, lines, hi i, h, -List.get_eq_getElem, ha, hb]⟩,
      (min_eq_right h.le).symm, ?_⟩
    intro c
    simp [colours, -List.get_eq_getElem, hi i, ha, hb, Bool.xor_comm]
  · exact ⟨⟨i, by simp [reps, lines, h, -List.get_eq_getElem, ha, hb]⟩, (min_eq_left h.le).symm,
      fun c => by simp [colours, -List.get_eq_getElem, ha, hb]⟩

/-- Colour the vertices so that only the chosen line changes colour.
The representative of an unoriented line is its earlier slot. -/
lemma colouring (hp : p ∈ r.select 0 w) (i : Fin w.length) :
    ∃ c : Fin n → Bool, ∀ j a b, (w.get j).site = some a → (w.get (p j)).site = some b →
      (c a ^^ c b) = decide (min j (p j) = min i (p i)) := by
  obtain ⟨_, ⟨hn, he⟩, _⟩ := PairingRule.mem_select.mp hp
  let root : Fin n := ⟨0, hn⟩
  have inj : Function.Injective (colours w p root) := by
    intro c d h
    funext v
    refine connected_induction hp (fun x => c x = d x) root (congrArg Prod.snd h) ?_ v
    intro j a b ha hb hab
    obtain ⟨k, _, hk⟩ := diff hp root j ha hb
    have e := congrArg (fun x => x.1 k) h
    rw [hk, hk, hab] at e
    exact Bool.xor_right_inj.mp e
  have sur := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
      card_reps, ← pow_succ, he, Nat.add_zero]⟩).2
  obtain ⟨c, hc⟩ := sur (fun k => decide (k.val = min i (p i)), false)
  refine ⟨c, fun j a b ha hb => ?_⟩
  obtain ⟨k, ek, hk⟩ := diff hp root j ha hb
  rw [← hk, hc]
  simp [ek]

open Finset CutFlow

/-- Every internal slot of a selected tree is the sole inside endpoint of a cut. -/
lemma cut (hp : p ∈ r.select 0 w) {i : Fin w.length} (ha : (w.get i).site ≠ none)
    (hb : (w.get (p i)).site ≠ none) :
    ∃ S, crossing w p S = {i} := by
  obtain ⟨a, ea⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨b, eb⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨c, hc⟩ := colouring hp i
  let S := univ.filter fun v => c v = c a
  have hin : i ∈ side w S := mem_side.mpr ⟨a, by simp [S], ea⟩
  have ne : c b ≠ c a := by
    intro e
    simpa [e] using hc i a b ea eb
  have hout : p i ∉ side w S := by simp [-List.get_eq_getElem, eb, S, ne]
  refine ⟨S, ?_⟩
  ext j
  rw [mem_singleton, mem_crossing]
  refine ⟨?_, by rintro rfl; exact ⟨hin, hout, hb⟩⟩
  rintro ⟨hj, hj', hjb⟩
  obtain ⟨x, hx, ex⟩ := mem_side.mp hj
  obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.mp hjb
  have hxy : c x ≠ c y := fun e =>
    hj' (mem_side.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, e.symm.trans (mem_filter.mp hx).2⟩, ey⟩)
  have hmin : min j (p j) = min i (p i) := by
    apply of_decide_eq_true
    rw [← hc j x y ex ey]
    cases hx' : c x <;> cases hy' : c y <;> simp_all only [ne_eq, not_true_eq_false] <;> rfl
  have inv := (PairingRule.mem_select.mp hp).1.1
  have hji : j = i ∨ j = p i := by
    rcases min_choice j (p j) with h | h <;> rcases min_choice i (p i) with e | e <;>
      rw [h, e] at hmin
    · exact .inl hmin
    · exact .inr hmin
    · exact .inr ((inv j).symm.trans (congrArg p hmin))
    · exact .inl (inv.injective hmin)
  exact hji.resolve_right (fun h => hout (h ▸ hj))

/-!
## C. Superposition of paths
-/

variable {G : Type*} [AddCommGroup G]

/-- Momentum assignments agreeing with k on observable slots. -/
structure Flow (w : Word α n) (p : Partners w) (k q : Fin w.length → G) : Prop where
  /-- Opposite momenta at the endpoints of a line. -/
  flip : ∀ i, q (p i) = -q i
  /-- Momentum conservation at each interaction. -/
  conserved : Conserved w q
  /-- Prescribed external momenta. -/
  boundary : ∀ i, (w.get i).site = none → q i = k i

private def pulse (p : Partners w) (j : Fin w.length) (g : G) (i : Fin w.length) :=
  (if i = j then g else 0) - (if i = p j then g else 0)

private lemma flip_pulse (inv : Function.Involutive p) (j : Fin w.length) (g : G)
    (i : Fin w.length) : pulse p j g (p i) = -pulse p j g i := by
  simp only [pulse, inv.injective.eq_iff, show p i = j ↔ i = p j from
    ⟨fun h => (inv i).symm.trans (congrArg p h), fun h => h ▸ inv j⟩, neg_sub]

private lemma sum_pulse (p : Partners w) (j : Fin w.length) (g : G) (v : Fin n) :
    ∑ i : Fin w.length with (w.get i).site = some v, pulse p j g i =
      (if (w.get j).site = some v then g else 0) -
        (if (w.get (p j)).site = some v then g else 0) := by
  simp [pulse, sum_sub_distrib, sum_ite_eq']

private lemma path (hp : p ∈ r.select ℓ w) (j : Fin w.length)
    (hj : (w.get j).site = none) (g : G) (root : Fin n) :
    ∃ q : Fin w.length → G, (∀ i, q (p i) = -q i) ∧
      (∀ i, (w.get i).site = none → q i = if i = j then g else 0) ∧
      ∀ v : Fin n, ∑ i : Fin w.length with (w.get i).site = some v, q i =
        -(if root = v then g else 0) := by
  obtain ⟨⟨inv, _, hall⟩, _⟩ := PairingRule.mem_select.mp hp
  have h : (w.get (p j)).site ≠ none := by
    intro e
    simpa [PairingRule.allowed, -List.get_eq_getElem, hj, e] using hall j
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h
  revert root
  refine connected_induction hp _ u ?_ ?_
  · refine ⟨pulse p j g, flip_pulse inv j g, ?_, ?_⟩
    · intro i hi
      have ne : i ≠ p j := fun e => h (e ▸ hi)
      simp [pulse, ne]
    · intro v
      rw [sum_pulse, hj, hu]
      simp
  · rintro k a b ha hb ⟨q, hq, he, hv⟩
    refine ⟨fun i => q i + pulse p k g i, ?_, ?_, ?_⟩
    · intro i
      simp only [hq, flip_pulse inv, neg_add]
    · intro i hi
      have h₁ : i ≠ k := by rintro rfl; rw [hi] at ha; contradiction
      have h₂ : i ≠ p k := by rintro rfl; rw [hi] at hb; contradiction
      simp [he i hi, pulse, h₁, h₂]
    · intro v
      rw [sum_add_distrib, hv, sum_pulse, ha, hb]
      simp [sub_eq_add_neg, ← add_assoc]

variable {k q : Fin w.length → G}

/-- Any connected contraction admits a routing when the total incoming
momentum is zero. The proof superposes paths to vertex zero. -/
lemma exists_flow (hp : p ∈ r.select ℓ w)
    (hk : ∑ j : Fin w.length with (w.get j).site = none, k j = 0) :
    ∃ q, Flow w p k q := by
  let root : Fin n := ⟨0, (PairingRule.mem_select.mp hp).2.1.1⟩
  let E := univ.filter fun j : Fin w.length => (w.get j).site = none
  have H (j : ↥E) := path hp j.val (mem_filter.mp j.property).2 (k j.val) root
  choose f hf using H
  refine ⟨fun i => ∑ j, f j i, ?_, ?_, ?_⟩
  · intro i
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => (hf j).1 i
  · intro v
    rw [sum_comm]
    simp_rw [fun j => (hf j).2.2 v]
    by_cases h : root = v
    · simp only [h, ↓reduceIte, sum_neg_distrib, Finset.sum_coe_sort E k]
      exact neg_eq_zero.mpr hk
    · simp [h]
  · intro i hi
    simp_rw [fun j => (hf j).2.1 i hi]
    rw [sum_coe_sort E (fun j => if i = j then k j else 0)]
    simp [E, -List.get_eq_getElem, hi]

/-!
## D. Uniqueness on a tree
-/

/-- The inside endpoint of a line carries the sum of external momenta
attached to the chosen side. -/
lemma Flow.value (h : Flow w p k q) (hp : p ∈ r.select ℓ w)
    {i : Fin w.length} {S : Finset (Fin n)} (hs : crossing w p S = {i}) :
    q i = ∑ j ∈ external w p S, k j := by
  rw [single hp h.flip h.conserved hs]
  exact sum_congr rfl fun j hj => h.boundary j (mem_external.mp hj).1

/-- External momenta determine the entire assignment, including both
orientations of every internal line. -/
lemma unique (hp : p ∈ r.select 0 w) {q' : Fin w.length → G}
    (h : Flow w p k q) (h' : Flow w p k q') : q = q' := by
  funext i
  by_cases ha : (w.get i).site = none
  · rw [h.boundary i ha, h'.boundary i ha]
  by_cases hb : (w.get (p i)).site = none
  · have e := (h.boundary (p i) hb).trans (h'.boundary (p i) hb).symm
    rwa [h.flip, h'.flip, neg_inj] at e
  obtain ⟨S, hs⟩ := cut hp ha hb
  rw [h.value hp hs, h'.value hp hs]

/-- A connected tree has precisely one momentum routing for conserved data. -/
lemma existsUnique (hp : p ∈ r.select 0 w)
    (hk : ∑ j : Fin w.length with (w.get j).site = none, k j = 0) :
    ∃! q, Flow w p k q := by
  obtain ⟨q, h⟩ := exists_flow hp hk
  exact ⟨q, h, fun _ h' => unique hp h' h⟩

/-- The finite search used by the connectivity test also finds the side
of a tree line containing i. -/
def findSide (w : Word α n) (p : Partners w) (i : Fin w.length) :=
  ((List.finRange n).sublists.find? fun l =>
    decide (crossing w p l.toFinset = {i})).getD [] |>.toFinset

lemma crossing_findSide (hp : p ∈ r.select 0 w) {i : Fin w.length}
    (ha : (w.get i).site ≠ none) (hb : (w.get (p i)).site ≠ none) :
    crossing w p (findSide w p i) = {i} := by
  obtain ⟨S, hs⟩ := cut hp ha hb
  unfold findSide
  cases h : List.find? _ _ with
  | some l =>
    have e := List.find?_some h
    exact of_decide_eq_true e
  | none =>
    let l := (List.finRange n).filter (fun v => decide (v ∈ S))
    have e : l.toFinset = S := by ext; simp [l]
    exact (List.find?_eq_none.mp h l (List.mem_sublists.mpr List.filter_sublist)
      (by simp [e, hs])).elim

/-- Evaluate one slot from the external data by enumerating vertex subsets.
Use on a selected tree with conserved external data. -/
def route (w : Word α n) (p : Partners w) (k : Fin w.length → G) (i : Fin w.length) :=
  if (w.get i).site = none then k i
  else if (w.get (p i)).site = none then -k (p i)
  else ∑ j ∈ external w p (findSide w p i), k j

lemma Flow.eq_route (h : Flow w p k q) (hp : p ∈ r.select 0 w) : q = route w p k := by
  funext i
  unfold route
  split
  · exact h.boundary i ‹_›
  · rename_i ha
    split
    · rename_i hb
      rw [← h.boundary _ hb, h.flip, neg_neg]
    · exact h.value hp (crossing_findSide hp ha ‹_›)

/-- Routing by cuts is a solution exactly when the external sum vanishes. -/
lemma route_flow (hp : p ∈ r.select 0 w) :
    Flow w p k (route w p k) ↔ ∑ j : Fin w.length with (w.get j).site = none, k j = 0 := by
  constructor
  · intro h
    rw [← total hp h.flip h.conserved]
    exact sum_congr rfl fun i hi => (h.boundary i (mem_filter.mp hi).2).symm
  · intro hk
    obtain ⟨_, h⟩ := exists_flow hp hk
    rwa [← h.eq_route hp]

end QFT.Wick.TreeRouting
