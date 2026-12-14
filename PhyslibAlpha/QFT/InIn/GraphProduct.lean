/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Kernel
public import PhyslibAlpha.QFT.Wick.Interaction
public import PhyslibAlpha.QFT.Wick.LineProduct

/-!
# Contour products in Wick word order

Evaluate graph weights directly on paired positions of the Wick word.

## i. Overview

The later position of an allowed pair always belongs to an interaction vertex.
Thus each line gives one edge in word order. A kernel whose value on each such
edge is independent of its edge index can be multiplied directly over the lines.

## ii. Key results

- `Wick.PairingRule.partner_site_ne_none` locates the interaction endpoint.
- `InIn.Kernel.product_graph` transfers the graph product to the Wick word.

## iii. Table of contents

- A. Position of the interaction endpoint
- B. Kernel product over paired slots

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT

variable {α : Type} {n : ℕ}

/-!
## A. Position of the interaction endpoint
-/

namespace Wick

variable {ext : List α} {V : Fin n → List α}

/-- External slots form the initial segment of the ordered word. -/
lemma word_site_eq_none (i : Fin (word ext V).length) :
    ((word ext V).get i).site = none ↔ i.val < ext.length := by
  rw [List.get_eq_getElem]
  unfold word
  by_cases h : i.val < ext.length
  · rw [List.getElem_append_left (by simpa using h), List.getElem_map]
    exact iff_of_true rfl h
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    refine iff_of_false ?_ h
    have hv : ∀ s ∈ (List.finRange n).flatMap (fun v => (V v).map (Slot.mk (some v))),
        s.site ≠ none := by
      intro s hs
      obtain ⟨v, _, hmem⟩ := List.mem_flatMap.mp hs
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem
      exact Option.some_ne_none _
    exact hv _ (List.getElem_mem _)

/-- The later slot of each allowed line lies on a vertex, even for a self-contraction. -/
lemma PairingRule.partner_site_ne_none {r : PairingRule α} {p : Partners (word ext V)}
    (hp : p ∈ pairings (r.allowed (word ext V))) :
    ∀ i ∈ lines (word ext V) p, ((word ext V).get (p i)).site ≠ none := by
  intro i hi hj
  have hlt : i < p i := (mem_lines _).mp hi
  have hx := (word_site_eq_none i).mpr (lt_trans hlt (word_site_eq_none _ |>.mp hj))
  have ha := (mem_pairings.mp hp).2.2 i
  rw [allowed, hx, hj] at ha
  simp at ha

end Wick

/-!
## B. Kernel product over paired slots
-/

namespace InIn.Kernel

open Wick

private lemma mapIdx_edges {k : ℕ} (l : List (Fin k)) (edge : Fin k → Option (Edge α n))
    (weight : ℕ → Edge α n → ℂ) (f : Fin k → ℂ)
    (h : ∀ i ∈ l, ∃ e, edge i = some e ∧ ∀ j, weight j e = f i) :
    (l.filterMap edge).mapIdx weight = l.map f := by
  induction l generalizing weight with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨e, he, hw⟩ := h i List.mem_cons_self
    rw [List.filterMap_cons, he, List.map_cons]
    simp only [List.mapIdx_cons, hw]
    congr 1
    apply ih
    intro a ha
    obtain ⟨b, hb, hw'⟩ := h a (List.mem_cons_of_mem i ha)
    exact ⟨b, hb, fun j => hw' (j + 1)⟩

/-- On the lines of a fixed contraction, replace each indexed edge weight by its
value on the original pair of slots. -/
lemma product_graph (K : Kernel α n) (odd : α → Bool) (b : Fin n → Branch) (t : Fin n → ℝ)
    {w : Word α n} {p : Partners w} (F : Fin w.length → Fin w.length → ℂ)
    (h : ∀ i ∈ lines w p, ∀ v, (w.get (p i)).site = some v → ∀ j,
      K.edge odd (graph w p) b t j (match (w.get i).site with
        | none => .boundary i.val v (w.get i).field (w.get (p i)).field
        | some u => .bulk u v (w.get i).field (w.get (p i)).field) = F i (p i))
    (hs : ∀ i ∈ lines w p, (w.get (p i)).site ≠ none) :
    K.product odd (graph w p) b t = ((lines w p).map fun i => F i (p i)).prod := by
  unfold product
  apply congrArg List.prod
  apply mapIdx_edges
  intro i hi
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hs i hi)
  refine ⟨_, ?_, h i hi v hv⟩
  cases hx : (w.get i).site <;> simp only [hx, hv]

end InIn.Kernel
end QFT
