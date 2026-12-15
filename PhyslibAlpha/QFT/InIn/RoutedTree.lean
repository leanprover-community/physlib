/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Evaluation
public import PhyslibAlpha.QFT.Wick.TreeRouting

/-!
# Tree contractions with momenta fixed by the external legs

## i. Overview

The same kernel can be used for every labelling of the Wick word. Each
internal line receives its momentum at the first slot in word order.
Conserved quantities may include charges and vector momenta together.

## ii. Key results

- `forget` recovers the graph, with all repeated lines in order.
- `conserved` reduces the flow constraints to a sum over the external array.
- `product_eq` identifies any conserving assignment with cut routing.
- `integrand_const` recovers the original graded integrand.

## iii. Table of contents

- A. Ordered momenta
- B. Evaluation at fixed branches

## iv. References

- Chen, Wang and Xianyu, Schwinger-Keldysh Diagrammatics for Primordial
  Perturbations, Sec. 2.3. [ref: chen2017]
-/

open QFT.Wick QFT.Wick.TreeRouting
@[expose] public section
namespace QFT.InIn.RoutedTree

variable {α : Type} {n : ℕ} {G : Type*}

/-!
## A. Ordered momenta
-/

/-- Keep the momentum on the observable side of a boundary line. -/
def decorate (w : Word α n) (p : Partners w) (q : Fin w.length → G) :
    List (Edge α n × G) :=
  (lines w p).filterMap fun i =>
    let x := w.get i
    let y := w.get (p i)
    match x.site, y.site with
    | none, some v => some (.boundary i.val v x.field y.field, q i)
    | some v, some u => some (.bulk v u x.field y.field, q i)
    | some v, none => some (.boundary (p i).val v y.field x.field, q (p i))
    | none, none => none

lemma forget (w : Word α n) (p : Partners w) (q : Fin w.length → G) :
    (decorate w p q).map Prod.fst = graph w p := by
  unfold decorate graph
  rw [List.map_filterMap]
  congr 1
  funext i
  cases h : (w.get i).site <;> cases h' : (w.get (p i)).site <;> simp only [h, h'] <;> rfl

variable [AddCommGroup G]

lemma external_iff (ext : List α) (V : Fin n → List α)
    (i : Fin (word ext V).length) :
    ((word ext V).get i).site = none ↔ i.val < ext.length :=
  word_site_eq_none i

/-- Check conservation using only the external array, independently of
the number of vertices, the pairing and the values outside the array. -/
lemma conserved {ext : List α} {V : Fin n → List α} {r : PairingRule α}
    {p : Partners (word ext V)} (hp : p ∈ r.select 0 (word ext V)) {k : ℕ → G}
    (hk : ∑ i ∈ Finset.range ext.length, k i = 0) :
    Flow (word ext V) p (fun i => k i.val) (route (word ext V) p fun i => k i.val) := by
  apply (route_flow hp).mpr
  refine Eq.trans ?_ hk
  refine Finset.sum_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
  · exact fun i hi => Finset.mem_range.mpr ((external_iff ext V i).mp (Finset.mem_filter.mp hi).2)
  · intro j hj
    have h := Finset.mem_range.mp hj
    let i : Fin (word ext V).length := ⟨j, by
      simp only [word, List.length_append, List.length_map]
      omega⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (external_iff ext V i).mpr h⟩, rfl⟩

/-- Ordered line momenta. Only valid edge indices are used by `Kernel.product`. -/
def momenta (w : Word α n) (p : Partners w) (q : Fin w.length → G) (j : ℕ) :=
  ((decorate w p q)[j]?.map Prod.snd).getD 0

lemma momentum_at {w : Word α n} {p : Partners w} {q : Fin w.length → G}
    {j : ℕ} {e : Edge α n} {v : G} (h : (decorate w p q)[j]? = some (e,v)) :
    (graph w p)[j]? = some e ∧ momenta w p q j = v := by
  rw [← forget w p q, List.getElem?_map, h]
  simp [momenta, h]

/-!
## B. Evaluation at fixed branches
-/

noncomputable section

/-- Evaluate a graph using just the external momenta indexed by position.
For a selected tree, `TreeRouting.route_flow` gives conservation exactly
when those momenta sum to zero. -/
def product (w : Word α n) (p : Partners w) (k : ℕ → G)
    (K : (ℕ → G) → Kernel α n) (odd : α → Bool) (b : Fin n → Branch) (t : Fin n → ℝ) :=
  (K (momenta w p (route w p fun i => k i.val))).product odd (graph w p) b t

lemma product_eq {w : Word α n} {p : Partners w} {r : PairingRule α}
    {q : Fin w.length → G} {k : ℕ → G} (hp : p ∈ r.select 0 w)
    (hq : Flow w p (fun i => k i.val) q)
    (K : (ℕ → G) → Kernel α n) (odd : α → Bool) (b : Fin n → Branch) (t : Fin n → ℝ) :
    product w p k K odd b t = (K (momenta w p q)).product odd (graph w p) b t := by
  rw [hq.eq_route hp]
  rfl

/-- Route each labelling separately before summing with its statistics sign. -/
def integrand (E : Expansion α) (ext : List α) (V : Fin n → Vertex α)
    (k : ℕ → G) (K : (ℕ → G) → Kernel α n) (b : Fin n → Branch) (t : Fin n → ℝ) : ℂ :=
  let w := word ext fun v => (V v).fields
  (∏ v, (b v).phase * (V v).coefficient (b v) (t v)) *
    ((E.rule.select 0 w).attach.map fun p =>
      E.weight w p.val (PairingRule.mem_pairings_of_mem_select p.property) *
        product w p.val k K E.odd b t).sum

lemma integrand_const (E : Expansion α) (ext : List α) (V : Fin n → Vertex α)
    (k : ℕ → G) (K : Kernel α n) (b : Fin n → Branch) (t : Fin n → ℝ) :
    integrand E ext V k (fun _ => K) b t = E.integrand 0 ext V K b t := rfl

end
end QFT.InIn.RoutedTree
