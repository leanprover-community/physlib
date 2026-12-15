/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Interaction
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Conserved quantities across cuts of Wick pairings

## i. Overview

Assign an element of an additive commutative group to each slot. Opposite
ends of a line carry opposite values. We measure a crossing line at its
endpoint inside the chosen vertices and an external leg at its observable.
With these conventions the two totals agree when every vertex conserves
the assigned quantity. The result applies to vector momenta and charges.

## ii. Key results

- `net` cancels all lines internal to a set of slots, including self-contractions.
- `balance` relates a cut of interaction vertices to the attached external legs.
- `single` fixes the value on the unique crossing line.

## iii. Table of contents

- A. Slot and vertex cuts
- B. Conservation and a single crossing

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2), Sec. 2.3 and
  Eqs. (96)–(100). [ref: chen2017]
-/

open Finset
@[expose] public section
namespace QFT.Wick.CutFlow

variable {α : Type} {n ℓ : ℕ} {G : Type*} [AddCommGroup G]
    {w : Word α n} {p : Partners w} {r : PairingRule α} {q : Fin w.length → G}

/-!
## A. Slot and vertex cuts
-/

/-- A compatibility test that pairs opposite charges enforces the line rule
for every selected contraction. -/
lemma charges (hp : p ∈ r.select ℓ w) (charge : α → G)
    (hr : ∀ a b, r.contracts a b = true → charge b = -charge a) (i : Fin w.length) :
    charge (w.get (p i)).field = -charge (w.get i).field := by
  have h := (PairingRule.mem_select.mp hp).1.2.2 i
  simp only [PairingRule.allowed, Bool.and_eq_true] at h
  exact hr _ _ h.2

/-- The two ends of each paired line inside T cancel. -/
lemma cancel (hp : p ∈ r.select ℓ w) (hq : ∀ i, q (p i) = -q i)
    (T : Finset (Fin w.length)) :
    ∑ i ∈ T with p i ∈ T, q i = 0 := by
  obtain ⟨inv, fix, _⟩ := (PairingRule.mem_select.mp hp).1
  apply sum_involution (fun i _ => p i)
  · intro i _
    rw [hq, add_neg_cancel]
  · exact fun i _ _ => fix i
  · intro i hi
    obtain ⟨a, b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨b, by rw [inv i]; exact a⟩
  · exact fun i _ => inv i

/-- For any slot set only lines leaving the set contribute to its net value. -/
lemma net (hp : p ∈ r.select ℓ w) (hq : ∀ i, q (p i) = -q i)
    (T : Finset (Fin w.length)) :
    ∑ i ∈ T, q i = ∑ i ∈ T with p i ∉ T, q i := by
  rw [← sum_filter_add_sum_filter_not T (fun i => p i ∈ T) q, cancel hp hq, zero_add]

/-- Slots at the vertices on the chosen side. -/
def side (w : Word α n) (S : Finset (Fin n)) : Finset (Fin w.length) :=
  univ.filter fun i => ∃ v ∈ S, (w.get i).site = some v

/-- Inside endpoints of bulk lines crossing to another vertex outside S. -/
def crossing (w : Word α n) (p : Partners w) (S : Finset (Fin n)) :=
  ((side w S).filter fun i => p i ∉ side w S).filter fun i => (w.get (p i)).site ≠ none

/-- External observable slots whose partner belongs to S. -/
def external (w : Word α n) (p : Partners w) (S : Finset (Fin n)) :=
  univ.filter fun i => (w.get i).site = none ∧ p i ∈ side w S

variable {S : Finset (Fin n)} {i : Fin w.length}

@[simp] lemma mem_side : i ∈ side w S ↔ ∃ v ∈ S, (w.get i).site = some v := by
  simp only [side, mem_filter, mem_univ, true_and]

lemma mem_crossing : i ∈ crossing w p S ↔
    i ∈ side w S ∧ p i ∉ side w S ∧ (w.get (p i)).site ≠ none := by
  simp only [crossing, mem_filter, and_assoc]

lemma mem_external : i ∈ external w p S ↔ (w.get i).site = none ∧ p i ∈ side w S := by
  simp only [external, mem_filter, mem_univ, true_and]

/-!
## B. Conservation and a single crossing
-/

/-- The signed slot sum vanishes separately at every interaction vertex. -/
def Conserved (w : Word α n) (q : Fin w.length → G) : Prop :=
  ∀ v : Fin n, ∑ i : Fin w.length with (w.get i).site = some v, q i = 0

lemma Conserved.sum_side (hv : Conserved w q) (S : Finset (Fin n)) :
    ∑ i ∈ side w S, q i = 0 := by
  calc
    _ = ∑ v ∈ S, ∑ i : Fin w.length with (w.get i).site = some v, q i := by
      simp only [side, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      cases h : (w.get i).site <;> simp [sum_ite_eq]
    _ = 0 := sum_eq_zero fun v _ => hv v

/-- Vertex conservation determines the net flow on the crossing bulk lines. -/
lemma balance (hp : p ∈ r.select ℓ w) (hq : ∀ i, q (p i) = -q i)
    (hv : Conserved w q) (S : Finset (Fin n)) :
    ∑ i ∈ crossing w p S, q i = ∑ j ∈ external w p S, q j := by
  let T := (side w S).filter fun i => p i ∉ side w S
  have inv := (PairingRule.mem_select.mp hp).1.1
  have e : ∑ i ∈ T with ¬ (w.get (p i)).site ≠ none, q i =
      -∑ j ∈ external w p S, q j := by
    rw [← sum_neg_distrib]
    apply sum_bij' (fun i _ => p i) (fun j _ => p j)
    · intro i hi
      obtain ⟨ht, he⟩ := mem_filter.mp hi
      exact mem_external.mpr ⟨not_not.mp he, by rw [inv i]; exact (mem_filter.mp ht).1⟩
    · intro j hj
      obtain ⟨he, hs⟩ := mem_external.mp hj
      simp only [mem_filter, T, inv j, hs, he, mem_side]
      simp
    · exact fun i _ => inv i
    · exact fun j _ => inv j
    · exact fun i _ => by rw [hq, neg_neg]
  have h := hv.sum_side S
  rw [net hp hq] at h
  change ∑ i ∈ T, q i = 0 at h
  rw [← sum_filter_add_sum_filter_not T (fun i => (w.get (p i)).site ≠ none) q, e,
    ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

/-- A unique crossing line carries the total external value on this side. -/
lemma single (hp : p ∈ r.select ℓ w) (hq : ∀ i, q (p i) = -q i)
    (hv : Conserved w q) (hi : crossing w p S = {i}) :
    q i = ∑ j ∈ external w p S, q j := by
  simpa only [hi, sum_singleton] using balance hp hq hv S

/-- External data determine the crossing value uniquely. -/
lemma single_unique {q' : Fin w.length → G} (hp : p ∈ r.select ℓ w)
    (hq : ∀ i, q (p i) = -q i) (hv : Conserved w q)
    (hq' : ∀ i, q' (p i) = -q' i) (hv' : Conserved w q')
    (hi : crossing w p S = {i}) (he : ∀ j ∈ external w p S, q j = q' j) :
    q i = q' i := by
  rw [single hp hq hv hi, single hp hq' hv' hi]
  exact sum_congr rfl he

/-- Summing over all vertices gives the conservation law at the observables. -/
lemma total (hp : p ∈ r.select ℓ w) (hq : ∀ i, q (p i) = -q i) (hv : Conserved w q) :
    ∑ i : Fin w.length with (w.get i).site = none, q i = 0 := by
  have hs : side w univ = univ.filter (fun i => (w.get i).site ≠ none) := by
    ext i
    rw [mem_side, mem_filter]
    cases (w.get i).site <;> simp
  have h := hv.sum_side univ
  rw [hs] at h
  have e := cancel hp hq univ
  simp only [mem_univ, filter_true] at e
  rw [← sum_filter_add_sum_filter_not univ (fun i => (w.get i).site = none) q,
    h, add_zero] at e
  exact e

end QFT.Wick.CutFlow
