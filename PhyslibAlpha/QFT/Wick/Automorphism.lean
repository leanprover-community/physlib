/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Data.Fintype.Perm
public import PhyslibAlpha.QFT.Wick.Relabel

/-!
# Automorphisms of Wick contractions with named external legs

Construct the allowed relabellings from the fields and interaction types.

## i. Overview

A slot permutation fixes every external position and transports the fields at each
interaction vertex together to a vertex of the same type. The vertex type can encode
the coupling, the contour branch and other insertion data. A vertex permutation serves
as a witness, so exchanges of empty vertices leave the slot group unchanged.

## ii. Key results

- `slotSymmetries` gives the faithful group of allowed relabellings.
- `mem_slotPermutations` characterizes the enumeration by vertex and field.
- `card_image_stabilizer` removes the multiplicity from an action with a kernel.
- `PairingRule.slotSymmetries_mem_select` transports connected contractions across vertices.
- `PairingRule.sum_automorphism_weights` divides each representative by its stabilizer order.

## iii. Table of contents

- A. The permutation group of a Wick word
- B. Enumerating allowed relabellings
- C. Transporting lines and vertex cuts
- D. Automorphism factors

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

variable {α β : Type} {n : ℕ} (w : Word α n) (kind : Fin n → β)

/-!
## A. The permutation group of a Wick word
-/

/-- Permutations fixing named legs and transporting every vertex as a whole. -/
def slotSymmetries : Subgroup (Equiv.Perm (Fin w.length)) where
  carrier := {e | (∀ i, (w.get i).site = none → e i = i) ∧
    (∀ i, (w.get (e i)).field = (w.get i).field) ∧
    ∃ σ : Equiv.Perm (Fin n), (∀ v, kind (σ v) = kind v) ∧
      ∀ i, (w.get (e i)).site = (w.get i).site.map σ}
  one_mem' := by
    refine ⟨fun _ _ => rfl, fun _ => rfl, 1, fun _ => rfl, ?_⟩
    intro i
    simp
  mul_mem' := by
    rintro e f ⟨ee, ef, σ, sk, es⟩ ⟨fe, ff, τ, tk, fs⟩
    refine ⟨fun i hi => by rw [Equiv.Perm.mul_apply, fe i hi, ee i hi],
      fun i => (ef (f i)).trans (ff i), σ * τ, fun v => (sk (τ v)).trans (tk v), ?_⟩
    intro i
    rw [Equiv.Perm.mul_apply, es, fs, Option.map_map]
    rfl
  inv_mem' := by
    rintro e ⟨ee, ef, σ, sk, es⟩
    refine ⟨fun i hi => by apply e.injective; simp [ee i hi], ?_, σ⁻¹, ?_, ?_⟩
    · intro i
      simpa using (ef (e⁻¹ i)).symm
    · intro v
      simpa using (sk (σ⁻¹ v)).symm
    · intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [show e⁻¹ (e j) = j by simp, es]
      cases (w.get j).site <;> simp

lemma mem_slotSymmetries (e : Equiv.Perm (Fin w.length)) :
    e ∈ slotSymmetries w kind ↔ (∀ i, (w.get i).site = none → e i = i) ∧
    (∀ i, (w.get (e i)).field = (w.get i).field) ∧
    ∃ σ : Equiv.Perm (Fin n), (∀ v, kind (σ v) = kind v) ∧
      ∀ i, (w.get (e i)).site = (w.get i).site.map σ := Iff.rfl

instance [DecidableEq α] [DecidableEq β] :
    DecidablePred (· ∈ slotSymmetries w kind) := fun e =>
  decidable_of_iff _ (mem_slotSymmetries w kind e).symm

lemma slotSymmetries_faithful : Function.Injective (slotSymmetries w kind).subtype :=
  Subgroup.subtype_injective _

/-!
## B. Enumerating allowed relabellings
-/

open Equiv

/-- At each step send the first remaining index to an allowed target. Swapping that
target with the first index reduces the unused positions to the tail of the list. -/
def allowedPermutations {ι : Type} [DecidableEq ι] :
    List ι → (ι → ι → Bool) → List (Perm ι)
  | [], _ => [1]
  | i :: l, ok => ((i :: l).filter (ok i)).flatMap fun j =>
    (allowedPermutations l fun a b => ok a (swap i j b)).map fun e => swap i j * e

private lemma mem_allowedPermutations {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup)
    (ok : ι → ι → Bool) (e : Perm ι) :
    e ∈ allowedPermutations l ok ↔
      (∀ a, a ∉ l → e a = a) ∧ ∀ a ∈ l, ok a (e a) = true := by
  induction l generalizing ok e with
  | nil =>
    simp only [allowedPermutations, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      forall_const, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun h a => by rw [h]; rfl, fun h => Equiv.ext h⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    simp only [allowedPermutations, List.mem_flatMap, List.mem_filter, List.mem_map, ih hl]
    constructor
    · rintro ⟨j, ⟨hj, hij⟩, f, ⟨hf, h⟩, rfl⟩
      constructor
      · intro a ha
        have h₁ : a ≠ i := fun e => ha (e ▸ List.mem_cons_self)
        have h₂ : a ≠ j := fun e => ha (e.symm ▸ hj)
        rw [Perm.mul_apply, hf a (fun h => ha (List.mem_cons_of_mem _ h)),
          swap_apply_of_ne_of_ne h₁ h₂]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · rwa [Perm.mul_apply, hf _ hi, swap_apply_left]
        · exact h a ha
    · rintro ⟨hf, h⟩
      have hj : e i ∈ i :: l := by
        by_contra he
        exact he ((e.injective (hf _ he)).symm ▸ List.mem_cons_self)
      refine ⟨e i, ⟨hj, h i List.mem_cons_self⟩, swap i (e i) * e, ⟨?_, ?_⟩, ?_⟩
      · intro a ha
        by_cases he : a = i
        · subst a; simp
        have hx := hf a (by simp [he, ha])
        have hy : a ≠ e i := by rw [← hx]; exact e.injective.ne he
        rw [Perm.mul_apply, hx, swap_apply_of_ne_of_ne he hy]
      · intro a ha
        simpa using h a (List.mem_cons_of_mem i ha)
      · ext a
        simp

private lemma mem_full_assignments {m : ℕ} (ok : Fin m → Fin m → Bool)
    (e : Perm (Fin m)) :
    e ∈ allowedPermutations (List.finRange m) ok ↔ ∀ i, ok i (e i) = true := by
  simp [mem_allowedPermutations (List.nodup_finRange m)]

lemma allowedPermutations_nodup {ι : Type} [DecidableEq ι] {l : List ι}
    (hl : l.Nodup) (ok : ι → ι → Bool) : (allowedPermutations l ok).Nodup := by
  induction l generalizing ok with
  | nil => simp [allowedPermutations]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    rw [allowedPermutations, List.nodup_flatMap]
    refine ⟨fun j _ => (ih ht _).map (mul_right_injective _), ?_⟩
    apply (hl.filter (ok i)).pairwise_of_forall_ne
    intro j _ k _ h
    apply List.disjoint_left.mpr
    intro e he hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hf
    have eq := congrArg (fun f : Perm ι => f i) hab
    simp only [Perm.mul_apply, (mem_allowedPermutations ht _ _).mp ha |>.1 i hi,
      (mem_allowedPermutations ht _ _).mp hb |>.1 i hi, swap_apply_left] at eq
    exact h eq.symm

/-- Vertex relabellings determine a destination for each slot. Forgetting the permutation
of empty vertices before assigning fields prevents duplicate slot permutations. -/
def destinations [DecidableEq β] : List (Fin w.length → Option (Fin n)) :=
  ((allowedPermutations (List.finRange n) fun i j => decide (kind j = kind i)).map
    fun (σ : Perm (Fin n)) i => (w.get i).site.map σ).dedup

/-- Assign slots to their prescribed vertices, fixing named legs and matching field labels. -/
def assignSlots [DecidableEq α] (d : Fin w.length → Option (Fin n)) :=
  allowedPermutations (List.finRange w.length) fun i j =>
    decide (((w.get i).site = none → j = i) ∧ (w.get j).field = (w.get i).field ∧
      (w.get j).site = d i)

private lemma mem_assignSlots [DecidableEq α] (d : Fin w.length → Option (Fin n))
    (e : Perm (Fin w.length)) :
    e ∈ assignSlots w d ↔ ∀ i, ((w.get i).site = none → e i = i) ∧
      (w.get (e i)).field = (w.get i).field ∧ (w.get (e i)).site = d i := by
  simp only [assignSlots, mem_full_assignments, decide_eq_true_eq]

/-- Each permutation determines its destinations, so the lists can be joined
without a second duplicate check on permutations of the full word. -/
def slotPermutations [DecidableEq α] [DecidableEq β] : Finset (Perm (Fin w.length)) where
  val := (destinations w kind).flatMap (assignSlots w)
  nodup := by
    apply Multiset.coe_nodup.mpr
    rw [List.nodup_flatMap]
    refine ⟨fun d _ => allowedPermutations_nodup (List.nodup_finRange _) _, ?_⟩
    apply (List.nodup_dedup _).pairwise_of_forall_ne
    intro d _ f _ h
    apply List.disjoint_left.mpr
    intro e hd hf
    exact h (funext fun i => ((mem_assignSlots w d e).mp hd i).2.2.symm.trans
      ((mem_assignSlots w f e).mp hf i).2.2)

/-- The constructive enumeration gives exactly the faithful slot group. -/
lemma mem_slotPermutations [DecidableEq α] [DecidableEq β] (e : Perm (Fin w.length)) :
    e ∈ slotPermutations w kind ↔ e ∈ slotSymmetries w kind := by
  simp only [slotPermutations, Finset.mem_mk, Multiset.mem_coe, List.mem_flatMap,
    destinations, List.mem_dedup, List.mem_map, mem_full_assignments, mem_assignSlots,
    decide_eq_true_eq, mem_slotSymmetries]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, h⟩
    exact ⟨fun i => (h i).1, fun i => (h i).2.1, σ, hσ, fun i => (h i).2.2⟩
  · rintro ⟨h₁, h₂, σ, hσ, h₃⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, fun i => ⟨h₁ i, h₂ i, h₃ i⟩⟩

/-- Enumerate the allowed slot permutations directly for diagram sums and stabilizers. -/
instance (priority := high) [DecidableEq α] [DecidableEq β] :
    Fintype (slotSymmetries w kind) :=
  Fintype.subtype (slotPermutations w kind) (mem_slotPermutations w kind)

/-!
## C. Transporting lines and vertex cuts
-/

variable {w kind} {p q : Partners w} {r : PairingRule α} {ℓ : ℕ}

/-- Simultaneously transport both sites of a line and preserve its two field labels. -/
lemma PairingRule.allowed_slotSymmetries (r : PairingRule α) (e : slotSymmetries w kind)
    (i j : Fin w.length) : r.allowed w (e.val i) (e.val j) = r.allowed w i j := by
  obtain ⟨_, field, σ, _, site⟩ := e.property
  simp only [allowed, field, site, ne_eq, (Option.map_injective σ.injective).eq_iff,
    Option.isSome_map]

/-- Exchanges of entire identical vertices and local permutations of their fields
preserve the connected sector at fixed loop order, including self-contractions. -/
lemma PairingRule.slotSymmetries_mem_select (hp : p ∈ r.select ℓ w)
    (e : slotSymmetries w kind) :
    relabel (slotSymmetries w kind).subtype e p ∈ r.select ℓ w := by
  obtain ⟨σ, _, site⟩ := e.property.2.2
  exact permute_vertices_mem_select e.val σ site (allowed_slotSymmetries r e)
    (fun i => by simp [relabel]) hp

/-!
## D. Automorphism factors
-/

variable (kind) (p)

/-- The subgroup preserving the partner map under conjugation. -/
def automorphisms : Subgroup (slotSymmetries w kind) :=
  let := relabelAction (slotSymmetries w kind).subtype
  MulAction.stabilizer _ p

lemma mem_automorphisms (e : slotSymmetries w kind) :
    e ∈ automorphisms kind p ↔ ∀ i, e.val (p i) = p (e.val i) :=
  relabel_eq_self_iff (slotSymmetries w kind).subtype e p

instance : DecidablePred (· ∈ automorphisms kind p) := fun e =>
  decidable_of_iff _ (mem_automorphisms kind p e).symm

variable [DecidableEq α] [DecidableEq β]

/-- Order of the group of distinct slot permutations preserving the partner relation. -/
def automorphismFactor := symmetryFactor (slotSymmetries w kind).subtype p

lemma automorphismFactor_pos : 0 < automorphismFactor kind p :=
  symmetryFactor_pos _ _

lemma card_automorphisms :
    Fintype.card (automorphisms kind p) = automorphismFactor kind p :=
  Fintype.card_of_subtype (p := fun e => e ∈ automorphisms kind p)
    (Finset.univ.filter fun e => relabel (slotSymmetries w kind).subtype e p = p) (fun e => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl)

/-- Any presentation of the allowed permutations gives the same factor after
taking the image of the stabilizer, even when several group elements act identically. -/
lemma card_image_stabilizer {G : Type} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin w.length)) (hρ : ρ.range = slotSymmetries w kind) :
    ((Finset.univ.filter fun g => relabel ρ g p = p).image ρ).card =
      automorphismFactor kind p := by
  symm
  unfold automorphismFactor symmetryFactor
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    have h : e.val ∈ ρ.range := hρ.symm ▸ e.property
    obtain ⟨g, hg⟩ := h
    refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hg⟩
    unfold relabel
    rw [hg]
    exact (Finset.mem_filter.mp he).2
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    have h : ρ g ∈ slotSymmetries w kind := by rw [← hρ]; exact ⟨g, rfl⟩
    exact ⟨⟨ρ g, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩, rfl⟩

lemma card_diagram_mul_automorphismFactor :
    (diagram (slotSymmetries w kind).subtype p).card * automorphismFactor kind p =
      Fintype.card (slotSymmetries w kind) :=
  card_diagram_mul_symmetryFactor _ _

/-- A diagram's factor is independent of its choice of Wick labelling. -/
lemma automorphismFactor_eq_of_mem (hq : q ∈ diagram (slotSymmetries w kind).subtype p) :
    automorphismFactor kind q = automorphismFactor kind p :=
  symmetryFactor_eq_of_mem _ _ hq

/-- The normalized connected sum counts every diagram once with its automorphism divisor. -/
lemma PairingRule.sum_automorphism_weights {K : Type} [Field K] [CharZero K]
    (weight : Partners w → K)
    (hw : ∀ p ∈ r.select ℓ w, ∀ e, weight (relabel (slotSymmetries w kind).subtype e p) =
      weight p) :
    (∑ p ∈ (r.select ℓ w).toFinset, weight p) / (Fintype.card (slotSymmetries w kind) : K) =
      ∑ p ∈ diagramRepresentatives (slotSymmetries w kind).subtype (r.select ℓ w),
        weight p / automorphismFactor kind p :=
  Wick.sum_diagram_weights _ _ _ (fun _ hp => slotSymmetries_mem_select hp) hw

end QFT.Wick
