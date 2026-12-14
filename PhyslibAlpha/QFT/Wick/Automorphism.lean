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
- `card_image_stabilizer` removes the multiplicity from an action with a kernel.
- `PairingRule.slotSymmetries_mem_select` transports connected contractions across vertices.
- `PairingRule.sum_automorphism_weights` divides each representative by its stabilizer order.

## iii. Table of contents

- A. The permutation group of a Wick word
- B. Transporting lines and vertex cuts
- C. Automorphism factors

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
## B. Transporting lines and vertex cuts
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
## C. Automorphism factors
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
  Fintype.card_of_subtype _ (fun e => by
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
