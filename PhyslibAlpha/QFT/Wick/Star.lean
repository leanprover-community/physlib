/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Graph
public import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Contact trees with identical fields at each site

Count all labelled contractions of a single normal-ordered interaction.

## i. Overview

For one normal-ordered vertex, each external slot must pair with a vertex slot.
A permutation specifies all these choices. Forgetting the vertex slot labels
leaves the same graph in external index order.

## ii. Key results

- `graphs_star` gives the full graph list at arbitrary valence.

## iii. Table of contents

- A. The two blocks of positions
- B. A permutation for each tree
- C. Multiplicity of the contact graph

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick

variable {α : Type}

/-- The contact graph from external fields `f` to vertex fields `g`, in external index order. -/
def star (m : ℕ) (f g : α) : Graph α 1 :=
  (List.range m).map fun i => Edge.boundary i 0 f g

/-!
## A. The two blocks of positions
-/

namespace Star

/-- The external block followed by the local fields. -/
private abbrev slots (m : ℕ) (f g : α) : Word α 1 :=
  List.replicate m ⟨none, f⟩ ++ List.replicate m ⟨some 0, g⟩

variable {m : ℕ} (f g : α)

/-- Identify the disjoint union of both blocks with positions in the word. -/
private def pos (m : ℕ) (f g : α) : Fin m ⊕ Fin m ≃ Fin (slots m f g).length :=
  finSumFinEquiv.trans (finCongr (by simp [slots]))

/-- Position of external insertion `i`. -/
private def leg (i : Fin m) := pos m f g (.inl i)

/-- Position of local field `i`. -/
private def port (i : Fin m) := pos m f g (.inr i)

private lemma leg_val (i : Fin m) : (leg f g i).val = i.val := rfl
private lemma port_val (i : Fin m) : (port f g i).val = m + i.val := rfl

private lemma leg_lt_port (i j : Fin m) : leg f g i < port f g j := by
  rw [Fin.lt_def, leg_val, port_val]
  omega

private lemma get_leg (i : Fin m) : (slots m f g).get (leg f g i) = ⟨none, f⟩ := by
  rw [List.get_eq_getElem]
  unfold slots
  rw [List.getElem_append_left (by simp [leg_val])]
  exact List.getElem_replicate _

private lemma get_port (i : Fin m) : (slots m f g).get (port f g i) = ⟨some 0, g⟩ := by
  rw [List.get_eq_getElem]
  unfold slots
  rw [List.getElem_append_right (by simp [port_val]), List.getElem_replicate]

private lemma split_pos (x : Fin (slots m f g).length) :
    (∃ i : Fin m, x = leg f g i) ∨ (∃ j : Fin m, x = port f g j) := by
  obtain ⟨i | j, rfl⟩ := (pos m f g).surjective x
  · exact .inl ⟨i, rfl⟩
  · exact .inr ⟨j, rfl⟩

private lemma finRange_slots (m : ℕ) :
    List.finRange (slots m f g).length =
      (List.finRange m).map (leg f g) ++ (List.finRange m).map (port f g) := by
  apply List.ext_getElem (by simp [slots])
  intro i hi hj
  apply Fin.ext
  by_cases h : i < m
  · rw [List.getElem_append_left (by simpa using h)]
    simp [leg_val]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp [port_val, Nat.add_sub_of_le (Nat.le_of_not_gt h)]

/-!
## B. A permutation for each tree
-/

/-- Pair each external slot with its image under the permutation and each port with its preimage. -/
private def pairing (σ : Equiv.Perm (Fin m)) : Partners (slots m f g) :=
  fun x => Sum.elim (port f g ∘ σ) (leg f g ∘ σ.symm) ((pos m f g).symm x)

variable (σ : Equiv.Perm (Fin m))

private lemma pairing_leg (i : Fin m) : pairing f g σ (leg f g i) = port f g (σ i) := by
  simp [pairing, leg]

private lemma pairing_port (i : Fin m) : pairing f g σ (port f g i) = leg f g (σ.symm i) := by
  simp [pairing, port]

private lemma lines_pairing :
    lines (slots m f g) (pairing f g σ) = (List.finRange m).map (leg f g) := by
  have h (i j : Fin m) : ¬ port f g i < leg f g j := (leg_lt_port f g j i).not_gt
  simp [lines, finRange_slots, List.filter_map, Function.comp_def, pairing_leg, pairing_port,
    leg_lt_port, h]

variable {ok : α → α → Bool}

private lemma mem_pairing (hfg : ok f g = true) (hgf : ok g f = true) :
    pairing f g σ ∈ trees ok (slots m f g) := by
  have hi : internal (slots m f g) (pairing f g σ) = [] := by
    rw [internal, lines_pairing, List.filterMap_map, List.filterMap_eq_nil_iff]
    intro i _
    simp [-List.get_eq_getElem, get_leg]
  rw [mem_trees, hi]
  refine ⟨?_, rfl, by decide⟩
  simp only [Function.Involutive, ← forall_and]
  intro x
  rcases split_pos f g x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [-List.get_eq_getElem, pairing_leg, pairing_port, (leg_lt_port f g i (σ i)).ne',
      compatible, get_leg, get_port, hfg]
  · simp [-List.get_eq_getElem, pairing_port, pairing_leg, (leg_lt_port f g (σ.symm i) i).ne,
      compatible, get_port, get_leg, hgf]

private lemma pairing_injective : Function.Injective (pairing (m := m) f g) := by
  intro σ τ h
  ext i : 1
  have he := congrFun h (leg f g i)
  rw [pairing_leg, pairing_leg] at he
  exact Sum.inr.inj ((pos m f g).injective he)

private lemma exists_pairing {p : Partners (slots m f g)} (hp : p ∈ trees ok (slots m f g)) :
    ∃ σ, pairing f g σ = p := by
  obtain ⟨⟨hi, _, hc⟩, _⟩ := mem_trees.mp hp
  have hex (i : Fin m) : ∃ j : Fin m, p (leg f g i) = port f g j := by
    rcases split_pos f g (p (leg f g i)) with ⟨j, hj⟩ | hj
    · have h := hc (leg f g i)
      rw [hj, compatible, get_leg, get_leg] at h
      simp at h
    · exact hj
  choose u hg using hex
  have hinj : Function.Injective u := by
    intro i j h
    have he : leg f g i = leg f g j := hi.injective (by rw [hg, hg, h])
    exact Sum.inl.inj ((pos m f g).injective he)
  let τ := Equiv.ofBijective u (Finite.injective_iff_bijective.mp hinj)
  have hτ (i : Fin m) : p (leg f g i) = port f g (τ i) := hg i
  refine ⟨τ, ?_⟩
  funext x
  rcases split_pos f g x with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [pairing_leg, hτ]
  · rw [pairing_port]
    apply hi.injective
    rw [hτ, τ.apply_symm_apply, hi]

private lemma length_trees (m : ℕ) (hfg : ok f g = true) (hgf : ok g f = true) :
    (trees ok (slots m f g)).length = m.factorial := by
  classical
  let s := (trees ok (slots m f g)).toFinset
  let u : Equiv.Perm (Fin m) → s := fun τ =>
    ⟨pairing f g τ, List.mem_toFinset.mpr (mem_pairing f g τ hfg hgf)⟩
  have hg : Function.Bijective u := by
    refine ⟨fun _ _ he => pairing_injective f g (congrArg Subtype.val he), ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨τ, he⟩ := exists_pairing f g (List.mem_toFinset.mp hp)
    exact ⟨τ, Subtype.ext he⟩
  have he := Fintype.card_congr (Equiv.ofBijective u hg)
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_coe] at he
  exact (List.toFinset_card_of_nodup (trees_nodup ok _)).symm.trans he.symm

/-!
## C. Multiplicity of the contact graph
-/

private lemma graph_pairing : graph (slots m f g) (pairing f g σ) = star m f g := by
  have hr : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [star, ← hr, List.map_map, graph, lines_pairing, List.filterMap_map,
    List.filterMap_eq_map_iff_forall_eq_some]
  intro i _
  simp only [Function.comp_apply, pairing_leg, get_leg, get_port, leg_val]

end Star

open QFT.Wick.Star in
/-- For a single normal-ordered vertex, each permutation of the vertex slots
contributes one copy of the same ordered star. -/
lemma graphs_star (ok : α → α → Bool) (m : ℕ) (f g : α)
    (hfg : ok f g = true) (hgf : ok g f = true) :
    graphs ok (word (List.replicate m f) (fun _ : Fin 1 => List.replicate m g)) =
      List.replicate m.factorial (star m f g) := by
  have hw : word (List.replicate m f) (fun _ : Fin 1 => List.replicate m g) = slots m f g := by
    simp [word, slots, List.finRange_succ]
  rw [hw, List.eq_replicate_iff, length_graphs]
  refine ⟨length_trees f g m hfg hgf, ?_⟩
  intro u hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  obtain ⟨σ, rfl⟩ := exists_pairing f g hp
  exact graph_pairing f g σ

end QFT.Wick
