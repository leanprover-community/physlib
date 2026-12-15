/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Interaction
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Species counts across a Wick cut

## i. Overview

Select a set of fields closed under contraction, for example both charges
of a complex scalar, and any set of sites. A selected line wholly inside
uses two slots. A crossing uses one. This also counts repeated lines and
self-contractions, regardless of loop order. Boolean predicates make the
counts on the input word computable before enumerating pairings.

## ii. Key results

- `count_eq` and `cut_parity` constrain the number of crossing lines.
- `select_eq_nil_of_odd` eliminates an odd total species count.
- `endpoint_bound` compares demand with available partners, including
  site restrictions and rules that mix species.

## iii. Table of contents

- A. Counting slots and endpoints
- B. Cuts for a conserved set of fields
- C. Selection before enumeration

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/abs/1703.10166), Sec. 2.3.
  [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick.CutParity

variable {α : Type} {n ℓ : ℕ} {w : Word α n} {p : Partners w} {r : PairingRule α}

/-!
## A. Counting slots and endpoints
-/

/-- A set of sites includes the external insertions when it contains `none`. -/
abbrev Side (n : ℕ) := Option (Fin n) → Bool

/-- Choose local vertices only. External lines to these vertices cross the cut. -/
def vertices (s : Fin n → Bool) : Side n := fun i => i.elim false s

/-- Count fields of a chosen species on one side of the cut. -/
def ports (w : Word α n) (species : α → Bool) (side : Side n) : ℕ :=
  w.countP fun x => species x.field && side x.site

/-- Compute the count from the monomials without constructing any pairing. -/
lemma ports_vertices (e : List α) (V : Fin n → List α) (species : α → Bool)
    (s : Fin n → Bool) :
    ports (word e V) species (vertices s) =
      ((List.finRange n).map fun i => if s i then (V i).countP species else 0).sum := by
  simp only [ports, word, List.countP_append, List.countP_map, List.countP_flatMap,
    Function.comp_def, vertices, Option.elim_none, Bool.and_false]
  rw [List.countP_eq_zero.mpr (by simp), zero_add]
  congr 1
  apply List.map_congr_left
  intro i _
  cases h : s i <;> simp [h]

private lemma count_ends (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i)
    (m : Slot α n → Bool) :
    w.countP m = (lines w p).countP (fun i => m (w.get i)) +
      (lines w p).countP (fun i => m (w.get (p i))) := by
  have h := (((lines_append_partners_perm hi hf).map w.get).countP_eq m)
  rw [← List.ofFn_eq_map, List.ofFn_get, List.map_append, List.countP_append,
    List.countP_map, List.countP_map, List.countP_map] at h
  exact h.symm

/-- Count lines leaving an arbitrary set of slots. This includes a line
that changes species at fixed site if just one of its labels was selected. -/
def leaving (w : Word α n) (p : Partners w) (m : Slot α n → Bool) : ℕ :=
  (lines w p).countP fun i => m (w.get i) != m (w.get (p i))

/-- The exact endpoint count uses only a full pairing, even for a disconnected word. -/
lemma marked_count_eq (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i)
    (m : Slot α n → Bool) :
    w.countP m =
      2 * (lines w p).countP (fun i => m (w.get i) && m (w.get (p i))) + leaving w p m := by
  unfold leaving
  rw [count_ends hi hf]
  induction lines w p with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons]
    cases m (w.get i) <;> cases m (w.get (p i)) <;> simp [-List.get_eq_getElem] <;> omega

/-- Parity for any slot predicate, without a species-closure condition. -/
lemma leaving_parity (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i)
    (m : Slot α n → Bool) : leaving w p m % 2 = w.countP m % 2 := by
  rw [marked_count_eq hi hf]
  omega

/-!
## B. Cuts for a conserved set of fields
-/

/-- An allowed pair lies entirely inside or entirely outside the species set. -/
def Preserves (r : PairingRule α) (species : α → Bool) : Prop :=
  ∀ x y, r.contracts x y = true → species x = species y

/-- Number of selected lines with both ends on the chosen side. -/
def inside (w : Word α n) (p : Partners w) (species : α → Bool) (side : Side n) : ℕ :=
  (lines w p).countP fun i =>
    species (w.get i).field && side (w.get i).site && side (w.get (p i)).site

/-- Number of selected lines with ends on opposite sides. -/
def crossings (w : Word α n) (p : Partners w) (species : α → Bool) (side : Side n) : ℕ :=
  (lines w p).countP fun i =>
    species (w.get i).field && (side (w.get i).site != side (w.get (p i)).site)

variable {species : α → Bool}

/-- The count includes a self-contraction twice, with no contribution to the cut. -/
lemma count_eq (hp : p ∈ r.select ℓ w) (hs : Preserves r species) (side : Side n) :
    ports w species side = 2 * inside w p species side + crossings w p species side := by
  obtain ⟨⟨hi, hf, ha⟩, _⟩ := PairingRule.mem_select.mp hp
  unfold ports inside crossings
  rw [marked_count_eq hi hf]
  unfold leaving
  congr 2
  · congr 1
    funext i
    have h := hs _ _ (Bool.and_eq_true_iff.mp (ha i)).2
    rw [← h]
    cases species (w.get i).field <;> simp
  funext i
  have h := hs _ _ (Bool.and_eq_true_iff.mp (ha i)).2
  simp only [← h]
  cases species (w.get i).field <;> simp

/-- The crossing multiplicity has a parity fixed by the word alone. -/
lemma cut_parity (hp : p ∈ r.select ℓ w) (hs : Preserves r species) (side : Side n) :
    crossings w p species side % 2 = ports w species side % 2 := by
  rw [count_eq hp hs side]
  omega

/-- A candidate multiplicity must fit both sides and have the right parity. -/
def feasible (w : Word α n) (species : α → Bool) (side : Side n) (k : ℕ) : Bool :=
  decide (k ≤ ports w species side ∧ k ≤ ports w species (fun i => !side i) ∧
    k % 2 = ports w species side % 2)

lemma feasible_of_mem (hp : p ∈ r.select ℓ w) (hs : Preserves r species) (side : Side n) :
    feasible w species side (crossings w p species side) = true := by
  have he : crossings w p species (fun i => !side i) = crossings w p species side := by
    unfold crossings
    apply List.countP_congr
    intro i _
    simp
  apply decide_eq_true
  refine ⟨?_, ?_, cut_parity hp hs side⟩
  · rw [count_eq hp hs side]
    omega
  rw [count_eq hp hs (fun i => !side i), he]
  omega

/-- Eliminate a whole channel even if the uncut word has other contractions. -/
lemma exclude_cut (r : PairingRule α) (ℓ : ℕ) (hs : Preserves r species)
    {side : Side n} {k : ℕ} (h : feasible w species side k = false) :
    (r.select ℓ w).filter (fun q => crossings w q species side == k) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  have he := feasible_of_mem hq hs side
  exact fun hk => by rw [beq_iff_eq.mp hk, h] at he; contradiction

/-!
## C. Selection before enumeration
-/

/-- An odd total number of slots in a closed species set precludes any pairing. -/
lemma select_eq_nil_of_odd (r : PairingRule α) (ℓ : ℕ) (hs : Preserves r species)
    (h : w.countP (fun x => species x.field) % 2 = 1) :
    r.select ℓ w = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  have e := cut_parity hq hs (fun _ => true)
  simp [crossings, ports, h] at e

/-- If every allowed partner of a marked slot is in a designated supply,
the supply contains at least as many slots as the demand. -/
lemma endpoint_bound (hp : p ∈ r.select ℓ w) (demand supply : Slot α n → Bool)
    (h : ∀ i j, r.allowed w i j = true → demand (w.get i) = true →
      supply (w.get j) = true) :
    w.countP demand ≤ w.countP supply := by
  obtain ⟨⟨hi, hf, ha⟩, _⟩ := PairingRule.mem_select.mp hp
  rw [count_ends hi hf demand, count_ends hi hf supply]
  induction lines w p with
  | nil => simp
  | cons i l ih =>
    have h₁ := h i (p i) (ha i)
    have h₂ := h (p i) _ (ha (p i))
    rw [hi i] at h₂
    simp only [List.countP_cons]
    split_ifs <;> first | omega | solve_by_elim

/-- The bound can reject a word independently of loop order. -/
lemma select_eq_nil_of_shortage (r : PairingRule α) (ℓ : ℕ)
    (demand supply : Slot α n → Bool)
    (h : ∀ i j, r.allowed w i j = true → demand (w.get i) = true →
      supply (w.get j) = true)
    (hlt : w.countP supply < w.countP demand) : r.select ℓ w = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  exact Nat.not_lt_of_ge (endpoint_bound hq demand supply h) hlt

/-- Every selected external field must attach to a distinct vertex slot
of the same species set. Self-contractions at the vertices may be allowed. -/
lemma external_le_vertices {e : List α} {V : Fin n → List α}
    {q : Partners (word e V)} (hq : q ∈ r.select ℓ (word e V)) (hs : Preserves r species) :
    e.countP species ≤ ((List.finRange n).map fun i => (V i).countP species).sum := by
  have bound := endpoint_bound hq (fun x => species x.field && x.site.isNone)
    (fun x => species x.field && x.site.isSome) (by
      intro i j h hd
      obtain ⟨hsite, hpair⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hsp, hnone⟩ := Bool.and_eq_true_iff.mp hd
      refine Bool.and_eq_true_iff.mpr ⟨(hs _ _ hpair).symm.trans hsp, ?_⟩
      cases hx : ((word e V).get i).site <;> cases hy : ((word e V).get j).site <;>
        simp [-List.get_eq_getElem, hx, hy] at hnone hsite ⊢)
  simpa [word, List.countP_flatMap, Function.comp_def] using bound

/-- The field label at a fixed site belongs to that site's monomial. -/
lemma field_mem {e : List α} {V : Fin n → List α} {i : Fin (word e V).length}
    {a : Fin n} (h : ((word e V).get i).site = some a) : ((word e V).get i).field ∈ V a := by
  have hm := List.get_mem (word e V) i
  generalize (word e V).get i = x at *
  rcases List.mem_append.mp hm with he | hv
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    contradiction
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hv
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  cases h
  exact hf

/-- An internal edge witnesses a compatible pair in the two monomials.
This tests candidate edges before the remaining slots are paired. -/
lemma internal_endpoints {e : List α} {V : Fin n → List α}
    {q : Partners (word e V)} (hq : q ∈ r.select ℓ (word e V)) {a b : Fin n}
    (hab : (a, b) ∈ internal (word e V) q) :
    ∃ f ∈ V a, ∃ g ∈ V b, r.contracts f g = true ∧ r.contracts g f = true := by
  obtain ⟨⟨hi, _, ha⟩, _⟩ := PairingRule.mem_select.mp hq
  obtain ⟨i, _, he⟩ := List.mem_filterMap.mp hab
  have h₁ := (Bool.and_eq_true_iff.mp (ha i)).2
  have h₂ := (Bool.and_eq_true_iff.mp (ha (q i))).2
  rw [hi i] at h₂
  cases hx : ((word e V).get i).site <;> cases hy : ((word e V).get (q i)).site <;>
    simp [-List.get_eq_getElem, hx, hy] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, field_mem hx, _, field_mem hy, h₁, h₂⟩

end QFT.Wick.CutParity
