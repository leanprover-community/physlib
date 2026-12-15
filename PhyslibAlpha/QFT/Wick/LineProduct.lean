/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Wick.Contractions
public import PhyslibAlpha.QFT.Wick.WickEquiv

/-!
# Products over the lines of a Wick contraction

Compare ordered slot pairs with Physlib's two-element contraction sets.

## i. Overview

Each line starts at its smaller slot. This orientation matters when the
two-point function depends on the order of its arguments.

## ii. Key results

- `prod_lines` evaluates a line product over native Wick contractions.
- `prod_lines_map` uses the field list in the order used by the Wick sign.

## iii. Table of contents

- A. Ordered endpoints
- B. Products over pairs

## iv. References

- Physlib, `WickContraction.fstFieldOfContract` and `WickContraction.sndFieldOfContract`.
-/

@[expose] public noncomputable section
namespace QFT.Wick

variable {α : Type} {n : ℕ} (w : Word α n) {ok : Fin w.length → Fin w.length → Bool}
    {p : Partners w} (hp : p ∈ pairings ok)

/-!
## A. Ordered endpoints
-/

/-- Each pair contributes its earlier endpoint to the list of lines. -/
lemma mem_lines {i : Fin w.length} : i ∈ lines w p ↔ i < p i := by
  simp [lines]

/-- In slot order the partner of the first field is the second field. -/
lemma partner_fstFieldOfContract (a : (toFullContraction hp).val) :
    p ((toFullContraction hp).fstFieldOfContract a) =
      (toFullContraction hp).sndFieldOfContract a := by
  have h (c : WickContraction w.length) (b : c.val) :
      c.toInvolution.val (c.fstFieldOfContract b) = c.sndFieldOfContract b := by
    simp [WickContraction.toInvolution]
  simpa only [toFullContraction_toInvolution] using h (toFullContraction hp) a

/-!
## B. Products over pairs
-/

variable {M : Type*} [CommMonoid M]

/-- Multiply one factor per pair, preserving the order of its endpoints. -/
lemma prod_lines (F : Fin w.length → Fin w.length → M) :
    ((lines w p).map (fun i => F i (p i))).prod =
      let c := toFullContraction hp
      ∏ a : c.val, F (c.fstFieldOfContract a) (c.sndFieldOfContract a) := by
  let c := toFullContraction hp
  have hn : (lines w p).Nodup := (List.nodup_finRange _).filter _
  rw [← List.prod_toFinset _ hn]
  symm
  refine Finset.prod_bij (fun a _ => c.fstFieldOfContract a) ?_ ?_ ?_ ?_
  · intro a _
    rw [List.mem_toFinset, mem_lines]
    rw [partner_fstFieldOfContract w hp a]
    exact c.fstFieldOfContract_lt_sndFieldOfContract a
  · intro a _ b _ hab
    apply Subtype.ext
    rw [c.finset_eq_fstFieldOfContract_sndFieldOfContract a,
      c.finset_eq_fstFieldOfContract_sndFieldOfContract b,
      ← partner_fstFieldOfContract w hp a, ← partner_fstFieldOfContract w hp b, hab]
  · intro i hi
    rw [List.mem_toFinset, mem_lines] at hi
    have hm : {i, p i} ∈ c.val := by
      have hc : c.toInvolution = ⟨p, (mem_pairings.mp hp).1⟩ :=
        Subtype.ext (toFullContraction_toInvolution hp)
      rw [← WickContraction.getDual?_eq_some_iff_mem, ← c.toInvolution_fromInvolution, hc]
      exact WickContraction.fromInvolution_getDual?_eq_some
        ⟨p, (mem_pairings.mp hp).1⟩ i (by simp [hi.ne'])
    let a : c.val := ⟨{i, p i}, hm⟩
    exact ⟨a, Finset.mem_univ _, c.eq_fstFieldOfContract_of_mem a i (p i)
      (by simp [a]) (by simp [a]) hi⟩
  · intro a _
    rw [partner_fstFieldOfContract w hp a]

private lemma prod_cast {k m : ℕ} (h : m = k) (c : WickContraction k)
    (F : Fin k → Fin k → M) :
    (∏ a : c.val, F (c.fstFieldOfContract a) (c.sndFieldOfContract a)) =
      let d : WickContraction m := by rw [h]; exact c
      ∏ a : d.val, F ((d.fstFieldOfContract a).cast h) ((d.sndFieldOfContract a).cast h) := by
  subst m
  rfl

/-- Transport the contraction to the ordered list of field labels. -/
def fieldContraction (hp : p ∈ pairings ok) : WickContraction (w.map Slot.field).length := by
  rw [List.length_map]
  exact toFullContraction hp

@[simp] lemma fieldContraction_isFull : (fieldContraction w hp).IsFull := by
  have h {k m : ℕ} (e : m = k) (c : WickContraction k) (hc : c.IsFull) :
      (show WickContraction m from by rw [e]; exact c).IsFull := by
    subst m
    exact hc
  exact h (List.length_map (as := w) Slot.field) _ (toFullContraction_isFull hp)

/-- Use the contraction on the list of fields while indexing factors by original slots. -/
lemma prod_lines_map (F : Fin w.length → Fin w.length → M) :
    ((lines w p).map (fun i => F i (p i))).prod =
      let c := fieldContraction w hp
      ∏ a : c.val, F ((c.fstFieldOfContract a).cast (by simp))
        ((c.sndFieldOfContract a).cast (by simp)) := by
  rw [prod_lines w hp]
  exact prod_cast (List.length_map (f := Slot.field) (as := w)) (toFullContraction hp) F

/-- A two-point function on field labels gives the same product in both descriptions. -/
lemma prod_lines_field (F : α → α → M) :
    ((lines w p).map (fun i => F (w.get i).field (w.get (p i)).field)).prod =
      let c := fieldContraction w hp
      let φs := w.map Slot.field
      ∏ a : c.val, F (φs.get (c.fstFieldOfContract a)) (φs.get (c.sndFieldOfContract a)) := by
  simpa using prod_lines_map w hp (fun i j => F (w.get i).field (w.get j).field)

end QFT.Wick
