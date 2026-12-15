/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.TreeChannel
public import PhyslibAlpha.QFT.InIn.PerturbativeOrder
public import PhyslibAlpha.QFT.Wick.Valence

/-!
# Channels at fixed coupling degree

Group a perturbative coefficient into channels after filtering the vertices.

## i. Overview

Select ordered assignments by both their additive degree and the number
of field slots needed by a connected graph. This removes impossible vertex
choices before any channel integrability hypotheses are imposed.

## ii. Key results

- `candidates` filters assignments by degree and valence.
- `coefficient_eq_sum_channel` recovers the full coefficient from those assignments.

## iii. Table of contents

- A. Allowed assignments and channel sums

## iv. References

Uses the connected graph identity `PairingRule.valence`.
-/

open MeasureTheory QFT.Wick
@[expose] public noncomputable section
namespace QFT.InIn.Expansion

/-!
## A. Allowed assignments and channel sums
-/

variable {α C ι X γ : Type} {n : ℕ} [Fintype ι] [AddCommMonoid γ] [DecidableEq γ]

/-- Candidates at prescribed coupling degree, loop order and external multiplicity. -/
def candidates (n : ℕ) (d : ι → γ) (q : γ) (ℓ : ℕ) (L : ι → Vertex α)
    (ext : List α) : Finset (Fin n → ι) :=
  (Finset.univ.filter fun a => degree d a = q).filter fun a =>
    (∑ i, (L (a i)).fields.length) + 2 = ext.length + 2 * (n + ℓ)

/-- Charge selection and other field restrictions are enforced by the Wick rule
on the surviving assignments. -/
lemma coefficient_eq_sum_channel [Fintype C] [DecidableEq C] [MeasurableSpace X]
    (E : Expansion α) (d : ι → γ) (q : γ) (ℓ : ℕ) (L : ι → Vertex α) (ext : List α)
    (label : Graph α n → C) (K : X → Kernel α n) (μ : Measure X) (t : X → Fin n → ℝ)
    (hi : ∀ a ∈ candidates n d q ℓ L ext, ∀ b c,
      Integrable (fun x => E.channel ℓ ext (L ∘ a) label c (K x) b (t x)) μ) :
    E.coefficient d q ℓ L ext K μ t =
      ∑ c, E.channelOrder ℓ L ext (candidates n d q ℓ L ext) label c K μ t := by
  rw [E.sum_channelOrder ℓ L ext _ label K μ t hi]
  unfold coefficient
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro a ha hn
  have h : E.rule.select ℓ (word ext fun v => (L (a v)).fields) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    exact hn (Finset.mem_filter.mpr ⟨ha, PairingRule.valence hp⟩)
  have hz (b : Fin n → Branch) (x : X) : E.integrand ℓ ext (L ∘ a) (K x) b (t x) = 0 := by
    unfold integrand
    dsimp only
    apply mul_eq_zero_of_right
    exact List.sum_eq_zero (fun y hy => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
      exact False.elim (by simpa [Function.comp_def, h] using p.property))
  simp [hz]

end QFT.InIn.Expansion
