/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhyslibAlpha.QFT.Wick.Automorphism
public import Mathlib.Tactic.TypeStar

/-!
# Symmetry factors after integration

Identify diagram weights under measure-preserving changes of variables.

## i. Overview

Exchanging two insertions can exchange their integration times or reroute loop momenta.
Two labelled integrands may therefore agree only after a change of variables. A
measure-preserving equivalence for each pair of labellings gives equal integrated weights.

## ii. Key results

- `PairingRule.integral_sum_automorphism_weights` groups the integrated Wick sum by diagram.

## iii. Table of contents

- A. The integrated sum over diagrams

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public section
namespace QFT.Wick
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-!
## A. The integrated sum over diagrams
-/

variable {α β : Type} [DecidableEq α] [DecidableEq β] {n : ℕ} {w : Word α n}
  {r : PairingRule α} {ℓ : ℕ} {K : Type} [NormedField K] [NormedSpace ℝ K] [CharZero K]

/-- Divide the integral of the labelled sum by the order of the slot group.
Each representative then contributes its integral divided by its own automorphism count.
The change of variables may depend on the contraction and the relabelling. -/
lemma PairingRule.integral_sum_automorphism_weights (kind : Fin n → β)
    (F : Partners w → X → K) (hint : ∀ p ∈ r.select ℓ w, Integrable (F p) μ)
    (hchange : ∀ p ∈ r.select ℓ w, ∀ e, ∃ τ : X ≃ᵐ X, MeasurePreserving τ μ μ ∧
      F (relabel (slotSymmetries w kind).subtype e p) =ᵐ[μ] F p ∘ τ) :
    (∫ x, ∑ p ∈ (r.select ℓ w).toFinset, F p x ∂μ) / (Fintype.card (slotSymmetries w kind) : K) =
      ∑ p ∈ diagramRepresentatives (slotSymmetries w kind).subtype (r.select ℓ w),
        (∫ x, F p x ∂μ) / automorphismFactor kind p := by
  rw [integral_finsetSum _ (fun p hp => hint p (List.mem_toFinset.mp hp))]
  apply sum_automorphism_weights kind (fun p => ∫ x, F p x ∂μ)
  intro p hp e
  obtain ⟨τ, hτ, h⟩ := hchange p hp e
  exact (integral_congr_ae h).trans (hτ.integral_comp' (F p))

end QFT.Wick
