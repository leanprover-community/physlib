/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Evaluation

/-!
# Channels of a Wick expansion

## i. Overview

Partition the selected contractions by any finite graph label. Examples
include the external legs on one side of an exchanged line, the species
of that line and the location of a time derivative. The label may forget
slot numbers. The sign is always computed on the original partner map.

## ii. Key results

- `integrand_eq_sum_channel` partitions a graded integrand at fixed branches.
- `channel_eq_basis` merges different kernels by their coefficients in a
  common finite family of functions.
- `order_eq_sum_channel` splits a Dyson coefficient into regulated channels.

## iii. Table of contents

- A. Labelled contractions
- B. Reduction to common kernels
- C. Integration

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/abs/1703.10166),
  Sec. 2.3 and Eqs. (96)–(100). [ref: chen2017]
-/

open MeasureTheory QFT.Wick
@[expose] public noncomputable section
namespace QFT.InIn.Expansion

variable {α C : Type} {n : ℕ} [DecidableEq C]

/-!
## A. Labelled contractions
-/

/-- Evaluate an arbitrary function of a graph on the fibre of the classifier.
Each occurrence contributes its original permutation weight. -/
def channelSum (E : Expansion α) (ℓ : ℕ) (w : Word α n) (label : Graph α n → C)
    (c : C) (F : Graph α n → ℂ) : ℂ :=
  ((E.rule.select ℓ w).attach.map fun p =>
    if label (graph w p.val) = c then
      E.weight w p.val (PairingRule.mem_pairings_of_mem_select p.property) * F (graph w p.val)
    else 0).sum

/-- Contribution before integrating or summing the contour branches. -/
def channel (E : Expansion α) (ℓ : ℕ) (ext : List α) (V : Fin n → Vertex α)
    (label : Graph α n → C) (c : C) (K : Kernel α n) (b : Fin n → Branch)
    (t : Fin n → ℝ) : ℂ :=
  (∏ v, (b v).phase * (V v).coefficient (b v) (t v)) *
    E.channelSum ℓ (word ext fun v => (V v).fields) label c (fun G => K.product E.odd G b t)

private lemma commute {P J : Type} [Fintype J] (l : List P) (f : P → J → ℂ) :
    (l.map fun p => ∑ j, f p j).sum = ∑ j, (l.map fun p => f p j).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- The classifier need not be injective, surjective or invariant under permutations. -/
lemma integrand_eq_sum_channel [Fintype C] (E : Expansion α) (ℓ : ℕ)
    (ext : List α) (V : Fin n → Vertex α) (label : Graph α n → C)
    (K : Kernel α n) (b : Fin n → Branch) (t : Fin n → ℝ) :
    E.integrand ℓ ext V K b t = ∑ c, E.channel ℓ ext V label c K b t := by
  unfold integrand channel channelSum
  rw [← Finset.mul_sum, ← commute]
  simp

/-- For bosons the list of graphs, including repetitions, suffices. -/
lemma bosonic_channel (r : PairingRule α) (ℓ : ℕ) (ext : List α) (V : Fin n → Vertex α)
    (label : Graph α n → C) (c : C) (K : Kernel α n) (b : Fin n → Branch)
    (t : Fin n → ℝ) :
    (bosonic r).channel ℓ ext V label c K b t =
      let w := word ext fun v => (V v).fields
      (∏ v, (b v).phase * (V v).coefficient (b v) (t v)) *
        (((r.select ℓ w).map (graph w)).map fun G =>
          if label G = c then K.product (fun _ => false) G b t else 0).sum := by
  simp [channel, channelSum, bosonic, Function.comp_def]

/-!
## B. Reduction to common kernels
-/

/-- A channel may combine distinct products, e.g. a derivative on different
external lines. Give the expansion only for graphs actually in this fibre.
The coefficients `A` may depend on the graph and retain momentum factors.
The original permutation weights are summed separately for every basis term. -/
lemma channel_eq_basis {J : Type} [Fintype J] (E : Expansion α) (ℓ : ℕ)
    (ext : List α) (V : Fin n → Vertex α) (label : Graph α n → C) (c : C)
    (K : Kernel α n) (b : Fin n → Branch) (t : Fin n → ℝ)
    (A : Graph α n → J → ℂ) (F : J → ℂ)
    (h : let w := word ext fun v => (V v).fields
         ∀ p ∈ E.rule.select ℓ w, label (graph w p) = c →
           K.product E.odd (graph w p) b t = ∑ j, A (graph w p) j * F j) :
    E.channel ℓ ext V label c K b t =
      (∏ v, (b v).phase * (V v).coefficient (b v) (t v)) *
        ∑ j, E.channelSum ℓ (word ext fun v => (V v).fields) label c (fun G => A G j) * F j := by
  unfold channel channelSum
  congr 1
  simp_rw [← List.sum_map_mul_right]
  rw [← commute]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  split
  · next he =>
      rw [h p.val p.property he, Finset.mul_sum]
      simp [mul_assoc]
  · simp

/-!
## C. Integration
-/

variable {ι X : Type} [MeasurableSpace X]

/-- Regulated channel with a finite selection of ordered vertex assignments. -/
def channelOrder (E : Expansion α) (ℓ : ℕ) (L : ι → Vertex α) (ext : List α)
    (S : Finset (Fin n → ι)) (label : Graph α n → C) (c : C)
    (K : X → Kernel α n) (μ : Measure X) (t : X → Fin n → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ a ∈ S, ∑ b : Fin n → Branch,
    ∫ x, E.channel ℓ ext (L ∘ a) label c (K x) b (t x) ∂μ

/-- Integration commutes with channel decomposition if each selected channel
is integrable. No assumption on the other vertex assignments is needed. -/
lemma sum_channelOrder [Fintype C] (E : Expansion α) (ℓ : ℕ)
    (L : ι → Vertex α) (ext : List α) (S : Finset (Fin n → ι)) (label : Graph α n → C)
    (K : X → Kernel α n) (μ : Measure X) (t : X → Fin n → ℝ)
    (hi : ∀ a ∈ S, ∀ b c, Integrable (fun x =>
      E.channel ℓ ext (L ∘ a) label c (K x) b (t x)) μ) :
    (∑ c, E.channelOrder ℓ L ext S label c K μ t) =
      (n.factorial : ℂ)⁻¹ * ∑ a ∈ S, ∑ b : Fin n → Branch,
        ∫ x, E.integrand ℓ ext (L ∘ a) (K x) b (t x) ∂μ := by
  unfold channelOrder
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [integrand_eq_sum_channel E ℓ ext (L ∘ a) label]
  exact (integral_finsetSum _ (fun c _ => hi a ha b c)).symm

/-- Complete order, including the Dyson factorial and all graded signs. -/
lemma order_eq_sum_channel [Fintype ι] [Fintype C] (E : Expansion α) (ℓ : ℕ)
    (L : ι → Vertex α) (ext : List α) (label : Graph α n → C)
    (K : X → Kernel α n) (μ : Measure X) (t : X → Fin n → ℝ)
    (hi : ∀ a : Fin n → ι, ∀ b c, Integrable (fun x =>
      E.channel ℓ ext (L ∘ a) label c (K x) b (t x)) μ) :
    E.order ℓ L ext K μ t = ∑ c, E.channelOrder ℓ L ext Finset.univ label c K μ t :=
  (E.sum_channelOrder ℓ L ext Finset.univ label K μ t (fun a _ => hi a)).symm

end QFT.InIn.Expansion
