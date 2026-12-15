/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import PhyslibAlpha.QFT.InIn.Kernel
public import PhyslibAlpha.QFT.Wick.Interaction

/-!
# Contour evaluation of labelled Wick contractions

Evaluate connected diagrams at a fixed loop order and integrate the sum over branches.

## i. Overview

The sign for bringing partners together is evaluated while the original positions
are available. A chart point can carry both insertion times and loop momenta.

## ii. Key results

- `Expansion.unsigned_integrand` removes the partner maps for unit Wick weights.
- `Expansion.order` sums the regulated integrals with the Dyson factorial.
- `Expansion.order_eq_integral` integrates the pointwise sum for integrable terms.

## iii. Table of contents

- A. Perturbative expansion
- B. Integration of the pointwise sum
- C. One and two insertions

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3, for the scalar conventions. [ref: chen2017]
-/

@[expose] public noncomputable section
namespace QFT
open MeasureTheory Wick

/-- The loop and connectivity tests only discard eligible pairings. -/
lemma Wick.PairingRule.mem_pairings_of_mem_select {α : Type} {n ℓ : ℕ}
    {r : PairingRule α} {w : Word α n} {p : Partners w} (h : p ∈ r.select ℓ w) :
    p ∈ pairings (r.allowed w) :=
  mem_pairings.mpr (mem_select.mp h).1

namespace InIn

variable {α : Type} {n : ℕ}

/-!
## A. Perturbative expansion
-/

/-- A local interaction in a fixed operator order, before the branch phase. -/
@[ext] structure Vertex (α : Type) where
  /-- Ordered operator labels. -/
  fields : List α
  /-- Coupling, including any factorials or Jacobians. -/
  coefficient : Branch → ℝ → ℂ

/-- Statistics, allowed lines and the sign for bringing partners together. -/
structure Expansion (α : Type) where
  /-- Odd fields pick up a minus sign when exchanged with another odd field. -/
  odd : α → Bool
  /-- Label and self-contraction restrictions. -/
  rule : PairingRule α
  /-- Weight of the permutation in the original word, before contour ordering each pair. -/
  weight : ∀ {n : ℕ} (w : Word α n) (p : Partners w), p ∈ pairings (rule.allowed w) → ℂ

namespace Expansion

/-- A commuting field basis, with optional self-contractions. -/
def bosonic (r : PairingRule α) : Expansion α := ⟨fun _ => false, r, fun _ _ _ => 1⟩

/-- Coefficients times the signed sum of connected contractions at fixed chart point. -/
def integrand (E : Expansion α) (ℓ : ℕ) (ext : List α) (V : Fin n → Vertex α)
    (K : Kernel α n) (b : Fin n → Branch) (t : Fin n → ℝ) : ℂ :=
  let w := word ext fun v => (V v).fields
  (∏ v, (b v).phase * (V v).coefficient (b v) (t v)) *
    ((E.rule.select ℓ w).attach.map fun p =>
      E.weight w p.val (PairingRule.mem_pairings_of_mem_select p.property) *
        K.product E.odd (graph w p.val) b t).sum

/-- For commuting fields the labelled graph list already includes the multiplicities. -/
lemma unsigned_integrand (r : PairingRule α) (ℓ : ℕ) (ext : List α) (V : Fin n → Vertex α)
    (K : Kernel α n) (b : Fin n → Branch) (t : Fin n → ℝ) :
    (bosonic r).integrand ℓ ext V K b t =
      let w := word ext fun v => (V v).fields
      (∏ v, (b v).phase * (V v).coefficient (b v) (t v)) *
        (((r.select ℓ w).map (graph w)).map fun G => K.product (fun _ => false) G b t).sum := by
  simp [bosonic, integrand, Function.comp_def]

/-- Regulated coefficient of order n and loop number ℓ, summing ordered vertex choices. -/
def order {ι X : Type} [Fintype ι] [MeasurableSpace X] (E : Expansion α)
    (ℓ : ℕ) (L : ι → Vertex α) (ext : List α) (K : X → Kernel α n) (μ : Measure X)
    (t : X → Fin n → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ choice : Fin n → ι, ∑ b : Fin n → Branch,
    ∫ x, E.integrand ℓ ext (L ∘ choice) (K x) b (t x) ∂μ

/-!
## B. Integration of the pointwise sum
-/

variable {ι X : Type} [Fintype ι] [MeasurableSpace X]

/-- Sum the labelled insertions and contour branches at one chart point. -/
def summedIntegrand (E : Expansion α) (ℓ : ℕ) (L : ι → Vertex α) (ext : List α)
    (K : Kernel α n) (t : Fin n → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ choice : Fin n → ι, ∑ b : Fin n → Branch,
    E.integrand ℓ ext (L ∘ choice) K b t

/-- Integrability at fixed regulator for every choice of vertices and branches. -/
def IntegrableTerms (E : Expansion α) (ℓ : ℕ) (L : ι → Vertex α) (ext : List α)
    (K : X → Kernel α n) (μ : Measure X) (t : X → Fin n → ℝ) : Prop :=
  ∀ (choice : Fin n → ι) (b : Fin n → Branch),
    Integrable (fun x => E.integrand ℓ ext (L ∘ choice) (K x) b (t x)) μ

variable {E : Expansion α} {ℓ : ℕ} {L : ι → Vertex α} {ext : List α}
    {K : X → Kernel α n} {μ : Measure X} {t : X → Fin n → ℝ}

/-- Finite sums preserve integrability of the regulated terms. -/
lemma IntegrableTerms.summed (h : E.IntegrableTerms ℓ L ext K μ t) :
    Integrable (fun x => E.summedIntegrand ℓ L ext (K x) (t x)) μ := by
  unfold summedIntegrand
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ => h c b

/-- Integrate after summing over the contour and vertex choices. -/
lemma order_eq_integral (h : E.IntegrableTerms ℓ L ext K μ t) :
    E.order ℓ L ext K μ t = ∫ x, E.summedIntegrand ℓ L ext (K x) (t x) ∂μ := by
  unfold order summedIntegrand
  rw [integral_const_mul, integral_finsetSum _ (fun c _ =>
    integrable_finsetSum _ fun b _ => h c b)]
  congr 1
  exact Finset.sum_congr rfl fun c _ => (integral_finsetSum _ fun b _ => h c b).symm

/-!
## C. One and two insertions
-/

/-- Sum over the two orientations of a single insertion. -/
lemma summedIntegrand_one (E : Expansion α) (ℓ : ℕ) (V : Vertex α) (ext : List α)
    (K : Kernel α 1) (t : Fin 1 → ℝ) :
    E.summedIntegrand ℓ (fun _ : Unit => V) ext K t =
      ∑ a : Branch, E.integrand ℓ ext (fun _ => V) K (fun _ => a) t := by
  simp only [summedIntegrand, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    Fintype.sum_unique, Function.comp_def]
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) Branch).symm _).symm

/-- At first order a single interaction contributes one term per branch. -/
lemma order_one (E : Expansion α) (ℓ : ℕ) (V : Vertex α) (ext : List α)
    (K : X → Kernel α 1) (μ : Measure X) (t : X → Fin 1 → ℝ) :
    E.order ℓ (fun _ : Unit => V) ext K μ t =
      ∑ a : Branch, ∫ x, E.integrand ℓ ext (fun _ => V) (K x) (fun _ => a) (t x) ∂μ := by
  simp only [order, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique,
    Function.comp_def]
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) Branch).symm _).symm

/-- The four branch pairs at second order carry a common factor of one half. -/
lemma order_two (E : Expansion α) (ℓ : ℕ) (V : Vertex α) (ext : List α)
    (K : X → Kernel α 2) (μ : Measure X) (t : X → Fin 2 → ℝ) :
    E.order ℓ (fun _ : Unit => V) ext K μ t =
      (2 : ℂ)⁻¹ * ∑ a : Branch, ∑ b : Branch,
        ∫ x, E.integrand ℓ ext (fun _ => V) (K x) ![a,b] (t x) ∂μ := by
  simp only [order, Nat.factorial, mul_one, Fintype.sum_unique, Function.comp_def]
  congr 1
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (finTwoArrowEquiv Branch).symm _).symm

end Expansion

end InIn
end QFT
