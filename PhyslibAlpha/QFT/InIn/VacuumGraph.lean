/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.ContourVacuum
public import PhyslibAlpha.QFT.InIn.FieldEvaluation
public import PhyslibAlpha.QFT.InIn.GraphProduct
public import PhyslibAlpha.QFT.Wick.LineProduct

/-!
# Vacuum expectation of selected Wick graphs

Evaluate the connected terms at fixed loop number, branches and insertion times.

## i. Overview

The vacuum kernel reads raw products from field operators carrying their contour labels.
Identical bosons at one vertex give the same factor in either order. The graph
preserves the two-point factors while the original word supplies the permutation sign.

## ii. Key results

- `weight_mul_product_eq_expect_wickTerm` identifies a signed graph with a native Wick term.
- `fieldExpansion_integrand_eq_selectedWickTerms` sums those terms with the vertex coefficients.

## iii. Table of contents

- A. Ordering the endpoints
- B. Signed graphs and the integrand

## iv. References

- Physlib, `WickContraction.wickTerm` and `FieldSpecification.timeOrderRel`.
-/

@[expose] public noncomputable section
namespace QFT.InIn
open QFT.Wick FieldSpecification

variable {𝓕 : FieldSpecification} {n : ℕ} (v : Vacuum 𝓕) (r : PairingRule 𝓕.FieldOp)

/-!
## A. Ordering the endpoints
-/

/-- The operators already carry their spacetime labels. The boundary convention
takes the vertex first, so its raw product has the reverse of the word order. -/
def Kernel.ofVacuum : Kernel 𝓕.FieldOp n where
  time := id
  boundary _ f g _ := (vacuumPair v f g).reverse
  bulk _ _ _ _ f g _ _ := vacuumPair v f g

/-- Require matching orders except for a self-contraction of identical bosons
at one vertex, where exchanging the two copies preserves the vacuum factor. -/
def OrdersPair (φ ψ : 𝓕.FieldOp) (site : Option (Fin n)) (u : Fin n)
    (b : Fin n → Branch) (t : Fin n → ℝ) : Prop :=
  match site with
  | none => timeOrderRel φ ψ ↔ contourFirst .first .forward (b u) = true
  | some j =>
    (timeOrderRel φ ψ ↔ contourFirst (.ofTimes (t j) (t u)) (b j) (b u) = true) ∨
      (j = u ∧ φ = ψ ∧ 𝓕.fieldOpStatistic φ = .bosonic)

/-- Check the ordering of each selected line. The external observable is on
the forward branch at the turn. -/
def OrdersLines (w : Word 𝓕.FieldOp n) (p : Partners w) (b : Fin n → Branch)
    (t : Fin n → ℝ) : Prop :=
  ∀ i ∈ lines w p, ∀ u, (w.get (p i)).site = some u →
    OrdersPair (w.get i).field (w.get (p i)).field (w.get i).site u b t

/-- Check the ordering once on the eligible pairs of a word, independently
of the number of loops and the generated contractions. -/
def OrdersWord (w : Word 𝓕.FieldOp n) (b : Fin n → Branch) (t : Fin n → ℝ) : Prop :=
  ∀ i j, i < j → r.allowed w i j = true → ∀ u, (w.get j).site = some u →
    OrdersPair (w.get i).field (w.get j).field (w.get i).site u b t

lemma OrdersWord.lines {s : PairingRule 𝓕.FieldOp} {w : Word 𝓕.FieldOp n} {p : Partners w}
    {b : Fin n → Branch} {t : Fin n → ℝ} {ℓ : ℕ}
    (h : OrdersWord s w b t) (hp : p ∈ s.select ℓ w) : OrdersLines w p b t := by
  intro i hi
  exact h i (p i) ((mem_lines _).mp hi)
    ((PairingRule.mem_select.mp hp).1.2.2 i)

private lemma vacuum_line (φ ψ : 𝓕.FieldOp) (o : TimeOrder) (a b : Branch)
    (h : timeOrderRel φ ψ ↔ contourFirst o a b = true) :
    contourPropagator ((fieldExpansion r).odd φ && (fieldExpansion r).odd ψ) o a b
      (vacuumPair v φ ψ) = v.twoPoint φ ψ := by
  rw [twoPoint_eq_contourPropagator v φ ψ o a b h]
  simp [fieldExpansion]

private lemma vacuum_line_self (φ : 𝓕.FieldOp) (o : TimeOrder) (a : Branch)
    (hb : 𝓕.fieldOpStatistic φ = .bosonic) :
    contourPropagator ((fieldExpansion r).odd φ && (fieldExpansion r).odd φ) o a a
      (vacuumPair v φ φ) = v.twoPoint φ φ := by
  rw [v.twoPoint_eq_ite]
  rcases a with ⟨_ | _⟩ <;>
    simp [fieldExpansion, hb, contourPropagator, gradedPropagator, propagator, vacuumPair,
      FieldStatistic.exchangeSign]

variable {w : Word 𝓕.FieldOp n} {p : Partners w} {b : Fin n → Branch} {t : Fin n → ℝ}

private lemma vacuum_edge (h : OrdersLines w p b t) (i : Fin w.length) (hi : i ∈ lines w p)
    (u : Fin n) (hu : (w.get (p i)).site = some u) (idx : ℕ) :
    (Kernel.ofVacuum v).edge (fieldExpansion r).odd (graph w p) b t idx
      (match (w.get i).site with
      | none => .boundary i.val u (w.get i).field (w.get (p i)).field
      | some j => .bulk j u (w.get i).field (w.get (p i)).field) =
        v.twoPoint (w.get i).field (w.get (p i)).field := by
  have he := h i hi u hu
  cases hs : (w.get i).site <;> rw [hs] at he
  · exact vacuum_line v r _ _ .first .forward (b u) he
  · rename_i j
    simp only [OrdersPair] at he
    rcases he with he | ⟨rfl, heq, hb⟩
    · exact vacuum_line v r _ _ (.ofTimes (t j) (t u)) (b j) (b u) he
    · change contourPropagator _ _ _ _ (vacuumPair v _ _) = _
      rw [← heq]
      exact vacuum_line_self v r _ _ _ hb

/-!
## B. Signed graphs and the integrand
-/

/-- Multiplying one ordered vacuum product per line and restoring the permutation
sign evaluates the native Wick term of the matching. -/
lemma pairingSign_mul_prod_eq_expect {ok : Fin w.length → Fin w.length → Bool}
    (hp : p ∈ pairings ok) :
    pairingSign w hp * ((lines w p).map fun i =>
      v.twoPoint (w.get i).field (w.get (p i)).field).prod =
        v.expect (fieldContraction w hp).wickTerm := by
  rw [v.expect_wickTerm, ite_eq_left (fieldContraction_isFull w hp),
    prod_lines_field w hp v.twoPoint]
  rfl

/-- The signed graph of a generated pairing has the same value as its native
Wick term when the endpoints follow the contour order. -/
lemma weight_mul_product_eq_expect_wickTerm {ext : List 𝓕.FieldOp} {V : Fin n → List 𝓕.FieldOp}
    {p : Partners (word ext V)} (hp : p ∈ pairings ((fieldExpansion r).rule.allowed (word ext V)))
    (h : OrdersLines (word ext V) p b t) :
    (fieldExpansion r).weight (word ext V) p hp *
      (Kernel.ofVacuum v).product (fieldExpansion r).odd (graph (word ext V) p) b t =
        v.expect (fieldContraction (word ext V) hp).wickTerm := by
  rw [Kernel.product_graph _ _ _ _
    (fun i j => v.twoPoint ((word ext V).get i).field ((word ext V).get j).field)
    (vacuum_edge v r h) (PairingRule.partner_site_ne_none hp)]
  exact pairingSign_mul_prod_eq_expect v hp

/-- Native Wick terms retained by the interaction, connectivity and loop tests.
Each selected labelling contributes once, including its Wick permutation sign. -/
def selectedWickTerms (ℓ : ℕ) (w : Word 𝓕.FieldOp n) : List 𝓕.WickAlgebra :=
  (r.select ℓ w).attach.map fun p =>
    (fieldContraction w (PairingRule.mem_pairings_of_mem_select p.property)).wickTerm

/-- The integrand sums precisely the native Wick terms selected by the field rule,
connectivity and loop number. Vertex phases and coefficients multiply the sum. -/
lemma fieldExpansion_integrand_eq_selectedWickTerms (ℓ : ℕ) (ext : List 𝓕.FieldOp)
    (V : Fin n → Vertex 𝓕.FieldOp) (b : Fin n → Branch) (t : Fin n → ℝ)
    (h : OrdersWord (fieldExpansion r).rule (word ext fun u => (V u).fields) b t) :
    (fieldExpansion r).integrand ℓ ext V (Kernel.ofVacuum v) b t =
      let w := word ext fun u => (V u).fields
      (∏ u, (b u).phase * (V u).coefficient (b u) (t u)) *
        v.expect (selectedWickTerms (fieldExpansion r).rule ℓ w).sum := by
  unfold Expansion.integrand selectedWickTerms
  simp only [map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun p _ => ?_
  exact weight_mul_product_eq_expect_wickTerm v r
    (PairingRule.mem_pairings_of_mem_select p.property)
    (h.lines p.property)

end QFT.InIn
