/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.FieldEvaluation
public import PhyslibAlpha.QFT.Wick.Vacuum

/-!
# Vacuum Wick expansion on a closed time path

Relate a contour clock on field operators to the graded two-point table.

## i. Overview

The field specification supplies the order used by the Wick algebra.
When this order follows the contour, every contraction uses the raw vacuum
products in the order selected by the branches and physical times.
Only comparisons between different slots in their original order are needed.

## ii. Key results

- `timeOrderRel_position_contour` realizes the comparator using a reflected time coordinate.
- `twoPoint_eq_contourPropagator` identifies a single ordered pair.
- `expect_timeOrder_eq_sum_contourPropagator` evaluates a whole word with the native Wick signs.

## iii. Table of contents

- A. Order on the closed path
- B. Vacuum contractions

## iv. References

- Physlib, `FieldSpecification.timeOrderRel` and `FieldSpecification.wicks_theorem`.
-/

@[expose] public noncomputable section
namespace QFT.InIn
open QFT.Wick FieldSpecification FieldSpecification.WickAlgebra

/-!
## A. Order on the closed path
-/

/-- Whether the first endpoint goes on the left in the contour-ordered product.
The backward branch follows the entire forward branch. -/
def contourFirst (o : TimeOrder) (a b : Branch) : Bool :=
  if a.isForward == b.isForward then o.firstLater == a.isForward else b.isForward

/-- Clock increasing along the contour, with reflection at the observation time `T`. -/
def contourClock (T : ℝ) (a : Branch) (t : ℝ) : ℝ :=
  if a.isForward then t else 2 * T - t

variable {𝓕 : FieldSpecification}

/-- For distinct physical times before the turn, position operators labelled by the
contour clock implement the four branch comparisons of physical times. -/
lemma timeOrderRel_position_contour (f g : Σ i, 𝓕.PositionLabel i) (x y : SpaceTime)
    (a b : Branch) {T t s : ℝ} (ht : t < T) (hs : s < T) (hne : t ≠ s)
    (hx : x (Sum.inl 0) = contourClock T a t) (hy : y (Sum.inl 0) = contourClock T b s) :
    timeOrderRel (𝓕 := 𝓕) (.position (f, x)) (.position (g, y)) ↔
      contourFirst (TimeOrder.ofTimes t s) a b = true := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  cases a <;> cases b <;>
    simp [timeOrderRel, hx, hy, contourClock, contourFirst, TimeOrder.ofTimes]
  · constructor <;> intro h <;> linarith
  · linarith
  · linarith
  · exact ⟨fun h => h.lt_of_ne hne.symm, le_of_lt⟩

/-!
## B. Vacuum contractions
-/

variable (v : Vacuum 𝓕)

/-- The two unordered products, evaluated in the same vacuum as the full word. -/
def vacuumPair (φ ψ : 𝓕.FieldOp) : Pair :=
  ⟨v.expect (ofFieldOp φ * ofFieldOp ψ), v.expect (ofFieldOp ψ * ofFieldOp φ)⟩

/-- The branch table includes the exchange sign exactly when both fields are odd
and the contour reverses the pair. -/
lemma twoPoint_eq_contourPropagator (φ ψ : 𝓕.FieldOp) (o : TimeOrder) (a b : Branch)
    (h : timeOrderRel φ ψ ↔ contourFirst o a b = true) :
    v.twoPoint φ ψ =
      contourPropagator (decide (𝓕.fieldOpStatistic φ = .fermionic ∧
        𝓕.fieldOpStatistic ψ = .fermionic)) o a b (vacuumPair v φ ψ) := by
  rw [v.twoPoint_eq_ite, contourPropagator, gradedPropagator_eq_propagator_exchangeSign]
  simp only [h, vacuumPair]
  rcases o with ⟨o⟩
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  cases o <;> cases a <;> cases b <;> rfl

/-- Full contour expansion, including disconnected pairings. At equal times, the chosen
order for each pair of slots `i < j` must still agree with `timeOrderRel`. -/
lemma expect_timeOrder_eq_sum_contourPropagator (φs : List 𝓕.FieldOp)
    (branch : Fin φs.length → Branch) (order : Fin φs.length → Fin φs.length → TimeOrder)
    (h : ∀ i j, i < j → (timeOrderRel (φs.get i) (φs.get j) ↔
      contourFirst (order i j) (branch i) (branch j) = true)) :
    v.expect (𝓣(ofFieldOpList φs)) =
      ∑ c : {c : WickContraction φs.length // c.IsFull},
        c.val.sign * ∏ a : c.val.val,
          let i := c.val.fstFieldOfContract a
          let j := c.val.sndFieldOfContract a
          contourPropagator (decide (𝓕.fieldOpStatistic (φs.get i) = .fermionic ∧
            𝓕.fieldOpStatistic (φs.get j) = .fermionic)) (order i j) (branch i) (branch j)
              (vacuumPair v (φs.get i) (φs.get j)) := by
  rw [v.timeOrder_eq_sum]
  refine Finset.sum_congr rfl fun c _ => congrArg (c.val.sign * ·) ?_
  refine Finset.prod_congr rfl fun a _ => ?_
  exact twoPoint_eq_contourPropagator v _ _ _ _ _
    (h _ _ (c.val.fstFieldOfContract_lt_sndFieldOfContract a))

end QFT.InIn
