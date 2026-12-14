/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Graded

/-!
# Branch labels and physical time on the closed time path

Keep the direction of each contour segment separate from the ordering of the two events.

## i. Overview

The forward branch runs toward the observation time and the backward branch
returns from it. The time comparison orders the two events before contour
ordering is applied. Equal times default to the second event first in the
time-ordered product. An explicit order allows a different prescription.

## ii. Key results

- `Branch.sum_eq` expands a contour sum in forward, backward order.
- `contourPropagator_exchange` exchanges both events and their branches.
- `contour_mul` combines two lines with the same ordered endpoints.

## iii. Table of contents

- A. Branches
- B. Physical time and two-point functions

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Branches
-/

/-- A segment of the closed time path. -/
structure Branch where
  /-- Boolean index in the original scalar branch table. -/
  isForward : Bool
  deriving DecidableEq

/-- Segment evolving toward the observation time. -/
def Branch.forward : Branch := ⟨true⟩

/-- Segment evolving back to the initial time. -/
def Branch.backward : Branch := ⟨false⟩

/-- Reverse the direction of a contour segment. -/
def Branch.flip (a : Branch) : Branch := ⟨!a.isForward⟩

@[simp] lemma Branch.flip_flip (a : Branch) : a.flip.flip = a := by
  simp [flip]

/-- Reindex a contour sum by the Boolean labels used by `propagator`. -/
def Branch.equivBool : Branch ≃ Bool where
  toFun := Branch.isForward
  invFun := Branch.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Branch := Fintype.ofEquiv Bool Branch.equivBool.symm

/-- A Lagrangian insertion contributes +i on the forward branch and −i on the return. -/
def Branch.phase (a : Branch) : ℂ := InIn.phase a.isForward

/-- Expand the two contour orientations in the order used by `Fintype.sum_bool`. -/
lemma Branch.sum_eq {M : Type*} [AddCommMonoid M] (f : Branch → M) :
    ∑ a, f a = f forward + f backward := by
  rw [← Equiv.sum_comp equivBool.symm f, Fintype.sum_bool]
  rfl

/-!
## B. Physical time and two-point functions
-/

/-- Physical time ordering of two endpoints, including the choice at a tie. -/
structure TimeOrder where
  /-- Whether the first endpoint is treated as the later event. -/
  firstLater : Bool
  deriving DecidableEq

/-- Put the first endpoint on the left in the time-ordered product. -/
def TimeOrder.first : TimeOrder := ⟨true⟩

/-- Put the second endpoint on the left in the time-ordered product. -/
def TimeOrder.second : TimeOrder := ⟨false⟩

/-- Compare physical times, assigning a tie to the second endpoint. -/
def TimeOrder.ofTimes (t s : ℝ) : TimeOrder := ⟨decide (s < t)⟩

/-- Exchange the endpoints, reversing the prescription even at a tie. -/
def TimeOrder.reverse (o : TimeOrder) : TimeOrder := ⟨!o.firstLater⟩

/-- The graded contour table with a separate type for each kind of index.
The flag `odd` records whether exchanging the two fields contributes a minus sign. -/
def contourPropagator (odd : Bool) (order : TimeOrder) (a b : Branch) (p : Pair) : ℂ :=
  gradedPropagator odd order.firstLater a.isForward b.isForward p

/-- Scalar contractions recover the four components of `propagator`. -/
lemma contourPropagator_boson (o : TimeOrder) (a b : Branch) (p : Pair) :
    contourPropagator false o a b p =
      propagator o.firstLater a.isForward b.isForward p.greater p.lesser := rfl

/-- Simultaneous exchange of endpoints and branch labels gives the statistics sign. -/
lemma contourPropagator_exchange (odd : Bool) (o : TimeOrder) (a b : Branch) (p : Pair) :
    contourPropagator odd o.reverse b a p.reverse =
      if odd then -contourPropagator odd o a b p else contourPropagator odd o a b p :=
  gradedPropagator_exchange odd o.firstLater a.isForward b.isForward p

/-- Parallel lines share the same branch labels and time ordering, including at a tie.
Their exchange parities add modulo two. The Wick permutation sign stays outside the product. -/
lemma contour_mul (p q : Bool) (o : TimeOrder) (a b : Branch) (P Q : Pair) :
    contourPropagator p o a b P * contourPropagator q o a b Q =
      contourPropagator (p ^^ q) o a b ⟨P.greater * Q.greater, P.lesser * Q.lesser⟩ := by
  have lesser : (if p then -P.lesser else P.lesser) * (if q then -Q.lesser else Q.lesser) =
      if p ^^ q then -(P.lesser * Q.lesser) else P.lesser * Q.lesser := by
    cases p <;> cases q <;> simp
  unfold contourPropagator gradedPropagator
  cases a.isForward <;> cases b.isForward <;> cases o.firstLater <;> first | rfl | exact lesser

end QFT.InIn
