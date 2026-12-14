/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Basic

/-!
# Graded two-point functions on the closed time path

Include the statistics sign when contour ordering interchanges two operators.

## i. Overview

At fixed component indices, store ⟨A B⟩ and ⟨B A⟩ as raw contractions in
`Pair`. Contour ordering supplies one minus sign for exchanging two odd
operators. We omit the overall factor of −i sometimes used for Green functions.
At coincident times `later` selects one of the two orderings.

## ii. Key results

- `gradedPropagator_exchange` exchanges both endpoints, including their branch labels.
- `fermion_jump` gives the forward jump as the expectation of the anticommutator.

## iii. Table of contents

- A. Contour ordering
- B. Endpoint exchange and jump

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Contour ordering
-/

/-- Order a two-point function. Set `odd` to true when both endpoints are odd. -/
def gradedPropagator (odd later a b : Bool) (p : Pair) : ℂ :=
  propagator later a b p.greater (if odd then -p.lesser else p.lesser)

/-- Even contractions use the scalar branch table component by component. -/
lemma gradedPropagator_boson (later a b : Bool) (p : Pair) :
    gradedPropagator false later a b p = propagator later a b p.greater p.lesser := rfl

/-- With the first fermion on the forward branch and the second on the backward
branch, contour ordering exchanges the operators. -/
lemma fermion_lesser (later : Bool) (p : Pair) :
    gradedPropagator true later true false p = -p.lesser := rfl

/-- The four-component identity holds for both statistics. -/
lemma gradedPropagator_sum (odd later : Bool) (p : Pair) :
    gradedPropagator odd later true true p + gradedPropagator odd later false false p =
    gradedPropagator odd later true false p + gradedPropagator odd later false true p :=
  propagator_sum _ _ _

/-!
## B. Endpoint exchange and jump
-/

/-- Reverse the raw operator order, before applying contour signs. -/
def Pair.reverse (p : Pair) : Pair := ⟨p.lesser, p.greater⟩

/-- Interchanging endpoints reverses the ordering flag, including the tie choice. -/
lemma gradedPropagator_exchange (odd later a b : Bool) (p : Pair) :
    gradedPropagator odd (!later) b a p.reverse =
      if odd then -gradedPropagator odd later a b p else gradedPropagator odd later a b p := by
  cases odd <;> cases later <;> cases a <;> cases b <;>
    simp [gradedPropagator, propagator, Pair.reverse]

/-- The two prescriptions on the forward branch differ by ⟨A B + B A⟩. -/
lemma fermion_jump (p : Pair) :
    gradedPropagator true true true true p - gradedPropagator true false true true p =
      p.greater + p.lesser := by
  exact sub_neg_eq_add _ _

end QFT.InIn
