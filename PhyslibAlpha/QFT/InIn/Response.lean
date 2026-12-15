/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Contour
public import PhyslibAlpha.QFT.InIn.Exchange

/-!
# Causal representation of a two-vertex exchange

Resolve a scalar exchange into a symmetric correlation and two directed responses.

## i. Overview

At each vertex use the mean and difference of its two branch amplitudes,
excluding the phase. The symmetric line joins two differences. A response
joins the earlier mean to the later difference. Thus a branch-independent
latest vertex cancels. We use a bare commutator for the response and include
both Lagrangian phases in the sum. A specified order assigns the diagonal
to one of the two terms, including for measures with atoms.

## ii. Key results

- `sum_eq_response` performs both branch sums at fixed times.
- `exchange_eq_response` gives the corresponding double integral.

## iii. Table of contents

- A. Symmetric and retarded lines
- B. Two-vertex exchange

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=29),
  Sec. 3.4, Eqs. (96)–(100). [ref: chen2017]
-/

open MeasureTheory Complex
@[expose] public noncomputable section
namespace QFT.InIn
open Branch

/-!
## A. Symmetric and retarded lines
-/

/-- Half the expectation of the anticommutator of two scalar fields. -/
def Pair.symmetric (p : Pair) : ℂ := (p.greater + p.lesser) / 2

/-- Expectation of the commutator restricted to the first endpoint being later. -/
def Pair.retarded (p : Pair) (o : TimeOrder) : ℂ :=
  if o.firstLater then p.greater - p.lesser else 0

/-- Mean of the two vertex amplitudes before multiplication by the contour phases. -/
def branchMean (U : Branch → ℂ) : ℂ := (U forward + U backward) / 2

/-- Forward amplitude minus backward amplitude at one vertex. -/
def branchDiff (U : Branch → ℂ) : ℂ := U forward - U backward

/-!
## B. Two-vertex exchange
-/

/-- The symmetric contraction and the two possible directions of causal propagation. -/
def response (U V : Branch → ℂ) (o : TimeOrder) (p : Pair) : ℂ :=
  -(branchDiff U * branchDiff V * p.symmetric) -
    branchDiff U * branchMean V * p.retarded o -
    branchMean U * branchDiff V * p.reverse.retarded o.reverse

/-- The four contour assignments sum to the symmetric term and the response
in the selected time direction. No conjugacy condition on the amplitudes is needed. -/
lemma sum_eq_response (U V : Branch → ℂ) (o : TimeOrder) (p : Pair) :
    (∑ b : Branch, ∑ a : Branch, b.phase * V b *
      (a.phase * (U a * contourPropagator false o a b p))) = response U V o p := by
  rcases o with ⟨o⟩
  cases o <;>
    simp [Branch.sum_eq, Branch.phase, InIn.phase, contourPropagator_boson, propagator,
      forward, backward, response, branchDiff, branchMean, Pair.symmetric, Pair.retarded,
      Pair.reverse, TimeOrder.reverse] <;>
    ring_nf <;> simp [I_sq] <;> ring

/-- Reindex the scalar propagator for use as the internal line of `exchange`. -/
def contourLine (order : ℝ → ℝ → TimeOrder) (P : ℝ → ℝ → Pair) : Line :=
  fun a b t s => contourPropagator false (order t s) ⟨a⟩ ⟨b⟩ (P t s)

/-- Combine the four separately integrated branches into a single integral.
Only integrability of the original terms is required. -/
lemma exchange_eq_response (μ ν : Measure ℝ) (U V : Center)
    (order : ℝ → ℝ → TimeOrder) (P : ℝ → ℝ → Pair)
    (hi : ∀ a b, Integrable (exchangeTerm U V (contourLine order P) a b) (μ.prod ν)) :
    exchange μ ν U V (contourLine order P) =
      ∫ z, response (fun a => U a.isForward z.1) (fun b => V b.isForward z.2)
        (order z.1 z.2) (P z.1 z.2) ∂μ.prod ν := by
  rw [exchange_eq_integral_sum μ ν U V _ hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [← sum_eq_response]
  simp only [Fintype.sum_bool, Branch.sum_eq]
  rfl

end QFT.InIn
