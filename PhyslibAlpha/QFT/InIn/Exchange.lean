/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhyslibAlpha.QFT.InIn.Mixed

/-!
# Two scalar vertices connected by one line

Reduce a two-vertex amplitude to a single dressed vertex.

## i. Overview

The measures carry real integration weights. Vertex functions contain Lagrangian
couplings and external legs, without branch factors. A charged field may require
summing both orientations before taking the imaginary part.

## ii. Key results

- `exchange_eq_attach` integrates the first vertex at fixed second branch.
- `exchange_eq_im` pairs the branches when the line obeys reversal symmetry.

## iii. Table of contents

- A. Internal line and vertex weights
- B. Reduction at fixed regulator
- C. Exchange with branch labels

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open MeasureTheory Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Internal line and vertex weights
-/

/-- Internal scalar line, indexed by endpoint branches and times in that order. -/
abbrev Line := Bool → Bool → ℝ → ℝ → ℂ

/-- Integrand for one branch assignment of an exchange graph. -/
def exchangeTerm (U V : Center) (D : Line) (a b : Bool) (p : ℝ × ℝ) : ℂ :=
  phase b * V b p.2 * (phase a * (U a p.1 * D a b p.1 p.2))

/-- Attach one integrated vertex to a specified branch of the second vertex. -/
def attach (μ : Measure ℝ) (U : Center) (D : Line) : Center :=
  mixed μ (fun b a y x => U a x * D a b x y)

/-- Unordered double integral over the four choices of contour branches. -/
def exchange (μ ν : Measure ℝ) (U V : Center) (D : Line) : ℂ :=
  ∑ b : Bool, ∑ a : Bool, ∫ p, exchangeTerm U V D a b p ∂μ.prod ν

/-!
## B. Reduction at fixed regulator
-/

/-- Combine the four branch assignments at fixed times before integrating.
This step requires integrability of each term but no relation between the two orientations. -/
lemma exchange_eq_integral_sum (μ ν : Measure ℝ) (U V : Center) (D : Line)
    (hi : ∀ a b, Integrable (exchangeTerm U V D a b) (μ.prod ν)) :
    exchange μ ν U V D =
      ∫ z, ∑ b : Bool, ∑ a : Bool, exchangeTerm U V D a b z ∂μ.prod ν := by
  unfold exchange
  simp_rw [← integral_finsetSum _ (fun a _ => hi a _)]
  rw [← integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ => hi a b))]

/-- Move the first vertex inside the remaining time integral. -/
lemma exchange_eq_attach (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (U V : Center) (D : Line)
    (hi : ∀ a b, Integrable (exchangeTerm U V D a b) (μ.prod ν)) :
    exchange μ ν U V D = ∑ b : Bool, ∫ y, phase b * V b y * attach μ U D b y ∂ν := by
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [integral_prod_symm _ (hi _ b)]
  rw [← integral_finsetSum _ (fun a _ => (hi a b).integral_prod_right)]
  simp only [exchangeTerm, integral_const_mul, attach, mixed, Finset.mul_sum]

/-- Reduction to one imaginary part for a neutral internal line or a sum
of orientations closed under simultaneous branch reversal. -/
lemma exchange_eq_im (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (U V : Center) (D : Line)
    (hi : ∀ a b, Integrable (exchangeTerm U V D a b) (μ.prod ν))
    (hu : ∀ a x, U (!a) x = conj (U a x))
    (hv : ∀ y, V false y = conj (V true y))
    (hd : ∀ a x y, D (!a) false x y = conj (D a true x y)) :
    exchange μ ν U V D = ↑(-2 * (∫ y, V true y * attach μ U D true y ∂ν).im) := by
  have ha (y : ℝ) : attach μ U D false y = conj (attach μ U D true y) := by
    apply mixed_flip
    intro a z x
    rw [hu, hd, map_mul]
  rw [exchange_eq_attach μ ν U V D hi, Fintype.sum_bool]
  simp_rw [mul_assoc, integral_const_mul, ha, hv, ← map_mul, integral_conj]
  exact phase_pair _

/-- Split the two left-vertex branches into an unordered term and a commutator
supported where the integrated vertex is later. The ordering is physical time. -/
lemma left_split (later : Bool) (F G : ℂ) :
    F * propagator later true true G (conj G) -
      conj F * propagator later false true G (conj G) =
    ↑(2 * (F * conj G).im) * I + (if later then F * (G - conj G) else 0) := by
  rw [← sub_conj, map_mul, starRingEnd_self_apply]
  cases later <;> simp [propagator]; ring

/-!
## C. Exchange with branch labels
-/

namespace Contour

/-- One assignment of endpoint branches to the vertices of the exchange. -/
def exchangeTerm (U V : Center) (D : Line) (a b : Branch) (p : ℝ × ℝ) : ℂ :=
  b.phase * V b p.2 * (a.phase * (U a p.1 * D a b p.1 p.2))

/-- Integrate out the first vertex with the second endpoint held fixed. -/
def attach (μ : Measure ℝ) (U : Center) (D : Line) : Center :=
  mixed μ (fun b a y x => U a x * D a b x y)

/-- Sum the four branch assignments with independent time measures. -/
def exchange (μ ν : Measure ℝ) (U V : Center) (D : Line) : ℂ :=
  ∑ b : Branch, ∑ a : Branch, ∫ p, exchangeTerm U V D a b p ∂μ.prod ν

/-- Reindex both vertices in the scalar branch table. -/
lemma exchange_eq (μ ν : Measure ℝ) (U V : Center) (D : Line) :
    exchange μ ν U V D =
      InIn.exchange μ ν (fun a => U ⟨a⟩) (fun b => V ⟨b⟩) (fun i j => D ⟨i⟩ ⟨j⟩) := by
  simp only [exchange, Branch.sum_eq, InIn.exchange, Fintype.sum_bool]
  rfl

/-- Reduce the double integral by attaching the first vertex to the second. -/
lemma exchange_eq_attach (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (U V : Center) (D : Line)
    (hi : ∀ a b, Integrable (exchangeTerm U V D a b) (μ.prod ν)) :
    exchange μ ν U V D = ∑ b : Branch, ∫ y, b.phase * V b y * attach μ U D b y ∂ν := by
  rw [exchange_eq, InIn.exchange_eq_attach _ _ _ _ _ (fun a b => hi ⟨a⟩ ⟨b⟩)]
  simp only [Branch.sum_eq, Fintype.sum_bool, attach, mixed_eq]
  rfl

/-- Reversal symmetry reduces the exchange to the forward imaginary part. -/
lemma exchange_eq_im (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (U V : Center) (D : Line)
    (hi : ∀ a b, Integrable (exchangeTerm U V D a b) (μ.prod ν))
    (hu : ∀ a x, U a.flip x = conj (U a x))
    (hv : ∀ y, V .backward y = conj (V .forward y))
    (hd : ∀ a x y, D a.flip .backward x y = conj (D a .forward x y)) :
    exchange μ ν U V D =
      ↑(-2 * (∫ y, V .forward y * attach μ U D .forward y ∂ν).im) := by
  rw [exchange_eq, InIn.exchange_eq_im _ _ _ _ _ (fun a b => hi ⟨a⟩ ⟨b⟩)
    (fun a => hu ⟨a⟩) hv (fun a => hd ⟨a⟩)]
  simp only [attach, mixed_eq]
  rfl

/-- Split the forward attachment into an unordered term and a commutator. -/
lemma left_split (o : TimeOrder) (F G : ℂ) :
    F * contourPropagator false o .forward .forward ⟨G, conj G⟩ -
      conj F * contourPropagator false o .backward .forward ⟨G, conj G⟩ =
    ↑(2 * (F * conj G).im) * I + (if o.firstLater then F * (G - conj G) else 0) :=
  InIn.left_split o.firstLater F G

end Contour

end QFT.InIn
