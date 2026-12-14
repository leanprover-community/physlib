/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Scalar.Graph
public import PhyslibAlpha.QFT.InIn.Kernel
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Scalar graphs on the closed time path

Assign a branch sum and a time integral to labelled Wick graphs.

## i. Overview

The perturbative input is a finite sum of real local monomials. At order n the
ordered choices are divided by n!. External indices label fixed momenta, with
the overall momentum delta function removed. The bulk mode data may depend on
the whole graph for momentum routing. Time labels are converted to physical
time before testing the ordering.

## ii. Key results

- `treeOrder_one` reduces a single monomial insertion to two branches.
- `treeOrder_two` accounts for both insertion branches and the Dyson factorial.

## iii. Table of contents

- A. Contour kernels
- B. Perturbative order

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open MeasureTheory Complex QFT.Scalar
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.InIn

variable {n : ℕ}

/-!
## A. Contour kernels
-/

/-- Scalar kernels with derivative and species labels. -/
abbrev Rules (n : ℕ) := Kernel Field n

/-- Compatibility projection for scalar computations using the general expansion. -/
abbrev Rules.kernel (R : Rules n) : Kernel Field n := R

/-- Boolean indexing of the commuting contour kernel. -/
def edgeValue (R : Rules n) (G : Graph n) (b : Fin n → Bool) (t : Fin n → ℝ) :=
  R.edge (fun _ => false) G (Branch.mk ∘ b) t

/-- The scalar boundary pair is supplied in vertex-observable order. -/
@[simp] lemma edgeValue_boundary (R : Rules n) (G : Graph n) (b : Fin n → Bool)
    (t : Fin n → ℝ) (j i : ℕ) (v : Fin n) (f g : Field) :
    R.edge (fun _ => false) G (Branch.mk ∘ b) t j (.boundary i v f g) =
      let w := R.boundary i f g (t v)
      propagator false (b v) true w.greater w.lesser := by
  simp only [Kernel.edge, contourPropagator, gradedPropagator, Function.comp_apply]
  cases b v <;> rfl

/-- Scalar internal lines compare physical times and retain the routing index. -/
@[simp] lemma edgeValue_bulk (R : Rules n) (G : Graph n) (b : Fin n → Bool)
    (t : Fin n → ℝ) (j : ℕ) (v u : Fin n) (f g : Field) :
    R.edge (fun _ => false) G (Branch.mk ∘ b) t j (.bulk v u f g) =
      let w := R.bulk G j v u f g (t v) (t u)
      propagator (decide (R.time (t u) < R.time (t v))) (b v) (b u) w.greater w.lesser := rfl

/-- Product of all external contractions and internal propagators. -/
def lineProduct (R : Rules n) (G : Graph n) (b : Fin n → Bool) (t : Fin n → ℝ) :=
  (G.mapIdx (edgeValue R G b t)).prod

/-- Contribution at fixed branches, times and loop momenta. -/
def loopIntegrand (ℓ : ℕ) (ext : List Field) (V : Fin n → Monomial) (R : Rules n)
    (b : Fin n → Bool) (t : Fin n → ℝ) :=
  (∏ v, phase (b v) * (V v).coefficient (t v)) *
    ((loopGraphs ℓ (word ext V)).map (fun G => lineProduct R G b t)).sum

/-- Tree integrand at fixed branches and times. -/
def integrand (ext : List Field) (V : Fin n → Monomial) (R : Rules n) :=
  loopIntegrand 0 ext V R

/-!
## B. Perturbative order
-/

variable {α : Type} [MeasurableSpace α]

/-- Joint SK sum and integral for prescribed loop order. The chart variable
carries times and independent loop momenta. The line index in the bulk rule
distinguishes parallel propagators. -/
def loopOrder {ι : Type} [Fintype ι] (ℓ : ℕ) (L : ι → Monomial) (ext : List Field)
    (R : α → Rules n) (μ : Measure α) (t : α → Fin n → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ choice : Fin n → ι, ∑ b : Fin n → Bool,
    ∫ x, loopIntegrand ℓ ext (L ∘ choice) (R x) b (t x) ∂μ

/-- The regulated connected tree contribution for a fixed ordered list of vertices.
A time chart allows independent vertex times and real cutoffs in a common measure. -/
def contribution (ext : List Field) (V : Fin n → Monomial) (R : Rules n)
    (μ : Measure α) (t : α → Fin n → ℝ) :=
  ∑ b : Fin n → Bool, ∫ x, integrand ext V R b (t x) ∂μ

/-- Order n of the scalar SK Wick expansion for a finite interaction density.
The user specifies a measure and time chart for the n labelled insertions. -/
def treeOrder {ι : Type} [Fintype ι] (L : ι → Monomial) (ext : List Field)
    (R : Rules n) (μ : Measure α) (t : α → Fin n → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ choice : Fin n → ι, contribution ext (L ∘ choice) R μ t

lemma treeOrder_eq {ι : Type} [Fintype ι] (L : ι → Monomial) (ext : List Field)
    (R : Rules n) (μ : Measure α) (t : α → Fin n → ℝ) :
    treeOrder L ext R μ t = loopOrder 0 L ext (fun _ => R) μ t := rfl

lemma treeOrder_one (V : Monomial) (ext : List Field) (R : Rules 1)
    (μ : Measure ℝ) :
    treeOrder (fun _ : Unit => V) ext R μ (fun x _ => x) =
      ∑ b : Bool, ∫ x, integrand ext (fun _ => V) R (fun _ => b) (fun _ => x) ∂μ := by
  simp only [treeOrder, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique,
    contribution, Function.comp_def]
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm _).symm

lemma treeOrder_two (V : Monomial) (ext : List Field) (R : Rules 2)
    (μ : Measure ℝ) (ν : Measure ℝ) :
    treeOrder (fun _ : Unit => V) ext R (μ.prod ν) (fun p => ![p.1,p.2]) =
    (2 : ℂ)⁻¹ * ∑ a : Bool, ∑ b : Bool,
      ∫ p, integrand ext (fun _ => V) R ![a,b] ![p.1,p.2] ∂μ.prod ν := by
  simp only [treeOrder, Nat.factorial, mul_one,
    Fintype.sum_unique, contribution, Function.comp_def]
  congr 1
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (finTwoArrowEquiv Bool).symm _).symm

end QFT.InIn
