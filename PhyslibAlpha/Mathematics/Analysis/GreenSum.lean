/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.Green

/-!
# Superposition of driven waves

## i. Overview

Combine finitely many sources for the same second-order operator. The solution
and its velocity share the same coefficients. Each boundary projection is
linear, so the two homogeneous corrections can be summed separately.

## ii. Key results

- `Driven.superpose` combines the equations with complex weights.
- `Driven.sub_mul` subtracts a multiple of a reference wave.
- `reconstruct_sum` retains both sets of endpoint data in the integral solution.

## iii. Table of contents

- A. Linear combinations
- B. Endpoint projections

## iv. References

- Mathlib, `HasDerivAt.fun_sum`.
-/

open Set
@[expose] public noncomputable section
namespace VariationOfParameters

/-!
## A. Linear combinations
-/

variable {ι : Type*} {s : Set ℝ} {P Q u du v dv : ℝ → ℂ}
  {F y dy : ι → ℝ → ℂ} {a b : ℝ}

/-- Linear combination with coefficients independent of time. -/
def superpose (t : Finset ι) (c : ι → ℂ) (Y : ι → ℝ → ℂ) (x : ℝ) :=
  ∑ i ∈ t, c i * Y i x

/-- Superposition for a common differential operator with different sources. -/
lemma Driven.superpose (t : Finset ι) (c : ι → ℂ)
    (h : ∀ i ∈ t, Driven s P Q (F i) (y i) (dy i)) :
    Driven s P Q (superpose t c F) (superpose t c y) (superpose t c dy) := by
  constructor
  · intro x hx
    exact HasDerivAt.fun_sum fun i hi => ((h i hi).d x hx).const_mul (c i)
  · intro x hx
    apply (HasDerivAt.fun_sum fun i hi => ((h i hi).dd x hx).const_mul (c i)).congr_deriv
    simp only [VariationOfParameters.superpose, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Subtracting a multiple of a reference wave changes its source by the same multiple. -/
lemma Driven.sub_mul {G H g dg h dh : ℝ → ℂ}
    (hg : Driven s P Q G g dg) (hh : Driven s P Q H h dh) (z : ℂ) :
    Driven s P Q (fun x => G x - z * H x) (fun x => g x - z * h x)
      (fun x => dg x - z * dh x) := by
  have pick : ∀ i : Bool, i ∈ Finset.univ → Driven s P Q (if i then G else H)
      (if i then g else h) (if i then dg else dh) := by
    intro i _
    cases i
    · exact hh
    · exact hg
  have split (p q : ℝ → ℂ) : VariationOfParameters.superpose Finset.univ
      (fun i : Bool => if i then 1 else -z) (fun i => if i then p else q) =
      fun x => p x - z * q x := by
    funext x
    simp [VariationOfParameters.superpose, sub_eq_add_neg]
  simpa only [split] using
    Driven.superpose Finset.univ (fun i : Bool => if i then 1 else -z)
      (F := fun i => if i then G else H) (y := fun i => if i then g else h)
      (dy := fun i => if i then dg else dh) pick

/-!
## B. Endpoint projections
-/

/-- The signed Wronskian of a superposition against a fixed wave. -/
lemma wronskian_superpose (t : Finset ι) (c : ι → ℂ) (y dy : ι → ℝ → ℂ)
    (v dv : ℝ → ℂ) (x : ℝ) :
    signedWronskian (superpose t c y) (superpose t c dy) v dv x =
      ∑ i ∈ t, c i * signedWronskian (y i) (dy i) v dv x := by
  simp only [signedWronskian, superpose, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Reconstruct the integral for the combined source, keeping the endpoint
corrections for each individual particular solution. -/
lemma reconstruct_sum (t : Finset ι) (c A B : ι → ℂ)
    (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0)
    (hF : ∀ i ∈ t, ContinuousOn (F i) s) (hy : ∀ i ∈ t, Driven s P Q (F i) (y i) (dy i))
    (x : ℝ) (hx : x ∈ s) :
    let W := signedWronskian u du v dv
    let f := fun z => superpose t c F z / W z
    let L := left a (∑ i ∈ t, c i * A i) v f
    let R := right b (∑ i ∈ t, c i * B i) u f
    let C := ∑ i ∈ t, c i * (A i - signedWronskian (y i) (dy i) v dv a / W a)
    let D := ∑ i ∈ t, c i * (B i + signedWronskian (y i) (dy i) u du b / W b)
    combine u v L R x = superpose t c y x + u x * C + v x * D ∧
    combine du dv L R x = superpose t c dy x + du x * C + dv x * D := by
  have hf : ContinuousOn (superpose t c F) s :=
    continuousOn_finsetSum _ fun i hi => continuousOn_const.mul (hF i hi)
  have e := reconstruct hc ha hb hu hv hw hf (Driven.superpose t c hy)
    (∑ i ∈ t, c i * A i) (∑ i ∈ t, c i * B i) x hx
  simpa only [wronskian_superpose, Finset.sum_div, mul_sub, mul_add, ← mul_div_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] using e

end VariationOfParameters
