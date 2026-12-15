/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.Green

/-!
# Boundary terms at an outer vertex

## i. Overview

Two mixed lines with the same source can differ by a homogeneous correction
from their inner integration boundaries. Its coefficients are independent
of the outer time. After summing the branches, two field samples suffice
to verify that both coefficients vanish as the inner cutoffs are removed.
The same limits control insertions of the field and its time derivative.

## ii. Key results

- `of_driven` extracts both coefficients from endpoint Wronskians.
- `coherent` adds branch amplitudes before taking limits.
- `of_pointwise` obtains coefficient limits from convergence of the field.
- `window` and `weighted` test the two lines on a fixed interval or measurable set.

## iii. Table of contents

- A. Endpoint coefficients
- B. Testing at the outer vertex

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for Primordial
  Perturbations](https://arxiv.org/pdf/1703.10166v2), Eq. (74). [ref: chen2017]
-/

open Set Filter MeasureTheory VariationOfParameters
open scoped Topology
@[expose] public noncomputable section
namespace QFT.InIn.BoundaryLimit

/-!
## A. Endpoint coefficients
-/

variable {ι : Type*} {f : Filter ι} {s : Set ℝ} {P Q u du v dv : ℝ → ℂ}
  {g dg h dh F : ι → ℝ → ℂ} {A B : ι → ℂ}

/-- Both insertions use the same pair of coefficients at each cutoff. -/
def Correction (s : Set ℝ) (u du v dv : ℝ → ℂ) (g dg h dh : ι → ℝ → ℂ)
    (A B : ι → ℂ) : Prop :=
  ∀ i x, x ∈ s → g i x - h i x = u x * A i + v x * B i ∧
    dg i x - dh i x = du x * A i + dv x * B i

/-- Moving inner endpoints may be chosen independently of the outer test interval. -/
lemma of_driven (hc : OrdConnected s) {a b : ι → ℝ} (ha : ∀ i, a i ∈ s) (hb : ∀ i, b i ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0) (hF : ∀ i, ContinuousOn (F i) s)
    (hg : ∀ i, Driven s P Q (F i) (g i) (dg i)) (hh : ∀ i, Driven s P Q (F i) (h i) (dh i)) :
    let W := signedWronskian u du v dv
    Correction s u du v dv g dg h dh
      (fun i => (signedWronskian (g i) (dg i) v dv (a i) -
        signedWronskian (h i) (dh i) v dv (a i)) / W (a i))
      (fun i => (signedWronskian (h i) (dh i) u du (b i) -
        signedWronskian (g i) (dg i) u du (b i)) / W (b i)) :=
  fun i => difference hc (ha i) (hb i) hu hv hw (hF i) (hg i) (hh i)

/-- Sum with complex phases. Each branch may retain a nonzero endpoint term. -/
lemma coherent {κ : Type*} (t : Finset κ) (c : κ → ℂ)
    {G dG H dH : κ → ι → ℝ → ℂ} {L R : κ → ι → ℂ}
    (he : ∀ k ∈ t, Correction s u du v dv (G k) (dG k) (H k) (dH k) (L k) (R k)) :
    let sum := fun (y : κ → ι → ℝ → ℂ) i x => ∑ k ∈ t, c k * y k i x
    Correction s u du v dv (sum G) (sum dG) (sum H) (sum dH)
      (fun i => ∑ k ∈ t, c k * L k i) (fun i => ∑ k ∈ t, c k * R k i) := by
  intro sum i x hx
  simp only [sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · exact Finset.sum_congr rfl fun k hk => by linear_combination c k * (he k hk i x hx).1
  · exact Finset.sum_congr rfl fun k hk => by linear_combination c k * (he k hk i x hx).2

/-- A nonzero Wronskian at one interior time gives a second independent field sample. -/
lemma independent {x : ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (hu : HasDerivAt u (du x) x) (hv : HasDerivAt v (dv x) x)
    (hw : signedWronskian u du v dv x ≠ 0) :
    ∃ y ∈ s, u y * v x - v y * u x ≠ 0 := by
  by_contra! h
  apply hw
  exact ((hu.mul_const (v x)).sub (hv.mul_const (u x))).unique
    ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds hx) h))

/-- Pointwise convergence of the field suffices even for a velocity insertion. -/
lemma of_pointwise (e : Correction s u du v dv g dg h dh A B)
    {x : ℝ} (hs : IsOpen s) (hx : x ∈ s) (hu : HasDerivAt u (du x) x)
    (hv : HasDerivAt v (dv x) x) (hw : signedWronskian u du v dv x ≠ 0)
    (ht : ∀ y ∈ s, Tendsto (fun i => g i y - h i y) f (𝓝 0)) :
    Tendsto A f (𝓝 0) ∧ Tendsto B f (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := independent hs hx hu hv hw
  let D := u y * v x - v y * u x
  have l := (((ht y hy).mul_const (v x)).sub ((ht x hx).mul_const (v y))).div_const D
  have r := (((ht x hx).mul_const (u y)).sub ((ht y hy).mul_const (u x))).div_const D
  simp only [zero_mul, sub_zero, zero_div] at l r
  constructor
  · apply l.congr
    intro i
    rw [(e i y hy).1, (e i x hx).1, div_eq_iff hn]
    ring
  · apply r.congr
    intro i
    rw [(e i y hy).1, (e i x hx).1, div_eq_iff hn]
    ring

/-!
## B. Testing at the outer vertex
-/

variable {μ : Measure ℝ} {t : Set ℝ} {W : ℝ → ℂ}

/-- Integrate the correction itself. Only the two weighted modes need be integrable,
even on a half-line where the individual lines may have divergent integrals. -/
lemma error (ht : MeasurableSet t) (hs : t ⊆ s)
    (he : ∀ i x, x ∈ s → g i x - h i x = u x * A i + v x * B i)
    (hA : Tendsto A f (𝓝 0)) (hB : Tendsto B f (𝓝 0))
    (hu : IntegrableOn (fun x => W x * u x) t μ)
    (hv : IntegrableOn (fun x => W x * v x) t μ) :
    (∀ i, IntegrableOn (fun x => W x * (g i x - h i x)) t μ) ∧
    Tendsto (fun i => ∫ x in t, W x * (g i x - h i x) ∂μ) f (𝓝 0) := by
  have eq (i : ι) : EqOn (fun x => W x * u x * A i + W x * v x * B i)
      (fun x => W x * (g i x - h i x)) t := by
    intro x hx
    dsimp only
    rw [he i x (hs hx), mul_add, ← mul_assoc, ← mul_assoc]
  have l := (hA.const_mul (∫ x in t, W x * u x ∂μ)).add
    (hB.const_mul (∫ x in t, W x * v x ∂μ))
  simp only [mul_zero, add_zero] at l
  constructor
  · intro i
    exact ((hu.mul_const (A i)).add (hv.mul_const (B i))).congr
      (ae_restrict_of_forall_mem ht (eq i))
  · apply l.congr
    intro i
    rw [← integral_mul_const, ← integral_mul_const,
      ← integral_add (hu.mul_const _) (hv.mul_const _)]
    exact setIntegral_congr_fun ht (eq i)

private lemma sub_integrals (ht : MeasurableSet t) (hs : t ⊆ s)
    (he : ∀ i x, x ∈ s → g i x - h i x = u x * A i + v x * B i)
    (hA : Tendsto A f (𝓝 0)) (hB : Tendsto B f (𝓝 0))
    (hu : IntegrableOn (fun x => W x * u x) t μ)
    (hv : IntegrableOn (fun x => W x * v x) t μ)
    (hh : ∀ i, IntegrableOn (fun x => W x * h i x) t μ) :
    Tendsto (fun i => (∫ x in t, W x * g i x ∂μ) - (∫ x in t, W x * h i x ∂μ)) f (𝓝 0) := by
  obtain ⟨hi, l⟩ := error ht hs he hA hB hu hv
  apply l.congr
  intro i
  rw [eq_sub_iff_add_eq, ← integral_add (hi i) (hh i)]
  apply setIntegral_congr_fun ht
  intro x _
  dsimp only
  ring

/-- Test the two lines separately on a measurable set. Integrability of the weighted
reference line and free basis suffices, with no common majorant over the cutoffs. -/
lemma weighted (ht : MeasurableSet t) (hs : t ⊆ s)
    (e : Correction s u du v dv g dg h dh A B)
    (hA : Tendsto A f (𝓝 0)) (hB : Tendsto B f (𝓝 0))
    (hu : IntegrableOn (fun x => W x * u x) t μ)
    (hv : IntegrableOn (fun x => W x * v x) t μ)
    (hdu : IntegrableOn (fun x => W x * du x) t μ)
    (hdv : IntegrableOn (fun x => W x * dv x) t μ)
    (hh : ∀ i, IntegrableOn (fun x => W x * h i x) t μ)
    (hdh : ∀ i, IntegrableOn (fun x => W x * dh i x) t μ) :
    Tendsto (fun i => (∫ x in t, W x * g i x ∂μ) - (∫ x in t, W x * h i x ∂μ)) f (𝓝 0) ∧
    Tendsto (fun i => (∫ x in t, W x * dg i x ∂μ) - (∫ x in t, W x * dh i x ∂μ)) f (𝓝 0) :=
  ⟨sub_integrals ht hs (fun i x hx => (e i x hx).1) hA hB hu hv hh,
   sub_integrals ht hs (fun i x hx => (e i x hx).2) hA hB hdu hdv hdh⟩

/-- On any oriented compact window an integrable weight is enough. -/
lemma window {a b : ℝ} (hs : uIcc a b ⊆ s) (hW : IntervalIntegrable W μ a b)
    (e : Correction s u du v dv g dg h dh A B)
    (hA : Tendsto A f (𝓝 0)) (hB : Tendsto B f (𝓝 0))
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hh : ∀ i, Driven s P Q (F i) (h i) (dh i)) :
    Tendsto (fun i => (∫ x in a..b, W x * g i x ∂μ) - (∫ x in a..b, W x * h i x ∂μ))
      f (𝓝 0) ∧
    Tendsto (fun i => (∫ x in a..b, W x * dg i x ∂μ) - (∫ x in a..b, W x * dh i x ∂μ))
      f (𝓝 0) := by
  have ai {y : ℝ → ℂ} (hy : ContinuousOn y s) :=
    (hW.mul_continuousOn (hy.mono hs)).def'
  obtain ⟨l, r⟩ := weighted (measurableSet_uIoc) (uIoc_subset_uIcc.trans hs) e hA hB
    (ai fun x hx => (hu.d x hx).continuousAt.continuousWithinAt)
    (ai fun x hx => (hv.d x hx).continuousAt.continuousWithinAt)
    (ai fun x hx => (hu.dd x hx).continuousAt.continuousWithinAt)
    (ai fun x hx => (hv.dd x hx).continuousAt.continuousWithinAt)
    (fun i => ai fun x hx => ((hh i).d x hx).continuousAt.continuousWithinAt)
    (fun i => ai fun x hx => ((hh i).dd x hx).continuousAt.continuousWithinAt)
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, ← smul_sub]
  simpa only [smul_zero] using
    And.intro (l.const_smul (if a ≤ b then 1 else -1 : ℝ))
      (r.const_smul (if a ≤ b then 1 else -1 : ℝ))

end QFT.InIn.BoundaryLimit
