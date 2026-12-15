/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Mixed
public import PhyslibAlpha.Mathematics.Analysis.Green

/-!
# Mixed propagators on a finite time interval

## i. Overview

Write the greater contraction as u(x)v(t) and the lesser as v(x)u(t).
The coordinate increases towards the future for `rev = false` and towards
the past for `rev = true`, as for x = −τ. The density J includes all time
weights and excludes the contour phase. Both branches use ordinary positive
Lebesgue measure on the window. The Wronskian uses coordinate derivatives.

## ii. Key results

- `split` identifies the homogeneous term from the opposite branch.
- `reconstruct` includes both endpoint projections.
- `equation` differentiates the integrated leg and gives its local source.

## iii. Table of contents

- A. Ordered and unordered contractions
- B. Moving integration limits
- C. Contact source

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2), Eq. (74). [ref: chen2017]
-/

open Set MeasureTheory Complex VariationOfParameters
@[expose] public noncomputable section
namespace QFT.InIn.MixedEquation

/-!
## A. Ordered and unordered contractions
-/

/-- Line and insertion at the second endpoint. -/
def kernel (rev : Bool) (u v : ℝ → ℂ) (J : Center) (c d : Bool) (x t : ℝ) : ℂ :=
  propagator (if rev then decide (x < t) else decide (t < x)) c d
    (u x * v t) (v x * u t) * J d t

/-- Mode multiplying the integral over t ≤ x. Interchange u and v for t ≥ x. -/
def wave (rev c : Bool) (u v : ℝ → ℂ) := if rev = c then v else u

/-- Signed density on one branch. -/
def weight (J : Center) (c : Bool) (t : ℝ) := phase c * J c t

variable {s : Set ℝ} {a b x : ℝ} {u v du dv P Q : ℝ → ℂ} {J : Center}

lemma same_branch (rev c : Bool) (u v : ℝ → ℂ) (J : Center) (x t : ℝ) :
    let U := wave rev c u v
    let V := wave rev c v u
    phase c * kernel rev u v J c c x t =
      if x < t then V x * (U t * weight J c t) else U x * (V t * weight J c t) := by
  rcases lt_trichotomy x t with h | h | h
  · cases rev <;> cases c <;>
      simp [kernel, propagator, wave, weight, h, h.not_gt, mul_left_comm, mul_comm, mul_assoc]
  · subst t
    cases rev <;> cases c <;>
      simp [kernel, propagator, wave, weight, mul_left_comm, mul_comm, mul_assoc]
  · cases rev <;> cases c <;>
      simp [kernel, propagator, wave, weight, h, h.not_gt, mul_left_comm, mul_comm, mul_assoc]

lemma opposite_branch (rev c : Bool) (u v : ℝ → ℂ) (J : Center) (x t : ℝ) :
    phase (!c) * kernel rev u v J c (!c) x t =
      wave true c u v x * (wave true c v u t * weight J (!c) t) := by
  cases c <;> simp [kernel, propagator, wave, weight, mul_left_comm, mul_comm, mul_assoc]

private lemma wave_continuous (hu : ContinuousOn u s) (hv : ContinuousOn v s) (rev c : Bool) :
    ContinuousOn (wave rev c u v) s := by
  unfold wave
  split <;> assumption

/-- Equal-time matching makes the phased integrand continuous even across the split. -/
lemma continuous (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hJ : ∀ d, ContinuousOn (J d) s) (rev c d : Bool) (x : ℝ) :
    ContinuousOn (fun t => phase d * kernel rev u v J c d x t) s := by
  have hw (i : Bool) : ContinuousOn (weight J i) s := continuousOn_const.mul (hJ i)
  by_cases h : d = c
  · subst d
    simp_rw [same_branch]
    apply ContinuousOn.if
    · intro t ht
      have e : x = t := frontier_lt_subset_eq continuous_const continuous_id ht.2
      rw [e, mul_left_comm]
    · exact (continuousOn_const.mul ((wave_continuous hu hv rev c).mul (hw c))).mono
        inter_subset_left
    · exact (continuousOn_const.mul ((wave_continuous hv hu rev c).mul (hw c))).mono
        inter_subset_left
  · have e : d = !c := by cases c <;> cases d <;> simp_all
    rw [e]
    simp_rw [opposite_branch]
    exact continuousOn_const.mul ((wave_continuous hv hu true c).mul (hw (!c)))

/-- Each unphased branch can be integrated on the window. -/
lemma integrable (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hJ : ∀ d, ContinuousOn (J d) (Icc a b)) (rev c d : Bool) (x : ℝ) :
    Integrable (kernel rev u v J c d x) (volume.restrict (Ioc a b)) := by
  have h := (continuous hu hv hJ rev c d x).integrableOn_Icc (μ := volume)
  have hp : phase d ≠ 0 := by cases d <;> simp [phase]
  have hi := (h.mono_set Ioc_subset_Icc_self).const_mul (phase d)⁻¹
  simpa only [inv_mul_cancel_left₀ hp] using hi

/-!
## B. Moving integration limits
-/

/-- Coefficient of the mode contributed by the other branch. -/
def opposite (a b : ℝ) (u v : ℝ → ℂ) (J : Center) (c : Bool) :=
  ∫ t in a..b, wave true c v u t * weight J (!c) t

/-- Split the two branch integrals, including both endpoints. -/
lemma split (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hJ : ∀ d, ContinuousOn (J d) (Icc a b)) (rev c : Bool) (hx : x ∈ Icc a b) :
    let U := wave rev c u v
    let V := wave rev c v u
    let C := opposite a b u v J c
    mixed (volume.restrict (Ioc a b)) (kernel rev u v J) c x =
      combine U V (left a (if rev then C else 0) V (weight J c))
        (right b (if rev then 0 else C) U (weight J c)) x := by
  intro U V C
  let f := fun d t => phase d * kernel rev u v J c d x t
  have h : ContinuousOn (f c) (Icc a b) := continuous hu hv hJ rev c c x
  have hl : IntervalIntegrable (f c) volume a x :=
    (h.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hr : IntervalIntegrable (f c) volume x b :=
    (h.mono (by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1)).intervalIntegrable
  have l : (∫ t in a..x, f c t) = U x * ∫ t in a..x, V t * weight J c t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    simp only [f, same_branch, ite_eq_right (not_lt.mpr ht.2), U, V]
  have r : (∫ t in x..b, f c t) = V x * ∫ t in x..b, U t * weight J c t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    rcases ht.1.eq_or_lt with e | e
    · subst t
      simp [f, same_branch, U, V, mul_left_comm]
    · simp [f, same_branch, U, V, e]
  have o : (∫ t in a..b, f (!c) t) = wave true c u v x * C := by
    simp only [f, opposite_branch, intervalIntegral.integral_const_mul, C, opposite]
  have m : mixed (volume.restrict (Ioc a b)) (kernel rev u v J) c x =
      (∫ t in a..b, f c t) + ∫ t in a..b, f (!c) t := by
    simp only [mixed, Fintype.sum_bool, intervalIntegral.integral_of_le (hx.1.trans hx.2), f]
    cases c <;> simp [add_comm]
  rw [m, ← intervalIntegral.integral_add_adjacent_intervals hl hr, l, r, o]
  cases rev <;> cases c <;> simp [combine, left, right, U, V, wave] <;> ring

/-!
## C. Contact source
-/

/-- Local source. Reversing the coordinate reverses the jump in the derivative.
Reversing the contour branch changes both the jump and the insertion phase. -/
def source (rev : Bool) (u du v dv : ℝ → ℂ) (J : Center) (c : Bool) (x : ℝ) :=
  (if rev then -I else I) * signedWronskian u du v dv x * J c x

/-- The derivative jump on the diagonal times the signed insertion. -/
lemma jump (rev c : Bool) (u du v dv : ℝ → ℂ) (J : Center) (x : ℝ) :
    signedWronskian (wave rev c u v) (wave rev c du dv)
      (wave rev c v u) (wave rev c dv du) x * weight J c x =
    source rev u du v dv J c x := by
  cases rev <;> cases c <;> simp [source, signedWronskian, wave, weight, phase] <;> ring

/-- Differentiate only the external modes in the split integral. -/
def velocity (a b : ℝ) (rev : Bool) (u du v dv : ℝ → ℂ) (J : Center) (c : Bool) :=
  let C := opposite a b u v J c
  combine (wave rev c du dv) (wave rev c dv du)
    (left a (if rev then C else 0) (wave rev c v u) (weight J c))
    (right b (if rev then 0 else C) (wave rev c u v) (weight J c))

private lemma normalized (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0)
    (f : ℝ → ℂ) (A B : ℂ) (x : ℝ) (hx : x ∈ s) :
    let W := signedWronskian u du v dv
    let g := fun t => W t * f t / W t
    left a A v g x = left a A v f x ∧ right b B u g x = right b B u f x := by
  intro W g
  have e (t : ℝ) (ht : t ∈ s) : g t = f t := mul_div_cancel_left₀ _ (hw t ht)
  unfold left right
  constructor
  · exact congrArg (A + ·) (intervalIntegral.integral_congr fun t ht =>
      congrArg (v t * ·) (e t (hc.uIcc_subset ha hx ht)))
  · exact congrArg (B + ·) (intervalIntegral.integral_congr fun t ht =>
      congrArg (u t * ·) (e t (hc.uIcc_subset hx hb ht)))

private lemma weighted (hs : IsOpen s) (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0)
    {f : ℝ → ℂ} (hf : ContinuousOn f s) (A B : ℂ) :
    let L := left a A v f
    let R := right b B u f
    Driven s P Q (fun t => signedWronskian u du v dv t * f t)
      (combine u v L R) (combine du dv L R) := by
  intro L R
  have cw : ContinuousOn (signedWronskian u du v dv) s := fun t ht =>
    (hu.wronskian hv t ht).continuousAt.continuousWithinAt
  have h := drivenSolution hs hc ha hb hu hv hw (F := fun t => signedWronskian u du v dv t * f t)
    (cw.mul hf) A B
  have e := normalized hc ha hb hw f A B
  constructor
  · intro x hx
    have d := h.d x hx
    simp only [combine, (e x hx).1, (e x hx).2] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with t ht
    simp only [combine, (e t ht).1, (e t ht).2, L, R]
  · intro x hx
    have d := h.dd x hx
    simp only [combine, (e x hx).1, (e x hx).2] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with t ht
    simp only [combine, (e t ht).1, (e t ht).2, L, R]

private lemma basis (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0) (rev c : Bool) :
    Free s P Q (wave rev c u v) (wave rev c du dv) ∧
    Free s P Q (wave rev c v u) (wave rev c dv du) ∧
    ∀ t ∈ s, signedWronskian (wave rev c u v) (wave rev c du dv)
      (wave rev c v u) (wave rev c dv du) t ≠ 0 := by
  unfold wave
  split_ifs
  · exact ⟨hv, hu, fun t ht => sub_ne_zero.mpr (sub_ne_zero.mp (hw t ht)).symm⟩
  · exact ⟨hu, hv, hw⟩

/-- The mixed leg solves the forced equation in the interior of the window. -/
lemma equation (hs : IsOpen s) (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0)
    (hJ : ∀ d, ContinuousOn (J d) s) (rev c : Bool) :
    Driven (Ioo a b) P Q (source rev u du v dv J c)
      (mixed (volume.restrict (Ioc a b)) (kernel rev u v J) c)
      (velocity a b rev u du v dv J c) := by
  have cu : ContinuousOn u s := fun t ht => (hu.d t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn v s := fun t ht => (hv.d t ht).continuousAt.continuousWithinAt
  have sub := hc.out ha hb
  have e {t : ℝ} := split (x := t) (cu.mono sub) (cv.mono sub) (fun d => (hJ d).mono sub) rev c
  obtain ⟨hU, hV, hW⟩ := basis hu hv hw rev c
  have hf : ContinuousOn (weight J c) s := continuousOn_const.mul (hJ c)
  let C := opposite a b u v J c
  have h := weighted hs hc ha hb hU hV hW hf (if rev then C else 0) (if rev then 0 else C)
  constructor
  · intro x hx
    apply (h.d x (sub (Ioo_subset_Icc_self hx))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact e (Ioo_subset_Icc_self ht)
  · intro x hx
    rw [e (Ioo_subset_Icc_self hx), ← jump]
    exact h.dd x (sub (Ioo_subset_Icc_self hx))

/-- Reconstruct the mixed leg and its velocity from a particular solution
and the two endpoint projections. The homogeneous coefficients include the
opposite branch at the endpoint corresponding to the physical future. -/
lemma reconstruct (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0)
    (hJ : ∀ d, ContinuousOn (J d) s) (rev c : Bool) {y dy : ℝ → ℂ}
    (hy : Driven s P Q (source rev u du v dv J c) y dy) (hx : x ∈ Icc a b) :
    let U := wave rev c u v
    let V := wave rev c v u
    let dU := wave rev c du dv
    let dV := wave rev c dv du
    let W := signedWronskian U dU V dV
    let C := opposite a b u v J c
    let A := (if rev then C else 0) - signedWronskian y dy V dV a / W a
    let B := (if rev then 0 else C) + signedWronskian y dy U dU b / W b
    mixed (volume.restrict (Ioc a b)) (kernel rev u v J) c x =
      y x + U x * A + V x * B ∧
    velocity a b rev u du v dv J c x = dy x + dU x * A + dV x * B := by
  intro U V dU dV W C A B
  obtain ⟨hU, hV, hW⟩ := basis hu hv hw rev c
  have cu : ContinuousOn u s := fun t ht => (hu.d t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn v s := fun t ht => (hv.d t ht).continuousAt.continuousWithinAt
  have sub := hc.out ha hb
  rw [split (cu.mono sub) (cv.mono sub) (fun d => (hJ d).mono sub) rev c hx]
  have cw : ContinuousOn W s := fun t ht => (hU.wronskian hV t ht).continuousAt.continuousWithinAt
  have hf : ContinuousOn (weight J c) s := continuousOn_const.mul (hJ c)
  rw [show source rev u du v dv J c = (fun t => W t * weight J c t) from
    funext fun t => (jump rev c u du v dv J t).symm] at hy
  have h := VariationOfParameters.reconstruct hc ha hb hU hV hW (F := fun t => W t * weight J c t)
    (cw.mul hf) hy (if rev then C else 0) (if rev then 0 else C) x (sub hx)
  have e := normalized hc ha hb hW (weight J c) (if rev then C else 0) (if rev then 0 else C)
    x (sub hx)
  simp only [W, U, V, dU, dV, combine, e.1, e.2] at h
  exact h

end QFT.InIn.MixedEquation
