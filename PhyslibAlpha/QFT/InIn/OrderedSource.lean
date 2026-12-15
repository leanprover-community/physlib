/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.Green
public import PhyslibAlpha.QFT.InIn.Basic

/-!
# Weak equation of an ordered propagator

## i. Overview

Use a time coordinate increasing towards the past, such as x = −kτ with k > 0.
At fixed second time t, the first field is later when x < t. The two Wightman
functions solve the free equation away from coincidence and agree at t.
Moving the differential operator onto a test wave z leaves endpoint fluxes
and a contact term proportional to the right velocity minus the left velocity.
The bilinear pairing uses the integrating factor 1/J, with J' = P J.

## ii. Key results

- `weak` gives the integral identity with both endpoint terms.
- `modes` computes the contact term on all four branch pairs from two modes.

## iii. Table of contents

- A. Green's identity across the ordering surface
- B. Mode products

## iv. References

- Qin and Xianyu, [arXiv:2301.07047](https://arxiv.org/pdf/2301.07047),
  Eqs. (52) and (98). [ref: qin2023]
-/

open Set MeasureTheory VariationOfParameters
@[expose] public noncomputable section
namespace QFT.InIn.OrderedSource

/-!
## A. Green's identity across the ordering surface
-/

/-- Continue one ordering smoothly to the entire interval. -/
def piece (later c d : Bool) (g l : ℝ → ℂ) (x : ℝ) :=
  propagator later c d (g x) (l x)

/-- Flux at an endpoint, evaluated from the specified side of coincidence. -/
def flux (later c d : Bool) (J z dz g dg l dl : ℝ → ℂ) (x : ℝ) :=
  signedWronskian z dz (piece later c d g l) (piece later c d dg dl) x / J x

/-- Apply the test wave's source F = z'' − P z' − Q z against the propagator
and subtract the oriented endpoint flux. -/
def pairing (a b t : ℝ) (c d : Bool) (J z dz F g dg l dl : ℝ → ℂ) :=
  (∫ x in a..b, F x * piece (decide (x < t)) c d g l x / J x) -
    (flux false c d J z dz g dg l dl b - flux true c d J z dz g dg l dl a)

variable {s : Set ℝ} {a b t : ℝ} {J z dz F g dg l dl P Q : ℝ → ℂ}

/-- The two pieces meet continuously. Their velocities need not agree. -/
lemma weak (hab : Icc a b ⊆ s) (ht : t ∈ Icc a b)
    (hg : Free s P Q g dg) (hl : Free s P Q l dl) (he : g t = l t)
    (hJ : ∀ x ∈ s, HasDerivAt J (P x * J x) x) (hn : ∀ x ∈ s, J x ≠ 0)
    (hz : Driven s P Q F z dz) (hF : ContinuousOn F s) (c d : Bool) :
    pairing a b t c d J z dz F g dg l dl =
      z t * (piece false c d dg dl t - piece true c d dg dl t) / J t := by
  have hp (k : Bool) : Free s P Q (piece k c d g l) (piece k c d dg dl) := by
    cases k <;> cases c <;> cases d <;> first | exact hg | exact hl
  have eq : piece true c d g l t = piece false c d g l t := by
    cases c <;> cases d <;> simp [piece, propagator, he]
  let f := fun x => F x * piece (decide (x < t)) c d g l x / J x
  have side (k : Bool) (u v : ℝ) (hs : uIcc u v ⊆ s)
      (hk : ∀ x ∈ uIcc u v, piece (decide (x < t)) c d g l x = piece k c d g l x) :
      IntervalIntegrable f volume u v ∧ (∫ x in u..v, f x) =
        flux k c d J z dz g dg l dl v - flux k c d J z dz g dg l dl u := by
    have cp : ContinuousOn (piece k c d g l) s :=
      fun x hx => ((hp k).d x hx).continuousAt.continuousWithinAt
    have cj : ContinuousOn J s := fun x hx => (hJ x hx).continuousAt.continuousWithinAt
    have hf : EqOn f (fun x => F x * piece k c d g l x / J x) (uIcc u v) :=
      fun x hx => by simp only [f, hk x hx]
    refine ⟨((((hF.mul cp).div cj hn).mono hs).congr hf).intervalIntegrable, ?_⟩
    rw [intervalIntegral.integral_congr hf]
    simpa only [zero_mul, sub_zero, flux] using
      green hs hz (hp k).driven hJ hn hF continuousOn_const
  have h₁ := side true a t (by rw [uIcc_of_le ht.1]; exact (Icc_subset_Icc_right ht.2).trans hab)
    (by
      rw [uIcc_of_le ht.1]
      intro x hx
      rcases hx.2.eq_or_lt with rfl | h
      · simpa using eq.symm
      · simp [h])
  have h₂ := side false t b (by rw [uIcc_of_le ht.2]; exact (Icc_subset_Icc_left ht.1).trans hab)
    (by
      rw [uIcc_of_le ht.2]
      intro x hx
      simp [not_lt.mpr hx.1])
  rw [pairing, ← intervalIntegral.integral_add_adjacent_intervals h₁.1 h₂.1, h₁.2, h₂.2]
  unfold flux signedWronskian
  rw [eq]
  ring

/-!
## B. Mode products
-/

private lemma scale (hg : Free s P Q g dg) (w : ℂ) :
    Free s P Q (fun x => g x * w) (fun x => dg x * w) := by
  refine ⟨fun x hx => (hg.d x hx).mul_const w, fun x hx => ?_⟩
  apply ((hg.dd x hx).mul_const w).congr_deriv
  ring

/-- For greater u(x)v(t) and lesser v(x)u(t), the ++ derivative jump is
−W, the −− jump is W and the two unordered components have no contact term. -/
lemma modes (hab : Icc a b ⊆ s) (ht : t ∈ Icc a b)
    (hu : Free s P Q g dg) (hv : Free s P Q l dl)
    (hn : ∀ x ∈ s, signedWronskian g dg l dl x ≠ 0)
    (hz : Driven s P Q F z dz) (hF : ContinuousOn F s) (c d : Bool) :
    pairing a b t c d (signedWronskian g dg l dl) z dz F
      (fun x => g x * l t) (fun x => dg x * l t)
      (fun x => l x * g t) (fun x => dl x * g t) =
      if c = d then (if c then -z t else z t) else 0 := by
  rw [weak hab ht (scale hu (l t)) (scale hv (g t)) (mul_comm _ _)
    (hu.wronskian hv) hn hz hF]
  have h := hn t (hab ht)
  unfold signedWronskian at h ⊢
  cases c <;> cases d <;> simp [piece, propagator] <;> field_simp
  ring

end QFT.InIn.OrderedSource
