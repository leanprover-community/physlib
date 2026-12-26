/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.LinearFrameTransformation.Basic

/-!

# Transformations preserving an interval

The linear transformations of time and space which preserve `t² - K |x|²` for a constant `K`.

## i. Overview

The interval `t² - K |x|²` of an event depends on a real constant `K` with the dimension of an
inverse squared velocity. For `K = 1 / c²` it is the Minkowski interval divided by `c²`. For `K = 0`
it is the square of the time. For `K < 0` it is the square of a Euclidean length on time and space.
The classification of the kinematical groups finds `K` before its sign is known, so that all cases
are treated together here.

## ii. Key results

- `LinearFrameTransformation.interval` : The interval `t² - K |x|²` of an event.
- `LinearFrameTransformation.PreservesInterval` : The transformations preserving the interval.
- `LinearFrameTransformation.PreservesInterval.exists_eq_ofIsometry` : Such a transformation is an
  isometry of space if it preserves the unit of time of a body at rest.

## iii. Table of contents

- A. The interval of an event
- B. Transformations preserving the interval
  - B.1. Products and inverses
  - B.2. Time components

## iv. References

* None.

-/

@[expose] public section

open InnerProductSpace

namespace LinearFrameTransformation

variable {d : ℕ} {K : ℝ} {L M : LinearFrameTransformation d}

/-!

## A. The interval of an event

-/

/-- The interval `t² - K |x|²` between the origin and an event. The constant `K` has the dimension
of an inverse squared velocity. -/
noncomputable def interval (K : ℝ) (p : TimeAndSpace d) : ℝ := p.1.val ^ 2 - K * ‖p.2‖ ^ 2

lemma interval_eq (K : ℝ) (p : TimeAndSpace d) :
    interval K p = p.1.val ^ 2 - K * ‖p.2‖ ^ 2 := rfl

@[simp]
lemma interval_unitTime : interval K (unitTime : TimeAndSpace d) = 1 := by
  simp [interval_eq]

lemma interval_smul (K a : ℝ) (p : TimeAndSpace d) :
    interval K (a • p) = a ^ 2 * interval K p := by
  simp only [interval_eq, Prod.smul_fst, Prod.smul_snd, norm_smul, Time.smul_real_val,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- For `K ≠ 0`, two events with the same interval and the same time have the same distance from
the origin of space. -/
lemma norm_eq_of_interval_eq (hK : K ≠ 0) {p q : TimeAndSpace d}
    (h : interval K p = interval K q) (ht : p.1.val = q.1.val) : ‖p.2‖ = ‖q.2‖ := by
  rw [interval_eq, interval_eq, ht] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact mul_left_cancel₀ hK (by linarith)

/-!

## B. Transformations preserving the interval

-/

/-- A transformation preserves the interval if it does not change the interval of any event. -/
def PreservesInterval (K : ℝ) (L : LinearFrameTransformation d) : Prop :=
  ∀ p, interval K (L p) = interval K p

namespace PreservesInterval

/-!

### B.1. Products and inverses

-/

lemma mul (hL : PreservesInterval K L) (hM : PreservesInterval K M) :
    PreservesInterval K (L * M) := fun p => (hL (M p)).trans (hM p)

lemma inv (hL : PreservesInterval K L) : PreservesInterval K L⁻¹ := fun p => by
  rw [← hL (L⁻¹ p), apply_inv_apply]

lemma ofIsometry (R : Space d ≃ₗᵢ[ℝ] Space d) : PreservesInterval K (ofIsometry R) :=
  fun p => by simp [interval_eq]

/-- A transformation preserving the interval also preserves the associated product
`t s - K ⟪x, y⟫` of two events `(t, x)` and `(s, y)`. -/
lemma mul_sub_inner (hL : PreservesInterval K L) (p q : TimeAndSpace d) :
    (L p).1.val * (L q).1.val - K * ⟪(L p).2, (L q).2⟫_ℝ =
      p.1.val * q.1.val - K * ⟪p.2, q.2⟫_ℝ := by
  have h1 := hL (p + q)
  have h2 := hL p
  have h3 := hL q
  simp only [interval_eq, map_add, Prod.fst_add, Prod.snd_add, Time.add_val,
    norm_add_sq_real] at h1 h2 h3
  linarith

/-!

### B.2. Time components

-/

/-- The time of an event in the new frame, in terms of the motion of the new frame as seen from the
original one. -/
lemma fst_apply (hL : PreservesInterval K L) (p : TimeAndSpace d) :
    (L p).1.val = p.1.val * (L⁻¹ unitTime).1.val - K * ⟪p.2, (L⁻¹ unitTime).2⟫_ℝ := by
  have h := hL.mul_sub_inner p (L⁻¹ unitTime)
  rw [apply_inv_apply] at h
  simpa using h

/-- A transformation preserving the interval and its inverse have the same time dilation
factor. -/
lemma inv_unitTime_fst (hL : PreservesInterval K L) :
    (L⁻¹ unitTime).1.val = (L unitTime).1.val := by
  simpa using (hL.fst_apply unitTime).symm

lemma sq_sub_eq_one (hL : PreservesInterval K L) :
    (L unitTime).1.val ^ 2 - K * ‖(L unitTime).2‖ ^ 2 = 1 := by
  rw [← interval_eq, hL, interval_unitTime]

/-- For `K ≠ 0`, a transformation which preserves the interval and the unit of time of a body at
rest is an isometry of space. -/
lemma exists_eq_ofIsometry (hK : K ≠ 0) (hL : PreservesInterval K L)
    (h0 : L unitTime = unitTime) :
    ∃ R : Space d ≃ₗᵢ[ℝ] Space d, L = LinearFrameTransformation.ofIsometry R := by
  have h1 : ∀ x : Space d, (L (0, x)).1.val = 0 := fun x => by
    have h := hL.mul_sub_inner (0, x) unitTime
    rw [h0] at h
    simpa using h
  refine LinearFrameTransformation.exists_eq_ofIsometry h0
    (fun x => Time.ext ((h1 x).trans Time.zero_val.symm)) fun x =>
      norm_eq_of_interval_eq hK (hL (0, x)) ((h1 x).trans Time.zero_val.symm)

end PreservesInterval

end LinearFrameTransformation
