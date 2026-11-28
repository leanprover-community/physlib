/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.SpaceAndTime.Space.Norm.Basic
public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
/-!

# A family of smooth cutoffs on `Space d`

## i. Overview

A fixed smooth bump function `unitBump` on `Space d` equals `1` on the closed unit ball and
vanishes outside the ball of radius `2`. The rescaled functions `cutoff R x = unitBump (x / R)`
are smooth, compactly supported, between `0` and `1`, equal to `1` on the ball of radius `R`,
and tend to `1` pointwise as `R → ∞`. Their Laplacian `Δ` is `R⁻²` times the Laplacian of
`unitBump` at `x / R`, which vanishes for `‖x‖ < R`. They are used to integrate by parts
against functions that do not decay fast enough for an integration by parts on all of space.

## ii. Key results

- `unitBump` : the fixed bump function.
- `cutoff` : the rescaled cutoff `x ↦ unitBump (x / R)`.
- `laplacian_cutoff` : the Laplacian of the cutoff scales like `R⁻²`.
- `laplacian_unitBump_eq_zero` : the Laplacian of `unitBump` vanishes on the open unit ball.
- `tendsto_cutoff` : `cutoff R x → 1` as `R → ∞`.

## iii. Table of contents

- A. The cutoff family

## iv. References

- None.

-/

@[expose] public section

noncomputable section

namespace Space

open Filter Topology

variable {d : ℕ}

/-!

## A. The cutoff family

-/

/-- A fixed smooth bump function on `Space d`, equal to `1` on the closed unit ball and supported
in the ball of radius `2`. -/
def unitBump : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff `x ↦ χ(x / R)` built from `unitBump`. -/
def cutoff (R : ℝ) (x : Space d) : ℝ := unitBump (R⁻¹ • x)

/-- The cutoff is smooth of every order. -/
lemma contDiff_cutoff {n : ℕ∞} (R : ℝ) : ContDiff ℝ n (cutoff (d := d) R) :=
  unitBump.contDiff.comp (contDiff_const_smul R⁻¹)

/-- The cutoff is continuous. -/
@[fun_prop]
lemma continuous_cutoff (R : ℝ) : Continuous (cutoff (d := d) R) :=
  (contDiff_cutoff (n := 0) R).continuous

/-- For `R ≠ 0` the cutoff has compact support. -/
lemma hasCompactSupport_cutoff {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (cutoff (d := d) R) :=
  unitBump.hasCompactSupport.comp_smul (inv_ne_zero hR)

/-- The cutoff is nonnegative. -/
lemma cutoff_nonneg (R : ℝ) (x : Space d) : 0 ≤ cutoff R x := unitBump.nonneg

/-- The cutoff is at most `1`. -/
lemma cutoff_le_one (R : ℝ) (x : Space d) : cutoff R x ≤ 1 := unitBump.le_one

/-- The cutoff equals `1` on the closed ball of radius `R`. -/
lemma cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : Space d} (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  refine unitBump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  exact (inv_mul_le_one₀ hR).mpr hx

/-- The Laplacian of `unitBump` is continuous. -/
lemma continuous_laplacian_unitBump : Continuous (Δ (unitBump : Space d → ℝ)) := by
  rw [laplacian_eq_sum_snd_deriv]
  simp only [deriv_eq_fderiv_fun]
  exact continuous_finsetSum _ fun i _ =>
    ((((unitBump.contDiff (n := 2)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The Laplacian of `unitBump` has compact support. -/
lemma hasCompactSupport_laplacian_unitBump :
    HasCompactSupport (Δ (unitBump : Space d → ℝ)) := by
  rw [laplacian_eq_sum_snd_deriv]
  simp only [deriv_eq_fderiv_fun]
  simpa only [Finset.sum_fn] using HasCompactSupport.finset_sum (s := Finset.univ) fun i _ =>
    (unitBump.hasCompactSupport.fderiv_apply ℝ (basis i)).fderiv_apply ℝ (basis i)

/-- The Laplacian of `unitBump` vanishes on the open unit ball. -/
lemma laplacian_unitBump_eq_zero {y : Space d} (hy : ‖y‖ < 1) :
    Δ (unitBump : Space d → ℝ) y = 0 :=
  laplacian_eq_zero_of_eventuallyEq_const (a := 1) <| by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with w hw
    exact unitBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)

/-- The Laplacian of the cutoff is `R⁻² (Δ unitBump)(x / R)`. -/
lemma laplacian_cutoff (R : ℝ) (x : Space d) :
    Δ (cutoff R) x = R⁻¹ ^ 2 * Δ (unitBump : Space d → ℝ) (R⁻¹ • x) :=
  laplacian_comp_smul _ R⁻¹ x <|
    ((unitBump.contDiff (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero _

/-- The cutoff tends to `1` pointwise as `R → ∞`. -/
lemma tendsto_cutoff (x : Space d) :
    Tendsto (fun R : ℝ => cutoff R x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max ‖x‖ 1)] with R hR
  exact (cutoff_eq_one (one_pos.trans_le ((le_max_right _ _).trans hR))
    ((le_max_left _ _).trans hR)).symm

end Space
