/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Data.Nat.Choose.Multinomial
public import Physlib.SpaceAndTime.Space.Module

/-!
# The Gaussian kernel on `Space d` is positive semi-definite

## i. Overview

For an integrable `ρ` on `Space d` and `s > 0` the quadratic form of the Gaussian kernel is
nonnegative: `0 ≤ ∫∫ ρ(x) ρ(y) exp (-s ‖x - y‖²) dx dy`. The proof writes the Gaussian kernel
as a convolution square, which turns the quadratic form into the integral of a square.

## ii. Key results

- `integral_gaussian_mul_gaussian_eq` : the convolution of two Gaussians is a Gaussian.
- `integral_mul_mul_exp_nonneg` : the Gaussian kernel is positive semi-definite.

## iii. Table of contents

- A. The convolution of two Gaussians
- B. Positivity of the Gaussian quadratic form

## iv. References

- None.
-/

@[expose] public section

noncomputable section

namespace PhyslibAlpha.NewtonianPotential

open MeasureTheory Space

variable {d : ℕ}

/-!

## A. The convolution of two Gaussians

-/

/-- The convolution of two Gaussians is a Gaussian:
`∫ exp (-α ‖x - w‖²) exp (-β ‖w - y‖²) dw = (π / (α + β))^(d/2) exp (-αβ/(α + β) ‖x - y‖²)`
in `Space d`. -/
lemma integral_gaussian_mul_gaussian_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x y : Space d) :
    ∫ w : Space d, Real.exp (-(α * ‖x - w‖ ^ 2)) * Real.exp (-(β * ‖w - y‖ ^ 2)) =
      (Real.pi / (α + β)) ^ (d / 2 : ℝ) * Real.exp (-(α * β / (α + β) * ‖x - y‖ ^ 2)) := by
  have hαβ : 0 < α + β := by positivity
  set m : Space d := (α / (α + β)) • x + (β / (α + β)) • y with hm
  have key : ∀ w : Space d, Real.exp (-(α * ‖x - w‖ ^ 2)) * Real.exp (-(β * ‖w - y‖ ^ 2)) =
      Real.exp (-(α + β) * ‖w - m‖ ^ 2) * Real.exp (-(α * β / (α + β) * ‖x - y‖ ^ 2)) := by
    intro w
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have h1 : x - w = (β / (α + β)) • (x - y) - (w - m) := by
      rw [hm]
      match_scalars <;> field_simp <;> ring
    have h2 : w - y = (α / (α + β)) • (x - y) + (w - m) := by
      rw [hm]
      match_scalars <;> field_simp <;> ring
    rw [h1, h2, norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_left]
    simp only [Real.norm_eq_abs, abs_of_pos (div_pos hβ hαβ), abs_of_pos (div_pos hα hαβ)]
    field_simp
    ring
  simp_rw [key]
  rw [integral_mul_const]
  congr 1
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space d) (b := α + β) hαβ
  rw [Space.finrank_eq_dim] at h
  rw [← integral_sub_right_eq_self (fun w : Space d => Real.exp (-(α + β) * ‖w‖ ^ 2)) m] at h
  rw [h]

/-!

## B. Positivity of the Gaussian quadratic form

-/

/-- A Gaussian is integrable on `Space d`. -/
lemma integrable_exp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : Space d => Real.exp (-b * ‖w‖ ^ 2)) := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space d) (b := b)
    (by simpa using hb) 0 0).norm.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The Gaussian kernel is positive semi-definite on integrable functions:
`0 ≤ ∫∫ ρ(x) ρ(y) exp (-s ‖x - y‖²) dx dy` for `s > 0`. -/
lemma integral_mul_mul_exp_nonneg {ρ : Space d → ℝ} (hρ : Integrable ρ) {s : ℝ} (hs : 0 < s) :
    0 ≤ ∫ p : Space d × Space d, ρ p.1 * ρ p.2 * Real.exp (-(s * ‖p.1 - p.2‖ ^ 2)) := by
  set c : ℝ := (Real.pi / (4 * s)) ^ (d / 2 : ℝ) with hc
  have hcpos : 0 < c := by positivity
  let E : Space d → Space d → ℝ := fun x w => Real.exp (-(2 * s * ‖x - w‖ ^ 2))
  have hE : ∀ x y : Space d, Real.exp (-(s * ‖x - y‖ ^ 2)) = c⁻¹ * ∫ w, E x w * E w y := by
    intro x y
    rw [integral_gaussian_mul_gaussian_eq (by positivity) (by positivity),
      show 2 * s + 2 * s = 4 * s by ring, show 2 * s * (2 * s) / (4 * s) = s by field_simp; ring,
      ← hc, inv_mul_cancel_left₀ hcpos.ne']
  let G : Space d × Space d → Space d → ℝ := fun p w => (ρ p.1 * E p.1 w) * (ρ p.2 * E w p.2)
  have hGint : Integrable (Function.uncurry G) ((volume.prod volume).prod volume) := by
    have hk : Integrable (fun w : Space d => Real.exp (-(2 * s) * ‖w‖ ^ 2)) :=
      integrable_exp_neg_mul_norm_sq (by positivity)
    have hf : Integrable (fun p : Space d × Space d => |ρ p.1| * |ρ p.2|) (volume.prod volume) :=
      Integrable.mul_prod hρ.norm hρ.norm
    have hE1 : Continuous fun q : (Space d × Space d) × Space d => E q.1.1 q.2 := by
      simp only [E]; fun_prop
    have hE2 : Continuous fun q : (Space d × Space d) × Space d => E q.2 q.1.2 := by
      simp only [E]; fun_prop
    have hmeasG : AEStronglyMeasurable (Function.uncurry G) ((volume.prod volume).prod volume) :=
      (hρ.1.comp_fst.comp_fst.mul hE1.aestronglyMeasurable).mul
        (hρ.1.comp_snd.comp_fst.mul hE2.aestronglyMeasurable)
    refine Integrable.mono' (g := fun q : (Space d × Space d) × Space d =>
      |ρ q.1.1| * |ρ q.1.2| * Real.exp (-(2 * s) * ‖q.2 - q.1.1‖ ^ 2)) ?_
      hmeasG (Filter.Eventually.of_forall fun q => ?_)
    · have hc3 : Continuous fun q : (Space d × Space d) × Space d =>
          Real.exp (-(2 * s) * ‖q.2 - q.1.1‖ ^ 2) := by fun_prop
      rw [integrable_prod_iff (by simpa only [Real.norm_eq_abs, Pi.mul_def] using
        (hρ.1.norm.comp_fst.comp_fst.mul hρ.1.norm.comp_snd.comp_fst).mul hc3.aestronglyMeasurable)]
      refine ⟨Filter.Eventually.of_forall fun p => by
        simpa using (hk.comp_sub_right p.1).const_mul (|ρ p.1| * |ρ p.2|), ?_⟩
      have : (fun p : Space d × Space d =>
          ∫ w, ‖|ρ p.1| * |ρ p.2| * Real.exp (-(2 * s) * ‖w - p.1‖ ^ 2)‖) =
          fun p => (|ρ p.1| * |ρ p.2|) * ∫ w : Space d, Real.exp (-(2 * s) * ‖w‖ ^ 2) := by
        funext p
        simp only [norm_mul, Real.norm_eq_abs, abs_abs, Real.abs_exp]
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun w : Space d => Real.exp (-(2 * s) * ‖w‖ ^ 2)) p.1]
      rw [this]
      exact hf.mul_const _
    · simp only [Function.uncurry, G, E, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have hB : Real.exp (-(2 * s * ‖q.2 - q.1.2‖ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖q.2 - q.1.2‖])
      rw [norm_sub_rev q.1.1 q.2, neg_mul]
      linarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤
        |ρ q.1.1| * |ρ q.1.2| * Real.exp (-(2 * s * ‖q.2 - q.1.1‖ ^ 2)))]
  have h1 : ∫ p : Space d × Space d, ρ p.1 * ρ p.2 * Real.exp (-(s * ‖p.1 - p.2‖ ^ 2)) =
      c⁻¹ * ∫ w, ∫ p, G p w := by
    have hsw : ∫ p, ∫ w, G p w = ∫ w, ∫ p, G p w := integral_integral_swap hGint
    rw [← hsw, ← integral_const_mul]
    congr 1 with p
    have hp : ∫ w, G p w = ρ p.1 * ρ p.2 * ∫ w, E p.1 w * E w p.2 := by
      rw [← integral_const_mul]
      congr 1 with w
      simp only [G]
      ring
    rw [hp, hE]
    ring
  have h2 : ∀ w : Space d, ∫ p, G p w = (∫ x, ρ x * E x w) ^ 2 := by
    intro w
    have h := integral_prod_mul (μ := (volume : Measure (Space d)))
      (ν := (volume : Measure (Space d))) (fun x => ρ x * E x w) (fun y => ρ y * E w y)
    rw [sq]
    rw [show (∫ y, ρ y * E y w) = ∫ y, ρ y * E w y from by
      congr 1 with y
      simp only [E]
      rw [norm_sub_rev]] at *
    exact h
  rw [h1]
  simp_rw [h2]
  exact mul_nonneg (inv_nonneg.2 hcpos.le) (integral_nonneg fun w => sq_nonneg _)

end PhyslibAlpha.NewtonianPotential
