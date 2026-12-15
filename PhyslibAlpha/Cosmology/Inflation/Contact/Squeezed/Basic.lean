/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhyslibAlpha.Cosmology.Inflation.Contact.Basic

/-!
# Squeezed signal from a pair of massive branches

Control the error in extracting a logarithmic oscillation from a contact bispectrum.

## i. Overview

Separate the soft external leg into two conjugate powers and a remainder.
A hard kernel K contains the other legs, the scale factor and a fixed regulator.
Only its two moments and an integrable bound on the discarded terms are required.
This allows an estimate after integration even if a local small-argument expansion
of the leg alone does not control the far end of the contour.

## ii. Key results

- `signal_eq` gives the phase and amplitude of the integrated massive pair.
- `shape_error` propagates a pointwise error bound through the integral.
- `bispectrum_error` bounds the difference from the squeezed bispectrum template.

## iii. Table of contents

- A. Complex powers and moments
- B. Integrated signal
- C. Remainder bounds

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S4.SS1),
  Eqs. (46)–(52). [ref: wang2026]
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace Cosmology.Inflation.Squeezed

/-!
## A. Complex powers and moments
-/

/-- Massive late-time power x^(3/2+iρ) on the positive real axis. -/
def branch (ρ x : ℝ) : ℂ :=
  ↑(x ^ (3 / 2 : ℝ)) * exp (↑(ρ * Real.log x) * I)

lemma continuousOn_branch (ρ : ℝ) : ContinuousOn (branch ρ) (Ioi 0) := by
  have hr := (continuousOn_id' (Ioi (0 : ℝ))).rpow_const (p := (3 / 2 : ℝ))
    (fun _ _ => Or.inr (by norm_num))
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono (fun _ hx => (mem_Ioi.mp hx).ne')
  exact (continuous_ofReal.comp_continuousOn hr).mul
    (((continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hlog)).mul continuousOn_const).cexp)

/-- The two conjugate contributions to the mixed leg. -/
def soft (ρ : ℝ) (C : ℂ) (x : ℝ) : ℂ :=
  C * branch ρ x + conj (C * branch ρ x)

/-- Hard moment difference J₊ − J₋* for an arbitrary remaining kernel. -/
def moment (K : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  (∫ x in Ioi 0, K x * branch ρ x) - conj (∫ x in Ioi 0, K x * conj (branch ρ x))

/-- Real amplitude with its logarithmic phase. Here A is the product C J. -/
def oscillation (ρ c : ℝ) (A : ℂ) : ℝ := ‖A‖ * Real.sin (ρ * Real.log c + arg A)

lemma branch_mul (ρ : ℝ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    branch ρ (c * x) = branch ρ c * branch ρ x := by
  simp only [branch, Real.mul_rpow hc.le hx.le, Real.log_mul hc.ne' hx.ne', mul_add,
    ofReal_add, ofReal_mul, add_mul, Complex.exp_add]
  ring

lemma branch_im (ρ c : ℝ) (A : ℂ) :
    (branch ρ c * A).im = c ^ (3 / 2 : ℝ) * oscillation ρ c A := by
  have e : branch ρ c * A =
      ↑(c ^ (3 / 2 : ℝ) * ‖A‖) * exp (↑(ρ * Real.log c + arg A) * I) := by
    conv => lhs; rhs; rw [← norm_mul_exp_arg_mul_I A]
    rw [ofReal_add, add_mul, Complex.exp_add, ofReal_mul]
    unfold branch
    ring
  rw [e, mul_im, ofReal_im, ofReal_re, exp_ofReal_mul_I_im]
  unfold oscillation
  ring

/-!
## B. Integrated signal
-/

variable {ρ c : ℝ} {K : ℝ → ℂ}

/-- The two hard moments are taken separately at a common regulator. -/
structure Moments (K : ℝ → ℂ) (ρ : ℝ) : Prop where
  /-- Absolute convergence with the positive-frequency power. -/
  plus : IntegrableOn (fun x => K x * branch ρ x) (Ioi 0)
  /-- Absolute convergence with its conjugate. -/
  minus : IntegrableOn (fun x => K x * conj (branch ρ x)) (Ioi 0)

lemma soft_eq (hc : 0 < c) (ρ : ℝ) (C : ℂ) (K : ℝ → ℂ) :
    (fun x => K x * soft ρ C (c * x)) =ᵐ[volume.restrict (Ioi 0)]
      fun x => C * branch ρ c * (K x * branch ρ x) +
        conj (C * branch ρ c) * (K x * conj (branch ρ x)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [soft, branch_mul ρ hc hx, map_mul]
  ring

/-- Integrating the two massive powers yields a single phase, also when C J vanishes. -/
lemma signal_eq (hc : 0 < c) (h : Moments K ρ) (C : ℂ) :
    IntegrableOn (fun x => K x * soft ρ C (c * x)) (Ioi 0) ∧
    (∫ x in Ioi 0, K x * soft ρ C (c * x)).im =
      c ^ (3 / 2 : ℝ) * oscillation ρ c (C * moment K ρ) := by
  have hp := Integrable.const_mul h.plus (C * branch ρ c)
  have hm := Integrable.const_mul h.minus (conj (C * branch ρ c))
  refine ⟨(hp.add hm).congr (soft_eq hc ρ C K).symm, ?_⟩
  rw [integral_congr_ae (soft_eq hc ρ C K), integral_add hp hm, integral_const_mul,
    integral_const_mul, ← branch_im]
  simp only [moment, add_im, map_mul, mul_im, mul_re, conj_im, conj_re, sub_im, sub_re]
  ring

/-!
## C. Remainder bounds
-/

/-- A weighted pointwise remainder propagates through the imaginary part of the
integral. A common D over an interval of ratios gives an O(c²) estimate. -/
lemma shape_error (hc : 0 < c) (h : Moments K ρ) (C : ℂ) (T : ℝ → ℂ) (D : ℝ → ℝ)
    (ht : IntegrableOn (fun x => K x * T (c * x)) (Ioi 0))
    (hd : IntegrableOn D (Ioi 0))
    (he : ∀ᵐ x ∂volume.restrict (Ioi 0),
      ‖K x‖ * ‖T (c * x) - soft ρ C (c * x)‖ ≤ c^2 * D x) :
    |(∫ x in Ioi 0, K x * T (c * x)).im -
      c ^ (3 / 2 : ℝ) * oscillation ρ c (C * moment K ρ)| ≤ c^2 * ∫ x in Ioi 0, D x := by
  obtain ⟨hs, eq⟩ := signal_eq hc h C
  rw [← eq, ← sub_im, ← integral_sub ht hs, ← integral_const_mul]
  apply (abs_im_le_norm _).trans
  apply norm_integral_le_of_norm_le (Integrable.const_mul hd _)
  filter_upwards [he] with x hx
  rwa [← mul_sub, norm_mul]

/-- Hard part of the equal-momentum pair with the de Sitter time measure. -/
def hard (T W : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ)⁻¹ ^ 4 * W x * T x ^ 2

/-- Error on the full branch-summed isosceles contact diagram. The leading term
has envelope c^(-3/2) and the error is bounded by a constant divided by c. -/
lemma bispectrum_error {H k : ℝ} (hH : 0 < H) (hk : 0 < k) (hc : 0 < c)
    (g : ℝ) (T W : ℝ → ℂ) (C : ℂ) (D : ℝ → ℝ) (h : Moments (hard T W) ρ)
    (ht : IntegrableOn (fun x => hard T W x * T (c * x)) (Ioi 0))
    (hd : IntegrableOn D (Ioi 0))
    (he : ∀ᵐ x ∂volume.restrict (Ioi 0),
      ‖hard T W x‖ * ‖T (c * x) - soft ρ C (c * x)‖ ≤ c^2 * D x) :
    let A := -2 * g * H^2 / k^6
    |(Contact.bispectrum H k c g T W).re -
      A / c ^ (3 / 2 : ℝ) * oscillation ρ c (C * moment (hard T W) ρ)| ≤
      |A| / c * ∫ x in Ioi 0, D x := by
  intro A
  have u := shape_error hc h C T D ht hd he
  have e : c ^ (3 / 2 : ℝ) * c ^ (3 / 2 : ℝ) = c ^ 3 := by
    rw [← Real.rpow_add hc]
    norm_num
  have v : A / c ^ (3 / 2 : ℝ) = A / c^3 * c ^ (3 / 2 : ℝ) := by
    rw [← e]
    field_simp
  have ht' := ht
  simp only [hard, mul_assoc] at ht'
  rw [Contact.bispectrum_eq hH hk hc g T W (by simpa only [mul_assoc] using ht'), ofReal_re,
    ← div_div, v, mul_assoc (A / c^3)]
  rw [show -2 * g * H^2 / k^6 = A from rfl]
  simp only [hard, mul_assoc] at u ⊢
  rw [← mul_sub, abs_mul, abs_div, abs_pow, abs_of_pos hc]
  convert mul_le_mul_of_nonneg_left u (show 0 ≤ |A| / c^3 by positivity) using 1
  field_simp

end Cosmology.Inflation.Squeezed
