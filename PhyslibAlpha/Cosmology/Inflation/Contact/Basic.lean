/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhyslibAlpha.QFT.InIn.Basic

/-!
# Contact correlators in de Sitter space

Reduce a scalar contact diagram of arbitrary valence to a dimensionless shape.

## i. Overview

Write u = −τ on the positive half-line and kᵢ = k rᵢ. Each external
propagator has the scaling H² Tᵢ(kᵢu)/kᵢ³. Its profile Tᵢ may contain any
amount of quadratic mixing. A window W(k u) allows a regulator to be kept
throughout. The Hamiltonian coupling includes the vertex symmetry factor.

## ii. Key results

- `contact_eq` lifts integrability of the reduced shape and gives the full scale dependence.
- `bispectrum_eq` specializes the result to the isosceles bispectrum.
- `contact_tendsto` transports a regulated shape limit to the correlator.

## iii. Table of contents

- A. Time and momentum conventions
- B. Scale reduction
- C. The cubic shape

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S4),
  Eqs. (40)–(46). [ref: wang2026]
-/

open Complex MeasureTheory Filter Set QFT.InIn
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Contact

/-!
## A. Time and momentum conventions
-/

variable {n : ℕ}

/-- Mixed propagator with its dimensional prefactor restored. -/
def leg (H k : ℝ) (T : ℝ → ℂ) (u : ℝ) : ℂ := ↑(H^2 / k^3) * T (k * u)

/-- Product of external legs with the de Sitter volume factor and a window. -/
def kernel (H k : ℝ) (r : Fin n → ℝ) (T : Fin n → ℝ → ℂ) (W : ℝ → ℂ) (u : ℝ) :=
  (↑(H * u) : ℂ)⁻¹ ^ 4 * W (k * u) * ∏ i, leg H (k * r i) (T i) u

/-- Dimensionless shape integrand, including the x⁻⁴ volume factor. -/
def reduced (r : Fin n → ℝ) (T : Fin n → ℝ → ℂ) (W : ℝ → ℂ) (x : ℝ) :=
  (x : ℂ)⁻¹ ^ 4 * W x * ∏ i, T i (r i * x)

/-- The scale multiplying the shape after the time integration. -/
def scale (H k : ℝ) (r : Fin n → ℝ) :=
  (H^2 / k^3)^n * k^3 / H^4 / (∏ i, r i)^3

/-- Contour sum with u = −τ. This parameterization reverses the integration limits. -/
def contact (H k g : ℝ) (r : Fin n → ℝ) (T : Fin n → ℝ → ℂ) (W : ℝ → ℂ) :=
  contactSum (volume.restrict (Ioi 0)) g (kernel H k r T W)

/-!
## B. Scale reduction
-/

lemma kernel_eq {k : ℝ} (hk : 0 < k) (H : ℝ)
    (r : Fin n → ℝ) (T : Fin n → ℝ → ℂ) (W : ℝ → ℂ) (u : ℝ) :
    kernel H k r T W u = ↑(k * scale H k r) * reduced r T W (k * u) := by
  have he (i : Fin n) : leg H (k * r i) (T i) u =
      ↑(H^2 / k^3) / (r i : ℂ)^3 * T i (r i * (k * u)) := by
    simp only [leg, mul_pow, ofReal_div, ofReal_mul, ofReal_pow,
      show k * r i * u = r i * (k * u) by ring]
    ring
  simp only [kernel, he, reduced, scale, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow,
    ofReal_mul, ofReal_div, ofReal_pow, ofReal_prod, mul_inv, mul_pow]
  have h : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hu : (k : ℂ)^4 * (k : ℂ)⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h, one_pow]
  conv => lhs; rw [← one_mul (_ * _), ← hu]
  ring

/-- Absolute convergence in x implies absolute convergence in u. The two contour
integrals then reduce to a single dimensionless shape. -/
lemma contact_eq {k : ℝ} (hk : 0 < k) (H g : ℝ)
    (r : Fin n → ℝ) (T : Fin n → ℝ → ℂ) (W : ℝ → ℂ)
    (h : IntegrableOn (reduced r T W) (Ioi 0)) :
    IntegrableOn (kernel H k r T W) (Ioi 0) ∧
      contact H k g r T W =
        ↑(-2 * g * scale H k r * (∫ x in Ioi 0, reduced r T W x).im) := by
  constructor
  · simp_rw [show kernel H k r T W = _ from funext (kernel_eq hk H r T W)]
    apply Integrable.const_mul
    rw [← IntegrableOn, integrableOn_Ioi_comp_mul_left_iff _ _ hk, mul_zero]
    exact h
  · rw [contact, contactSum_eq]
    simp_rw [kernel_eq hk H, integral_const_mul, integral_comp_mul_left_Ioi _ _ hk,
      mul_zero, real_smul]
    rw [← mul_assoc, ← ofReal_mul, mul_comm k, mul_inv_cancel_right₀ hk.ne']
    simp only [mul_im, ofReal_im, ofReal_re, zero_mul, add_zero, mul_assoc]

/-- Assume the regulated shape is eventually absolutely integrable.
Convergence of the imaginary part of its integral then suffices for the correlator limit. -/
lemma contact_tendsto {α : Type*} {l : Filter α} {k : ℝ} (hk : 0 < k) (H g : ℝ)
    (r : Fin n → ℝ) (T : Fin n → ℝ → ℂ) (W : α → ℝ → ℂ) {J : ℝ}
    (h : ∀ᶠ ε in l, IntegrableOn (reduced r T (W ε)) (Ioi 0))
    (hj : Tendsto (fun ε => (∫ x in Ioi 0, reduced r T (W ε) x).im) l (𝓝 J)) :
    Tendsto (fun ε => contact H k g r T (W ε)) l (𝓝 (↑(-2 * g * scale H k r * J) : ℂ)) := by
  apply (continuous_ofReal.continuousAt.tendsto.comp
    (hj.const_mul (-2 * g * scale H k r))).congr'
  filter_upwards [h] with ε he
  exact (contact_eq hk H g r T (W ε) he).2.symm

/-!
## C. The cubic shape
-/

/-- The cubic contour sum for momenta (k, k, ck) and identical mixed legs. -/
def bispectrum (H k c g : ℝ) (T W : ℝ → ℂ) : ℂ :=
  contact H k g ![1, 1, c] (fun _ => T) W

/-- Isosceles configuration (k, k, ck) with a common mixed profile.
The variable c may be arbitrarily small and positive. -/
lemma bispectrum_eq {H k c : ℝ} (hH : 0 < H) (hk : 0 < k) (hc : 0 < c)
    (g : ℝ) (T W : ℝ → ℂ)
    (h : IntegrableOn (fun x : ℝ => (x : ℂ)⁻¹ ^ 4 * W x * (T x ^ 2 * T (c * x))) (Ioi 0)) :
    bispectrum H k c g T W =
      ofReal (-2 * g * H^2 / (k^6 * c^3) *
        (∫ x : ℝ in Ioi 0, (x : ℂ)⁻¹ ^ 4 * W x * (T x ^ 2 * T (c * x))).im) := by
  have e : reduced ![1, 1, c] (fun _ => T) W =
      fun x : ℝ => (x : ℂ)⁻¹ ^ 4 * W x * (T x ^ 2 * T (c * x)) := by
    funext x
    simp [reduced, Fin.prod_univ_three, sq]
  rw [bispectrum, (contact_eq hk H g ![1, 1, c] (fun _ => T) W (by rwa [e])).2, e]
  apply congrArg ofReal
  apply congrArg (· * _)
  simp [scale, Fin.prod_univ_three]
  field_simp

end Cosmology.Inflation.Contact
