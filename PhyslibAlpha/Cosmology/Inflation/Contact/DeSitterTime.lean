/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Physlib.Cosmology.FLRW.DeSitter
public import PhyslibAlpha.Cosmology.Inflation.Contact.Basic

/-!
# Conformal time for de Sitter contact diagrams

Connect the contact vertex to the expanding FLRW solution in Physlib.

## i. Overview

The origin of conformal time is fixed at future infinity. Its negative is
the positive integration variable u in the contact kernel. The Hubble rate follows
from the existing de Sitter solution. All times use the convention dτ = dt/a.

## ii. Key results

- `deriv_deSitterConformalTime` proves the conformal clock equation.
- `tendsto_deSitterConformalTime` verifies its future boundary condition.
- `kernel_deSitterConformalTime` identifies the volume factor as the fourth power of a.

## iii. Table of contents

- A. Conformal clock
- B. Interaction volume

## iv. References

- Physlib, `deSitterScaleFactor` and `hubbleConstant_deSitterScaleFactor`.
- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](
  https://arxiv.org/html/2607.14891v2#S4), contact integral in Sec. 4. [ref: wang2026]
-/

open Real Time Filter
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Contact
open Cosmology.FLRW.FriedmannEquation

/-!
## A. Conformal clock
-/

/-- Conformal time on the expanding branch with the origin at future infinity. -/
def deSitterConformalTime (a₀ Λ : ℝ) (c : SpeedOfLight) (t : Time) : ℝ :=
  -exp (-(√(Λ / 3) * (c : ℝ) * t.val)) / (a₀ * (√(Λ / 3) * (c : ℝ)))

variable {a₀ Λ : ℝ} {c : SpeedOfLight}

/-- The clock satisfies dτ/dt = 1/a for the expanding scale factor. -/
lemma deriv_deSitterConformalTime (ha : 0 < a₀) (hΛ : 0 < Λ) (t : Time) :
    ∂ₜ (deSitterConformalTime a₀ Λ c) t = (deSitterScaleFactor a₀ 1 Λ c t)⁻¹ := by
  let H := √(Λ / 3) * (c : ℝ)
  have hp : 0 < H := mul_pos (sqrt_pos.mpr (by positivity)) c.val_pos
  apply deriv_eq_of_hasDerivAt
  apply (((((hasDerivAt_id' t.val).const_mul H).neg).exp).neg.div_const (a₀ * H)).congr_deriv
  simp only [deSitterScaleFactor, one_mul, mul_one, Pi.neg_apply, Real.exp_neg]
  unfold H at *
  field_simp

/-- Zero conformal time corresponds to the infinite future of the expanding patch. -/
lemma tendsto_deSitterConformalTime (hΛ : 0 < Λ) (a₀ : ℝ) :
    Tendsto (fun t : ℝ => deSitterConformalTime a₀ Λ c ⟨t⟩) atTop (𝓝 0) := by
  have hp := mul_pos (sqrt_pos.mpr (div_pos hΛ (by norm_num : (0 : ℝ) < 3))) c.val_pos
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hp))
  simpa [deSitterConformalTime] using! he.neg.div_const (a₀ * (√(Λ / 3) * (c : ℝ)))

/-!
## B. Interaction volume
-/

/-- The expanding FLRW scale factor in the positive coordinate u = −τ. -/
lemma inv_hubbleConstant_mul_neg_deSitterConformalTime (ha : 0 < a₀) (hΛ : 0 < Λ) (t : Time) :
    let a := deSitterScaleFactor a₀ 1 Λ c
    (hubbleConstant a t * -deSitterConformalTime a₀ Λ c t)⁻¹ = a t := by
  intro a
  have hp := c.val_pos
  dsimp only [a, deSitterConformalTime]
  rw [hubbleConstant_deSitterScaleFactor ha.ne', Real.exp_neg]
  simp only [deSitterScaleFactor, one_mul]
  field_simp

/-- In the contact integrand the combination 1/(H u) is exactly the scale factor. -/
lemma kernel_deSitterConformalTime (ha : 0 < a₀) (hΛ : 0 < Λ) (t : Time)
    {n : ℕ} (k : ℝ) (r : Fin n → ℝ) (T : Fin n → ℝ → ℂ) (W : ℝ → ℂ) :
    let a := deSitterScaleFactor a₀ 1 Λ c
    let H := hubbleConstant a t
    let u := -deSitterConformalTime a₀ Λ c t
    kernel H k r T W u = (a t : ℂ)^4 * W (k * u) * ∏ i, leg H (k * r i) (T i) u := by
  intro a H u
  have e : (H * u)⁻¹ = a t := inv_hubbleConstant_mul_neg_deSitterConformalTime ha hΛ t
  rw [kernel, ← Complex.ofReal_inv, e]

end Cosmology.Inflation.Contact
