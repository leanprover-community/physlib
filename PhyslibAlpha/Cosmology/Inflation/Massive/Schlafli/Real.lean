/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Boundary

/-!
# Real-time field from the Schläfli kernel

## i. Overview

Multiply the boundary value by the conformal power and rescale the
argument by the comoving momentum.

## ii. Key results

- `power_deriv` differentiates the conformal prefactor.
- `free` gives the massive field equation at negative conformal time.

## iii. Table of contents

- A. Field and velocity
- B. The real-time equation

## iv. References

- NIST DLMF, [modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter Set MeasureTheory
open scoped Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive.Schlafli

/-!
## A. Field and velocity
-/

/-- Principal power of the positive conformal distance to the future boundary. -/
def power (z : ℂ) : ℝ → ℂ := fun x => ((-x:ℝ):ℂ)^z

lemma power_deriv (z : ℂ) (x : ℝ) (hx : x < 0) :
    HasDerivAt (power z) (z*power z x/x) x := by
  by_cases h : z = 0
  · unfold power; simp [h]; exact hasDerivAt_const _ _
  have p := (neg_pos.mpr hx).ne'
  apply ((hasDerivAt_ofReal_cpow_const p h).scomp x (hasDerivAt_id' x).neg).congr_deriv
  have hn := ofReal_ne_zero.mpr p
  simp only [power,cpow_sub _ _ hn,cpow_one,neg_smul,one_smul]
  rw [ofReal_neg]
  simp [div_eq_mul_inv,mul_assoc]

/-- Outgoing solution before rescaling to the canonical field convention. -/
def mode (k m : ℝ) : ℝ → ℂ := fun t => power (3/2) t * outgoing m (-k*t)

/-- Conformal-time derivative including the derivative of the time envelope. -/
def dmode (k m : ℝ) : ℝ → ℂ := fun t => power (3/2) t * factor *
    (3/2*continuation m (edge (-k*t))/t + speed m (edge (-k*t))*(beta*(-k)))

variable {k m t : ℝ}

/-!
## B. The real-time equation
-/

private lemma coeffs (hk : 0 < k) (hm : m ≠ 0) (ht : t < 0) :
    HasDerivAt (fun t => continuation m (edge (-k*t)))
      (speed m (edge (-k*t))*(beta*(-k))) t ∧
    HasDerivAt (fun t => speed m (edge (-k*t)))
      (acceleration m (edge (-k*t))*(beta*(-k))) t := by
  obtain ⟨a,b⟩ := edge_equation m hm (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht)
  have d := (hasDerivAt_id' t).const_mul (-k)
  constructor
  · apply (a.scomp t d).congr_deriv
    rw [real_smul,ofReal_mul,ofReal_neg,ofReal_one]
    ring
  · apply (b.scomp t d).congr_deriv
    rw [real_smul,ofReal_mul,ofReal_neg,ofReal_one]
    ring

private lemma aux (hk : 0 < k) (ht : t < 0) (m : ℝ) :
    (beta*(-(k:ℂ)))^2*acceleration m (edge (-k*t)) =
      (-((k:ℂ)*t)^2-(m:ℂ)^2)*continuation m (edge (-k*t))/(t:ℂ)^2 -
      speed m (edge (-k*t))*(beta*(-k))/t := by
  have kp := ofReal_ne_zero.mpr hk.ne'
  have tn := ofReal_ne_zero.mpr ht.ne
  generalize e : edge (-k*t) = z
  have ew : z = beta*(-k)*t := by rw [← e]; unfold edge beta; push_cast; ring
  unfold acceleration
  generalize continuation m z = u
  generalize speed m z = v
  rw [ew]
  unfold beta
  field_simp [I_ne_zero]
  ring_nf
  simp only [I_sq]
  ring

/-- Massive field equation on the negative real time axis. -/
lemma free (hk : 0 < k) (hm : m ≠ 0) : ∀ x : ℝ, x < 0 →
    HasDerivAt (mode k m) (dmode k m x) x ∧
    HasDerivAt (dmode k m) (2/(x:ℂ)*dmode k m x -
      ((k:ℂ)^2 + (9/4+(m:ℂ)^2)/(x:ℂ)^2)*mode k m x) x := by
  intro x hx
  constructor
  · apply ((power_deriv (3/2) x hx).mul ((coeffs hk hm hx).1.const_mul factor)).congr_deriv
    unfold dmode
    ring
  · have hn := ofReal_ne_zero.mpr hx.ne
    obtain ⟨a,b⟩ := coeffs hk hm hx
    apply (((power_deriv (3/2) x hx).mul_const factor).mul
      (((a.const_mul (3/2:ℂ)).div (dreal x) hn).add
        (b.mul_const (beta*(-(k:ℂ)))))).congr_deriv
    have e := aux hk hx m
    simp only [Pi.add_apply,Pi.div_apply,dmode,mode,outgoing]
    field_simp at e ⊢
    linear_combination 16*power (3/2) x*factor*e

end Cosmology.Inflation.Massive.Schlafli
