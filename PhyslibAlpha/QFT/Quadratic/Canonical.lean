/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.Quadratic.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Canonical pairing of coupled free modes

Propagate a normalization between any two times in the same interval.

## i. Overview

The pairing uses the momentum of the quadratic action, including all velocity
mixing. Both trajectories solve the same complexified system. A real action
allows the second trajectory to be the complex conjugate of another mode.

## ii. Key results

- `polarized_swap` gives the symmetry of the polarized density.
- `wronskian` pairs two solutions using their canonical momenta.
- `wronskian_deriv` proves conservation directly from the Euler equations.
- `wronskian_eq` transports the pairing across the interval.

## iii. Table of contents

- A. Symmetry of the polarized density
- B. Conservation

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong
  Mixing](https://arxiv.org/html/2607.14891v2#S2), Sec. 2. [ref: wang2026]
-/

open Complex
@[expose] public noncomputable section
namespace QFT.Quadratic

/-!
## A. Symmetry of the polarized density
-/

variable {ι : Type} [Fintype ι]

/-- The polarized Hessian of the density, evaluated on two displacements. -/
def polarized (L : Action ι) (t : ℝ) (q v r w : Row ι) :=
  ∑ i, (v i * momentum L t r w i + q i * force L t r w i)

lemma polarized_swap (L : Action ι) (t : ℝ) (q v r w : Row ι) :
    polarized L t q v r w = polarized L t r w q v := by
  simp only [polarized, momentum, force, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.kin t j i, L.pot t j i]
  ring

/-!
## B. Conservation
-/

/-- Bilinear symplectic pairing between two field-momentum columns. -/
def wronskian (L : Action ι) (q v r w : Path ι) (t : ℝ) :=
  ∑ i, (q t i * momentum L t (r t) (w t) i - r t i * momentum L t (q t) (v t) i)

variable [DecidableEq ι] {L : Action ι} {q v r w : Path ι}

lemma wronskian_deriv {t : ℝ} (h : Euler L q v t) (g : Euler L r w t) :
    HasDerivAt (wronskian L q v r w) 0 t := by
  have a := (euler_iff _ _ _ _).mp h
  have b := (euler_iff _ _ _ _).mp g
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i s => q s i * momentum L s (r s) (w s) i - r s i * momentum L s (q s) (v s) i)
    (fun i _ => ((a i).1.mul (b i).2).sub ((b i).1.mul (a i).2))
  apply hd.congr_deriv
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (polarized_swap L t (q t) (v t) (r t) (w t))

lemma wronskian_eq {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ t ∈ s, Euler L q v t) (g : ∀ t ∈ s, Euler L r w t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    wronskian L q v r w a = wronskian L q v r w b := by
  have hd := fun t ht => wronskian_deriv (h t ht) (g t ht)
  refine hs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) ?_ ha hb
  intro t ht
  by_cases hu : UniqueDiffWithinAt ℝ s t
  · rw [((hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin hu)]
    simp
  · exact fderivWithin_zero_of_not_uniqueDiffWithinAt hu

end QFT.Quadratic
