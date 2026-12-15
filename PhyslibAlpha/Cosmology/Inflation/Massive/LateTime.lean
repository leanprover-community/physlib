/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Massive.Incoming
public import PhyslibAlpha.Cosmology.Inflation.Massive.Schlafli.Remainder

/-!
# Late-time expansion of a heavy de Sitter scalar

## i. Overview

Write the dimensionless mass squared as `9/4 + m²`. For nonzero real `m`,
the two independent branches have the same decay and opposite frequencies
in logarithmic time. The Schläfli integral fixes their complex coefficients.
Its saddle at early times fixes the overall phase relative to `Massive.mode`.

## ii. Key results

- `mode_eq_schlafli` identifies the normalized mode throughout negative time.
- `mode_late` gives the two branches with quadratic error in `-k t` after
  dividing out the common power `(-t)^(3/2)`.

## iii. Table of contents

- A. Matching the incoming wave
- B. The two late-time branches

## iv. References

- NIST DLMF, [integral representations of modified Bessel functions](https://dlmf.nist.gov/10.32).
-/

open Complex Filter Set Asymptotics QFT.Quadratic.OneMode
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Cosmology.Inflation.Massive

variable {k m H t : ℝ}

/-!
## A. Matching the incoming wave
-/

/-- The outgoing wave has phase `exp(-ikt)`. Dividing by negative conformal
time gives a negative incoming amplitude. The canonical convention absorbs
this sign as well as the Hubble scale. -/
lemma mode_eq_schlafli (hk : 0 < k) (hm : m ≠ 0) (ht : t < 0) :
    mode H k (9/4 + m^2) t = -(H:ℂ) * Schlafli.mode k m t := by
  let q := -Schlafli.mode k m
  let v := -Schlafli.dmode k m
  have eq : ∀ x : ℝ, x < 0 →
      Solves (weight 1) (comovingFrequencySq k (9/4 + m^2)) q v x := by
    intro x hx
    obtain ⟨d, dd⟩ := Schlafli.free hk hm x hx
    rw [equation_iff one_pos _ _ hx]
    refine ⟨d.neg, dd.neg.congr_deriv ?_⟩
    simp only [q, v, Pi.neg_apply, ofReal_add, ofReal_div, ofReal_pow, ofReal_ofNat]
    ring
  have pos : Tendsto (rotate k q) atBot (𝓝 (scale 1 k : ℂ)) := by
    have a := (Schlafli.field hk hm).neg
    rw [show -Schlafli.incomingNorm k = (scale 1 k : ℂ) by
      simp [Schlafli.incomingNorm, scale, neg_div]] at a
    apply a.congr'
    filter_upwards with x
    simp [q, rotate, BunchDavies.plane, Schlafli.ix, ← Complex.exp_conj, mul_comm, neg_div]
  have e := (unique_of_field one_pos hk eq pos ht).1
  calc
    _ = (H:ℂ) * mode 1 k (9/4 + m^2) t := by simp [mode, scale]; ring
    _ = _ := by rw [← e]; simp [q]

/-!
## B. The two late-time branches
-/

/-- Coefficient of `(-kt)^(i m)` after dividing the field by `(-t)^(3/2)`.
Replacing `m` by `-m` gives the other branch. -/
def lateCoefficient (H m : ℝ) : ℂ := -(H:ℂ) * Schlafli.late m

/-- Both late-time frequencies and a second-order error for the reduced field. -/
lemma mode_late (H : ℝ) (hk : 0 < k) (hm : m ≠ 0) :
    (fun t : ℝ => mode H k (9/4 + m^2) t / Schlafli.power (3/2) t -
      (lateCoefficient H m * (↑(-k*t:ℝ):ℂ)^Schlafli.ix m +
       lateCoefficient H (-m) * (↑(-k*t:ℝ):ℂ)^Schlafli.ix (-m))) =O[𝓝[<] 0]
      fun t : ℝ => (-k*t)^2 := by
  have h : Tendsto (fun t : ℝ => -k*t) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Iio 0))).const_mul (-k)
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) ht
  apply (((Schlafli.quadratic_error hm).comp_tendsto h).const_mul_left (-(H:ℂ))).congr' _ .rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : Schlafli.power (3/2) t ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr (neg_pos.mpr (mem_Iio.mp ht)).ne'))
  rw [mode_eq_schlafli hk hm ht, Schlafli.mode, mul_div_assoc, mul_div_cancel_left₀ _ hn]
  simp only [Function.comp_apply, Schlafli.leading, lateCoefficient]
  ring

end Cosmology.Inflation.Massive
