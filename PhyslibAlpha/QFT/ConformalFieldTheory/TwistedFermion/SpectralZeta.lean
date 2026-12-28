/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PhyslibAlpha.QFT.ConformalFieldTheory.TwistedFermion.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
/-!

# Spectral zeta function of a twisted free Dirac fermion on a circle

The analytically continued spectral zeta function of one chiral component of a massless
(1+1)-dimensional Dirac fermion on a spatial circle with twisted U(1) boundary conditions.

## i. Overview

On the open vacuum branch `|ν| < 1/2`, the positive particle and hole angular frequencies of one
chiral component of a `TwistedFermion` on a circle of circumference `L` are
`ω_n^p = (2π c / L)(n + 1/2 + ν)` and `ω_n^h = (2π c / L)(n + 1/2 - ν)` for `n ∈ ℕ`. Their
spectral zeta function is defined via the Hurwitz zeta function as

  `ζ_ch(c, s) = (L / (2π c))^s [ζ(s, 1/2 + ν) + ζ(s, 1/2 - ν)]`.

In the half-plane `Re(s) > 1`, this agrees with the convergent mode sum
`∑_n [(ω_n^p)^{-s} + (ω_n^h)^{-s}]` (`hasSum_chiralSpectralZeta`). It is invariant under charge
conjugation (`ν ↦ -ν`) and periodic under integer spectral-flow shifts (`ν ↦ ν + m`), and its
analytic continuation to `s = -1` defines the zeta-regularized Casimir energy in
`CasimirEnergy.lean`.

## ii. Key results

- `TwistedFermion.chiralSpectralZeta` : analytically continued spectral zeta function of one
  chiral component.
- `TwistedFermion.hasSum_chiralSpectralZeta` : for `|ν| < 1/2` and `Re(s) > 1`, the mode
  frequency sum `∑_n [(ω_n^p)^{-s} + (ω_n^h)^{-s}]` converges to `chiralSpectralZeta`.
- `TwistedFermion.chiralSpectralZeta_neg_one` : prefactor simplification at `s = -1`.
- `TwistedFermion.chiralSpectralZeta_chargeConjugate`,
  `TwistedFermion.chiralSpectralZeta_shiftTwist` : charge-conjugation symmetry and integer
  spectral-flow periodicity.

## iii. Table of contents

- A. The chiral spectral zeta function
- B. Convergence to the mode frequency sum
- C. Evaluation at s = -1 and symmetries

## iv. References

* P. Ginsparg, *Applied Conformal Field Theory*, Les Houches Summer School 1988,
  Section 6 (https://arxiv.org/pdf/hep-th/9108028#page=71) and Section 7
  (https://arxiv.org/pdf/hep-th/9108028#page=80). [ref: ginsparg_1988_cft]
-/

@[expose] public section

namespace ConformalFieldTheory.TwistedFermion

noncomputable section

open Complex Real

variable (F : TwistedFermion)

/-!

## A. The chiral spectral zeta function

-/

/-- The analytically continued spectral zeta function of a single chiral component evaluated at
the given speed of light and complex spectral exponent `s`:
`ζ_ch(c, s) = (L / (2π c))^s [ζ(s, 1/2 + ν) + ζ(s, 1/2 - ν)]`. -/
def chiralSpectralZeta (c : SpeedOfLight) (s : ℂ) : ℂ :=
  ((F.circumference / (2 * Real.pi * (c : ℝ)) : ℝ) : ℂ) ^ s *
    (HurwitzZeta.hurwitzZeta ((1 / 2 + F.twist : ℝ) : UnitAddCircle) s +
      HurwitzZeta.hurwitzZeta ((1 / 2 - F.twist : ℝ) : UnitAddCircle) s)

/-!

## B. Convergence to the mode frequency sum

-/

/-- On the open vacuum branch `|ν| < 1/2` and in the convergence half-plane `Re(s) > 1`, the sum
of inverse `s`-th powers of the particle and hole angular frequencies converges to the chiral
spectral zeta function. -/
lemma hasSum_chiralSpectralZeta (c : SpeedOfLight) (hν : |F.twist| < 1 / 2) {s : ℂ}
    (hs : 1 < s.re) :
    HasSum (fun n : ℕ =>
        ((F.particleFrequency c n : ℝ) : ℂ) ^ (-s) + ((F.holeFrequency c n : ℝ) : ℂ) ^ (-s))
      (F.chiralSpectralZeta c s) := by
  have hmem_add : (1 / 2 + F.twist : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_lt.mp hν
    constructor <;> linarith
  have hmem_sub : (1 / 2 - F.twist : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_lt.mp hν
    constructor <;> linarith
  have hscale_pos : 0 < 2 * Real.pi * (c : ℝ) / F.circumference :=
    div_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) c.val_pos) F.circumference_pos
  have hscale_pow :
      ((2 * Real.pi * (c : ℝ) / F.circumference : ℝ) : ℂ) ^ (-s) =
        ((F.circumference / (2 * Real.pi * (c : ℝ)) : ℝ) : ℂ) ^ s := by
    have hinv : (2 * Real.pi * (c : ℝ) / F.circumference : ℝ)⁻¹ =
        F.circumference / (2 * Real.pi * (c : ℝ)) := inv_div _ _
    have harg : (((2 * Real.pi * (c : ℝ) / F.circumference : ℝ) : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hscale_pos.le]
      exact Real.pi_pos.ne
    rw [Complex.cpow_neg, ← Complex.inv_cpow _ _ harg, ← Complex.ofReal_inv, hinv]
  have hterm : ∀ (n : ℕ) {q : ℝ}, 0 ≤ (n : ℝ) + q →
      (((2 * Real.pi * (c : ℝ) / F.circumference) * ((n : ℝ) + q) : ℝ) : ℂ) ^ (-s) =
        ((F.circumference / (2 * Real.pi * (c : ℝ)) : ℝ) : ℂ) ^ s *
          (1 / ((n : ℂ) + (q : ℂ)) ^ s) := by
    intro n q hnq
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hscale_pos.le, hscale_pow,
      Complex.cpow_neg, ← one_div]
    simp only [Complex.ofReal_add, Complex.ofReal_natCast]
  have hsum_add := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hmem_add hs
  have hsum_sub := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hmem_sub hs
  have hsum := (hsum_add.add hsum_sub).mul_left
    (((F.circumference / (2 * Real.pi * (c : ℝ)) : ℝ) : ℂ) ^ s)
  refine hsum.congr_fun fun n => ?_
  have hnp : 0 ≤ (n : ℝ) + (1 / 2 + F.twist) := by
    have h := (abs_lt.mp hν).1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnh : 0 ≤ (n : ℝ) + (1 / 2 - F.twist) := by
    have h := (abs_lt.mp hν).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpf : ((F.particleFrequency c n : ℝ) : ℂ) ^ (-s) =
      ((F.circumference / (2 * Real.pi * (c : ℝ)) : ℝ) : ℂ) ^ s *
        (1 / ((n : ℂ) + (1 / 2 + F.twist : ℝ)) ^ s) := by
    rw [particleFrequency_eq, add_assoc]
    exact hterm n hnp
  have hhf : ((F.holeFrequency c n : ℝ) : ℂ) ^ (-s) =
      ((F.circumference / (2 * Real.pi * (c : ℝ)) : ℝ) : ℂ) ^ s *
        (1 / ((n : ℂ) + (1 / 2 - F.twist : ℝ)) ^ s) := by
    rw [holeFrequency_eq, add_sub_assoc]
    exact hterm n hnh
  rw [hpf, hhf, mul_add]

/-!

## C. Evaluation at s = -1 and symmetries

-/

/-- At spectral exponent `s = -1`, the prefactor of the chiral spectral zeta function simplifies
to the fundamental circle angular frequency `2π c / L`. -/
lemma chiralSpectralZeta_neg_one (c : SpeedOfLight) :
    F.chiralSpectralZeta c (-1) =
      ((2 * Real.pi * (c : ℝ) / F.circumference : ℝ) : ℂ) *
        (HurwitzZeta.hurwitzZeta ((1 / 2 + F.twist : ℝ) : UnitAddCircle) (-1) +
          HurwitzZeta.hurwitzZeta ((1 / 2 - F.twist : ℝ) : UnitAddCircle) (-1)) := by
  rw [chiralSpectralZeta, Complex.cpow_neg_one, ← Complex.ofReal_inv, inv_div]

/-- The chiral spectral zeta function is invariant under charge conjugation, which exchanges
particle and hole sectors. -/
lemma chiralSpectralZeta_chargeConjugate (c : SpeedOfLight) (s : ℂ) :
    F.chargeConjugate.chiralSpectralZeta c s = F.chiralSpectralZeta c s := by
  have h1 : (1 / 2 + -F.twist : ℝ) = 1 / 2 - F.twist := by ring
  have h2 : (1 / 2 - -F.twist : ℝ) = 1 / 2 + F.twist := by ring
  simp only [chiralSpectralZeta, chargeConjugate_circumference, chargeConjugate_twist, h1, h2,
    add_comm]

/-- The chiral spectral zeta function is periodic under integer spectral-flow shifts of the
boundary twist. -/
lemma chiralSpectralZeta_shiftTwist (c : SpeedOfLight) (m : ℤ) (s : ℂ) :
    (F.shiftTwist m).chiralSpectralZeta c s = F.chiralSpectralZeta c s := by
  have hshift : ∀ (x : ℝ) (k : ℤ), ((x + k : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    intro x k
    have hmul : (k : ℝ) = k • (1 : ℝ) := by simp
    rw [hmul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have h1 : ((1 / 2 + (F.twist + m) : ℝ) : UnitAddCircle) =
      ((1 / 2 + F.twist : ℝ) : UnitAddCircle) := by
    rw [show (1 / 2 + (F.twist + (m : ℝ)) : ℝ) = (1 / 2 + F.twist) + (m : ℝ) by ring]
    exact hshift (1 / 2 + F.twist) m
  have h2 : ((1 / 2 - (F.twist + m) : ℝ) : UnitAddCircle) =
      ((1 / 2 - F.twist : ℝ) : UnitAddCircle) := by
    rw [show (1 / 2 - (F.twist + (m : ℝ)) : ℝ) = (1 / 2 - F.twist) + ((-m : ℤ) : ℝ) by
      push_cast; ring]
    exact hshift (1 / 2 - F.twist) (-m)
  simp only [chiralSpectralZeta, shiftTwist_circumference, shiftTwist_twist, h1, h2]

end

end ConformalFieldTheory.TwistedFermion
