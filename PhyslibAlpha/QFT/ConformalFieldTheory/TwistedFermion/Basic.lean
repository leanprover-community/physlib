/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-!

# Twisted free Dirac fermion on a circle

Casimir energy and spectral zeta function of a massless (1+1)-dimensional Dirac fermion on a
spatial circle with twisted U(1) boundary conditions.

## i. Overview

A massless complex Dirac fermion on a spatial circle of circumference `L` with twisted U(1)
boundary condition `ψ(x + L) = -exp(2π i ν) ψ(x)` has chiral single-particle frequencies
`ω_m = (2π / L)(m + 1/2 + ν)` for `m ∈ ℤ`, in natural units `ℏ = c = 1`. The case `ν = 0` is
the antiperiodic Neveu-Schwarz sector, while `ν = 1/2` is the periodic Ramond sector.

On the vacuum branch `|ν| < 1/2`, the positive particle and hole frequencies of one chiral
component are `(2π / L)(n + 1/2 + ν)` and `(2π / L)(n + 1/2 - ν)` for `n ∈ ℕ`. Their spectral
zeta function sums for `Re(s) > 1` to `(L / 2π)^s [ζ(s, 1/2 + ν) + ζ(s, 1/2 - ν)]`, where `ζ`
is the Hurwitz zeta function. Analytic continuation to `s = -1` defines the zeta-regularized
chiral Casimir energy `E_ch = -(1/2) Re ζ_ch(-1)`, and summing both chiralities gives the full
Dirac Casimir energy `E_Dirac = 2 E_ch`.

For `|ν| ≤ 1/2`, this reproduces the standard central-charge `c = 1` CFT Casimir energy
`E_Dirac(L, 0) = -π / (6 L)` in the Neveu-Schwarz sector, `E_Dirac(L, 1/2) = π / (3 L)` in the
Ramond sector, and the twist-field energy shift `ΔE_Dirac(L, ν) = (2π / L) ν²` (giving the
scaling dimension `Δ_ν = ν²` on a cylinder of circumference `L = 2π`).

## ii. Key results

- `TwistedFermion` : input data `(L, ν)` for a massless (1+1)-dimensional Dirac fermion on a
  circle of circumference `L` with twist parameter `ν`.
- `TwistedFermion.hasSum_chiralSpectralZeta` : for `|ν| < 1/2` and `Re(s) > 1`, the mode
  frequency sum `∑_n [(ω_n^p)^{-s} + (ω_n^h)^{-s}]` equals `chiralSpectralZeta`.
- `TwistedFermion.chiralCasimirEnergy_eq`, `TwistedFermion.chiralCasimirEnergy_negTwist`,
  `TwistedFermion.chiralCasimirEnergy_shiftTwist` : closed-form chiral Casimir energy on
  `|ν| ≤ 1/2`, charge-conjugation symmetry `ν ↦ -ν`, and spectral-flow periodicity `ν ↦ ν + m`.
- `TwistedFermion.diracCasimirEnergy_eq`, `TwistedFermion.diracCasimirEnergy_neveuSchwarz`,
  `TwistedFermion.diracCasimirEnergy_ramond` : closed-form Dirac Casimir energy
  `(2π / L)(-1/12 + ν²)`, with exact Neveu-Schwarz (`-π / (6 L)`) and Ramond (`π / (3 L)`)
  special cases.
- `TwistedFermion.casimirEnergyShift_eq`, `TwistedFermion.casimirEnergyShift_unitCircle` :
  the energy shift relative to the Neveu-Schwarz vacuum equals `(2π / L) ν²`, and `ν²` at
  `L = 2π`.

## iii. Table of contents

- A. The twisted fermion on a circle
- B. Mode frequencies and the spectral zeta function
- C. Chiral Casimir energy
- D. Dirac Casimir energy
- E. Twist-field Casimir energy shift

## iv. References

* P. Ginsparg, *Applied Conformal Field Theory*, Les Houches Summer School 1988,
  Section 6 (https://arxiv.org/pdf/hep-th/9108028#page=71) and Section 7
  (https://arxiv.org/pdf/hep-th/9108028#page=80). [ref: ginsparg_1988_cft]
-/

@[expose] public section

namespace ConformalFieldTheory

noncomputable section

open Complex Real

/-!

## A. The twisted fermion on a circle

We specify a massless (1+1)-dimensional Dirac fermion on a spatial circle by its positive
circumference `L` and dimensionless U(1) boundary twist `ν`, corresponding to the boundary
condition `ψ(x + L) = -exp(2π i ν) ψ(x)` in natural units `ℏ = c = 1`.

-/

/-- A massless (1+1)-dimensional Dirac fermion on a spatial circle of positive circumference
with twisted U(1) boundary condition `ψ(x + L) = -exp(2π i ν) ψ(x)` in natural units
`ℏ = c = 1`. -/
structure TwistedFermion where
  /-- Circumference of the spatial circle. -/
  L : ℝ
  /-- Dimensionless U(1) boundary twist parameter (holonomy `exp(2π i ν)`). -/
  ν : ℝ
  /-- Positivity of the circle circumference. -/
  L_pos : 0 < L

namespace TwistedFermion

variable (F : TwistedFermion)

@[simp]
lemma L_ne_zero : F.L ≠ 0 := F.L_pos.ne'

/-- The antiperiodic (Neveu-Schwarz) sector with zero boundary twist on a circle of given
positive circumference. -/
def neveuSchwarz (L : ℝ) (hL : 0 < L) : TwistedFermion where
  L := L
  ν := 0
  L_pos := hL

@[simp]
lemma neveuSchwarz_L (L : ℝ) (hL : 0 < L) : (neveuSchwarz L hL).L = L := rfl

@[simp]
lemma neveuSchwarz_ν (L : ℝ) (hL : 0 < L) : (neveuSchwarz L hL).ν = 0 := rfl

/-- The periodic (Ramond) sector with half-integer boundary twist (`ν = 1/2`) on a circle of
given positive circumference. -/
def ramond (L : ℝ) (hL : 0 < L) : TwistedFermion where
  L := L
  ν := 1 / 2
  L_pos := hL

@[simp]
lemma ramond_L (L : ℝ) (hL : 0 < L) : (ramond L hL).L = L := rfl

@[simp]
lemma ramond_ν (L : ℝ) (hL : 0 < L) : (ramond L hL).ν = 1 / 2 := rfl

/-- Charge conjugation of a twisted fermion, negating the boundary twist at fixed
circumference. -/
def negTwist : TwistedFermion where
  L := F.L
  ν := -F.ν
  L_pos := F.L_pos

@[simp]
lemma negTwist_L : F.negTwist.L = F.L := rfl

@[simp]
lemma negTwist_ν : F.negTwist.ν = -F.ν := rfl

/-- Large U(1) gauge transformation (spectral flow) shifting the boundary twist by an
integer. -/
def shiftTwist (m : ℤ) : TwistedFermion where
  L := F.L
  ν := F.ν + m
  L_pos := F.L_pos

@[simp]
lemma shiftTwist_L (m : ℤ) : (F.shiftTwist m).L = F.L := rfl

@[simp]
lemma shiftTwist_ν (m : ℤ) : (F.shiftTwist m).ν = F.ν + m := rfl

/-- Rescaling the circle circumference by a positive scale factor at fixed boundary twist. -/
def scaleCircumference (scale : ℝ) (hscale : 0 < scale) : TwistedFermion where
  L := scale * F.L
  ν := F.ν
  L_pos := mul_pos hscale F.L_pos

@[simp]
lemma scaleCircumference_L (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).L = scale * F.L := rfl

@[simp]
lemma scaleCircumference_ν (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).ν = F.ν := rfl

/-!

## B. Mode frequencies and the spectral zeta function

Because the untwisted reference sector (`ν = 0`) is antiperiodic (Neveu-Schwarz), the chiral
single-particle spectrum on a circle of circumference `L` carries a half-integer shift:
`ω_m = (2π / L)(m + 1/2 + ν)` for `m ∈ ℤ`. Relative to the filled Dirac sea on the open vacuum
branch `|ν| < 1/2`, the positive-energy excitations split into particle modes (`m = n ≥ 0`,
frequency `(2π / L)(n + 1/2 + ν)`) and hole modes (`m = -(n + 1) < 0`, frequency
`(2π / L)(n + 1/2 - ν)`), carrying opposite signs of the boundary twist. Their spectral zeta
function extends meromorphically via the Hurwitz zeta function.

-/

/-- The positive particle mode frequency `(2π / L)(n + 1/2 + ν)` of a single chiral component at
nonnegative mode index `n`. -/
def particleFreq (n : ℕ) : ℝ :=
  (2 * Real.pi / F.L) * (n + 1 / 2 + F.ν)

/-- The positive hole mode frequency `(2π / L)(n + 1/2 - ν)` of a single chiral component at
nonnegative mode index `n`. -/
def holeFreq (n : ℕ) : ℝ :=
  (2 * Real.pi / F.L) * (n + 1 / 2 - F.ν)

/-- On the open vacuum branch `|ν| < 1/2`, every particle mode frequency is strictly positive. -/
lemma particleFreq_pos (hν : |F.ν| < 1 / 2) (n : ℕ) : 0 < F.particleFreq n := by
  have h1 : 0 < 2 * Real.pi / F.L := div_pos (mul_pos zero_lt_two Real.pi_pos) F.L_pos
  have h2 : 0 < (n : ℝ) + 1 / 2 + F.ν := by
    have hlo := (abs_lt.mp hν).1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact mul_pos h1 h2

/-- On the open vacuum branch `|ν| < 1/2`, every hole mode frequency is strictly positive. -/
lemma holeFreq_pos (hν : |F.ν| < 1 / 2) (n : ℕ) : 0 < F.holeFreq n := by
  have h1 : 0 < 2 * Real.pi / F.L := div_pos (mul_pos zero_lt_two Real.pi_pos) F.L_pos
  have h2 : 0 < (n : ℝ) + 1 / 2 - F.ν := by
    have hhi := (abs_lt.mp hν).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact mul_pos h1 h2

/-- The analytically continued spectral zeta function of a single chiral component evaluated at
complex spectral exponent `s`: `ζ_ch(s) = (L / 2π)^s [ζ(s, 1/2 + ν) + ζ(s, 1/2 - ν)]`. -/
def chiralSpectralZeta (s : ℂ) : ℂ :=
  ((F.L / (2 * Real.pi) : ℝ) : ℂ) ^ s *
    (HurwitzZeta.hurwitzZeta ((1 / 2 + F.ν : ℝ) : UnitAddCircle) s +
      HurwitzZeta.hurwitzZeta ((1 / 2 - F.ν : ℝ) : UnitAddCircle) s)

/-- On the open vacuum branch `|ν| < 1/2` and in the convergence half-plane `Re(s) > 1`, the
sum of inverse `s`-th powers of the particle and hole frequencies converges to the chiral
spectral zeta function. -/
lemma hasSum_chiralSpectralZeta (hν : |F.ν| < 1 / 2) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ =>
        ((F.particleFreq n : ℝ) : ℂ) ^ (-s) + ((F.holeFreq n : ℝ) : ℂ) ^ (-s))
      (F.chiralSpectralZeta s) := by
  have hmem_add : (1 / 2 + F.ν : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_lt.mp hν
    constructor <;> linarith
  have hmem_sub : (1 / 2 - F.ν : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_lt.mp hν
    constructor <;> linarith
  have hscale_pos : 0 < 2 * Real.pi / F.L := div_pos (mul_pos zero_lt_two Real.pi_pos) F.L_pos
  have hscale_pow :
      ((2 * Real.pi / F.L : ℝ) : ℂ) ^ (-s) = ((F.L / (2 * Real.pi) : ℝ) : ℂ) ^ s := by
    have hinv : (2 * Real.pi / F.L : ℝ)⁻¹ = F.L / (2 * Real.pi) := inv_div _ _
    have harg : (((2 * Real.pi / F.L : ℝ) : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hscale_pos.le]
      exact Real.pi_pos.ne
    rw [Complex.cpow_neg, ← Complex.inv_cpow _ _ harg, ← Complex.ofReal_inv, hinv]
  have hterm : ∀ (n : ℕ) {q : ℝ}, 0 ≤ (n : ℝ) + q →
      (((2 * Real.pi / F.L) * ((n : ℝ) + q) : ℝ) : ℂ) ^ (-s) =
        ((F.L / (2 * Real.pi) : ℝ) : ℂ) ^ s * (1 / ((n : ℂ) + (q : ℂ)) ^ s) := by
    intro n q hnq
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hscale_pos.le hnq, hscale_pow,
      Complex.cpow_neg, ← one_div]
    simp only [Complex.ofReal_add, Complex.ofReal_natCast]
  have hsum_add := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hmem_add hs
  have hsum_sub := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hmem_sub hs
  have hsum := (hsum_add.add hsum_sub).mul_left (((F.L / (2 * Real.pi) : ℝ) : ℂ) ^ s)
  refine hsum.congr_fun fun n => ?_
  have hnp : 0 ≤ (n : ℝ) + (1 / 2 + F.ν) := by
    have h := (abs_lt.mp hν).1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnh : 0 ≤ (n : ℝ) + (1 / 2 - F.ν) := by
    have h := (abs_lt.mp hν).2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpf : ((F.particleFreq n : ℝ) : ℂ) ^ (-s) =
      ((F.L / (2 * Real.pi) : ℝ) : ℂ) ^ s * (1 / ((n : ℂ) + (1 / 2 + F.ν : ℝ)) ^ s) := by
    rw [particleFreq, add_assoc]
    exact hterm n hnp
  have hhf : ((F.holeFreq n : ℝ) : ℂ) ^ (-s) =
      ((F.L / (2 * Real.pi) : ℝ) : ℂ) ^ s * (1 / ((n : ℂ) + (1 / 2 - F.ν : ℝ)) ^ s) := by
    rw [holeFreq, add_sub_assoc]
    exact hterm n hnh
  rw [hpf, hhf, mul_add]

/-- At spectral exponent `s = -1`, the prefactor of the chiral spectral zeta function simplifies
to the fundamental circle frequency `2π / L`. -/
lemma chiralSpectralZeta_neg_one :
    F.chiralSpectralZeta (-1) =
      ((2 * Real.pi / F.L : ℝ) : ℂ) *
        (HurwitzZeta.hurwitzZeta ((1 / 2 + F.ν : ℝ) : UnitAddCircle) (-1) +
          HurwitzZeta.hurwitzZeta ((1 / 2 - F.ν : ℝ) : UnitAddCircle) (-1)) := by
  rw [chiralSpectralZeta, Complex.cpow_neg_one, ← Complex.ofReal_inv, inv_div]

/-- The chiral spectral zeta function is invariant under charge conjugation, which exchanges
particle and hole sectors. -/
lemma chiralSpectralZeta_negTwist (s : ℂ) :
    F.negTwist.chiralSpectralZeta s = F.chiralSpectralZeta s := by
  have h1 : (1 / 2 + -F.ν : ℝ) = 1 / 2 - F.ν := by ring
  have h2 : (1 / 2 - -F.ν : ℝ) = 1 / 2 + F.ν := by ring
  simp only [chiralSpectralZeta, negTwist_L, negTwist_ν, h1, h2, add_comm]

/-- The chiral spectral zeta function is periodic under integer spectral-flow shifts of the
boundary twist. -/
lemma chiralSpectralZeta_shiftTwist (m : ℤ) (s : ℂ) :
    (F.shiftTwist m).chiralSpectralZeta s = F.chiralSpectralZeta s := by
  have hshift : ∀ (x : ℝ) (k : ℤ), ((x + k : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    intro x k
    have hmul : (k : ℝ) = k • (1 : ℝ) := by simp
    rw [hmul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have h1 : ((1 / 2 + (F.ν + m) : ℝ) : UnitAddCircle) = ((1 / 2 + F.ν : ℝ) : UnitAddCircle) := by
    rw [show (1 / 2 + (F.ν + (m : ℝ)) : ℝ) = (1 / 2 + F.ν) + (m : ℝ) by ring]
    exact hshift (1 / 2 + F.ν) m
  have h2 : ((1 / 2 - (F.ν + m) : ℝ) : UnitAddCircle) = ((1 / 2 - F.ν : ℝ) : UnitAddCircle) := by
    rw [show (1 / 2 - (F.ν + (m : ℝ)) : ℝ) = (1 / 2 - F.ν) + ((-m : ℤ) : ℝ) by push_cast; ring]
    exact hshift (1 / 2 - F.ν) (-m)
  simp only [chiralSpectralZeta, shiftTwist_L, shiftTwist_ν, h1, h2]

/-!

## C. Chiral Casimir energy

Evaluating the spectral zeta function at `s = -1` defines the symmetrically ordered Casimir
ground-state energy `E_ch = -(1/2) Re ζ_ch(-1)` of one chiral component. It is invariant under
charge conjugation (`ν ↦ -ν`) and integer spectral-flow shifts (`ν ↦ ν + m`), scales inversely
with circumference, and evaluates in closed form on the vacuum branch `|ν| ≤ 1/2`.

-/

/-- The Hurwitz-zeta regularized Casimir energy of one chiral component,
`E_ch = -(1/2) Re ζ_ch(-1)`. -/
def chiralCasimirEnergy : ℝ :=
  -(1 / 2) * (F.chiralSpectralZeta (-1)).re

/-- The chiral Casimir energy is invariant under charge conjugation. -/
lemma chiralCasimirEnergy_negTwist :
    F.negTwist.chiralCasimirEnergy = F.chiralCasimirEnergy := by
  simp only [chiralCasimirEnergy, chiralSpectralZeta_negTwist]

/-- The chiral Casimir energy is periodic under integer spectral-flow shifts of the twist. -/
lemma chiralCasimirEnergy_shiftTwist (m : ℤ) :
    (F.shiftTwist m).chiralCasimirEnergy = F.chiralCasimirEnergy := by
  simp only [chiralCasimirEnergy, chiralSpectralZeta_shiftTwist]

/-- Rescaling the circle circumference by a positive scale factor scales the chiral Casimir
energy by the inverse of that factor. -/
lemma chiralCasimirEnergy_scaleCircumference (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).chiralCasimirEnergy =
      scale⁻¹ * F.chiralCasimirEnergy := by
  simp only [chiralCasimirEnergy, chiralSpectralZeta_neg_one, scaleCircumference_L,
    scaleCircumference_ν, Complex.re_ofReal_mul]
  have hdiv : 2 * Real.pi / (scale * F.L) = scale⁻¹ * (2 * Real.pi / F.L) := by
    have hs0 : scale ≠ 0 := hscale.ne'
    have hL0 : F.L ≠ 0 := F.L_ne_zero
    field_simp [hs0, hL0]
  rw [hdiv]
  ring

/-- On the vacuum branch `|ν| ≤ 1/2`, the chiral Casimir energy evaluates to
`(2π / L)(-1/24 + ν² / 2)`. -/
lemma chiralCasimirEnergy_eq (hν : |F.ν| ≤ 1 / 2) :
    F.chiralCasimirEnergy = (2 * Real.pi / F.L) * (-(1 / 24) + F.ν ^ 2 / 2) := by
  have hb2 : Polynomial.bernoulli 2 =
      Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6 : ℚ) := by
    rw [Polynomial.bernoulli_def]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
      Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_ofNat,
      ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one]
    norm_num
    ring
  have hbranch : ∀ x : ℝ, |x| ≤ 1 / 2 →
      HurwitzZeta.hurwitzZeta ((1 / 2 + x : ℝ) : UnitAddCircle) (-1) =
        ((1 / 24 - x ^ 2 / 2 : ℝ) : ℂ) := by
    intro x hx
    have hmem : (1 / 2 + x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have h := abs_le.mp hx
      constructor <;> linarith
    have h := HurwitzZeta.hurwitzZeta_neg_nat (k := 1) (by decide) hmem
    simp only [Nat.cast_one] at h
    rw [show (1 : ℕ) + 1 = 2 from rfl, hb2] at h
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, map_div₀, map_one,
      map_ofNat] at h
    rw [h]
    push_cast
    ring
  have hadd := hbranch F.ν hν
  have hsub : HurwitzZeta.hurwitzZeta ((1 / 2 - F.ν : ℝ) : UnitAddCircle) (-1) =
      ((1 / 24 - F.ν ^ 2 / 2 : ℝ) : ℂ) := by
    have h := hbranch (-F.ν) (by rwa [abs_neg])
    rw [show (1 / 2 + -F.ν : ℝ) = 1 / 2 - F.ν by ring, neg_sq] at h
    exact h
  rw [chiralCasimirEnergy, chiralSpectralZeta_neg_one, hadd, hsub, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- In the Neveu-Schwarz (antiperiodic) sector, one chiral fermion has Casimir energy
`-π / (12 L)`. -/
lemma chiralCasimirEnergy_neveuSchwarz (L : ℝ) (hL : 0 < L) :
    (neveuSchwarz L hL).chiralCasimirEnergy = -(Real.pi / (12 * L)) := by
  have h0 : |(neveuSchwarz L hL).ν| ≤ 1 / 2 := by
    simp only [neveuSchwarz_ν, abs_zero]
    norm_num
  rw [chiralCasimirEnergy_eq _ h0, neveuSchwarz_L, neveuSchwarz_ν]
  ring

/-- In the Ramond (periodic) sector, one chiral fermion has Casimir energy `π / (6 L)`. -/
lemma chiralCasimirEnergy_ramond (L : ℝ) (hL : 0 < L) :
    (ramond L hL).chiralCasimirEnergy = Real.pi / (6 * L) := by
  have hhalf : |(ramond L hL).ν| ≤ 1 / 2 := by
    simp only [ramond_ν]
    norm_num
  rw [chiralCasimirEnergy_eq _ hhalf, ramond_L, ramond_ν]
  ring

/-!

## D. Dirac Casimir energy

Combining left- and right-moving chiralities gives the Casimir ground-state energy
`E_Dirac = 2 E_ch` of the full two-component massless Dirac fermion. It inherits charge-conjugation
evenness, integer spectral-flow periodicity, and inverse-length scaling, and reproduces the
central-charge `c = 1` Neveu-Schwarz (`-π / (6 L)`) and Ramond (`π / (3 L)`) Casimir energies.

-/

/-- The Casimir ground-state energy of the full two-component massless Dirac fermion,
combining both chiralities: `E_Dirac = 2 E_ch`. -/
def diracCasimirEnergy : ℝ :=
  2 * F.chiralCasimirEnergy

/-- The full Dirac Casimir energy is invariant under charge conjugation. -/
lemma diracCasimirEnergy_negTwist :
    F.negTwist.diracCasimirEnergy = F.diracCasimirEnergy := by
  simp only [diracCasimirEnergy, chiralCasimirEnergy_negTwist]

/-- The Dirac Casimir energy is periodic under integer spectral-flow shifts of the twist. -/
lemma diracCasimirEnergy_shiftTwist (m : ℤ) :
    (F.shiftTwist m).diracCasimirEnergy = F.diracCasimirEnergy := by
  simp only [diracCasimirEnergy, chiralCasimirEnergy_shiftTwist]

/-- Rescaling the circle circumference by a positive scale factor scales the Dirac Casimir
energy by the inverse of that factor. -/
lemma diracCasimirEnergy_scaleCircumference (scale : ℝ) (hscale : 0 < scale) :
    (F.scaleCircumference scale hscale).diracCasimirEnergy =
      scale⁻¹ * F.diracCasimirEnergy := by
  simp only [diracCasimirEnergy, chiralCasimirEnergy_scaleCircumference]
  ring

/-- On the vacuum branch `|ν| ≤ 1/2`, the full Dirac Casimir energy evaluates to
`(2π / L)(-1/12 + ν²)`. -/
lemma diracCasimirEnergy_eq (hν : |F.ν| ≤ 1 / 2) :
    F.diracCasimirEnergy = (2 * Real.pi / F.L) * (-(1 / 12) + F.ν ^ 2) := by
  rw [diracCasimirEnergy, chiralCasimirEnergy_eq F hν]
  ring

/-- In the Neveu-Schwarz (antiperiodic) sector, the massless Dirac fermion (`c = 1`) has
Casimir energy `-π / (6 L)`. -/
lemma diracCasimirEnergy_neveuSchwarz (L : ℝ) (hL : 0 < L) :
    (neveuSchwarz L hL).diracCasimirEnergy = -(Real.pi / (6 * L)) := by
  rw [diracCasimirEnergy, chiralCasimirEnergy_neveuSchwarz]
  ring

/-- In the Ramond (periodic) sector, the massless Dirac fermion has Casimir energy `π / (3 L)`. -/
lemma diracCasimirEnergy_ramond (L : ℝ) (hL : 0 < L) :
    (ramond L hL).diracCasimirEnergy = Real.pi / (3 * L) := by
  rw [diracCasimirEnergy, chiralCasimirEnergy_ramond]
  ring

/-!

## E. Twist-field Casimir energy shift

Subtracting the untwisted Neveu-Schwarz Casimir energy isolates the energy cost of the boundary
twist. By the state-operator correspondence on a cylinder of circumference `L = 2π`, this shift
equals the scaling dimension `Δ_ν = ν²` of the U(1) twist field.

-/

/-- The Dirac Casimir energy shift relative to the untwisted Neveu-Schwarz vacuum on the same
circle. On a cylinder of circumference `L = 2π`, this equals the twist-field conformal
dimension `Δ_ν`. -/
def casimirEnergyShift : ℝ :=
  F.diracCasimirEnergy - (neveuSchwarz F.L F.L_pos).diracCasimirEnergy

/-- On the vacuum branch `|ν| ≤ 1/2`, the Dirac Casimir energy shift relative to the
Neveu-Schwarz vacuum is `(2π / L) ν²`. -/
lemma casimirEnergyShift_eq (hν : |F.ν| ≤ 1 / 2) :
    F.casimirEnergyShift = (2 * Real.pi / F.L) * F.ν ^ 2 := by
  rw [casimirEnergyShift, diracCasimirEnergy_eq F hν, diracCasimirEnergy_neveuSchwarz]
  ring

/-- On a radial cylinder of circumference `L = 2π`, the Casimir energy shift equals the
twist-field scaling dimension `Δ_ν = ν²`. -/
lemma casimirEnergyShift_unitCircle (hL : F.L = 2 * Real.pi) (hν : |F.ν| ≤ 1 / 2) :
    F.casimirEnergyShift = F.ν ^ 2 := by
  rw [casimirEnergyShift_eq F hν, hL, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]

end TwistedFermion

end

end ConformalFieldTheory
