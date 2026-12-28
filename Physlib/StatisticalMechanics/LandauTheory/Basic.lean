/-
Copyright (c) 2026 Melvin Thu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Melvin Thu
-/
module

public import Physlib.Thermodynamics.Temperature.Basic
/-!

# Landau theory of a scalar order parameter

The Landau free energy `F₀(T) + a (T - T_c) m² + s m⁴` and the order parameter that minimizes it.

## i. Overview

An order parameter `m` is zero in the disordered phase and nonzero in the ordered phase. An
example is the magnetization of a ferromagnet. Landau theory expands the free energy in powers of
`m` near the critical temperature `T_c`. When the system is symmetric under `m ↦ -m`, only even
powers appear. To fourth order the free energy at temperature `T` is
`F₀(T) + a (T - T_c) m² + s m⁴`. The term `F₀(T)` does not depend on `m`, so it does not affect
which `m` minimizes the free energy. The constants `a > 0` and `s > 0` depend on the material.
This form is taken as the definition. It is not derived from a microscopic model.

In equilibrium `m` minimizes the free energy. At or above `T_c` the only minimum is `m = 0`. Below
`T_c` there are two minima `m = ± m₀` with `m₀ = √(a (T_c - T) / (2 s))`. The order parameter
therefore grows as `(T_c - T)^{1/2}` below `T_c`.

## ii. Key results

- `LandauTheory` : the critical temperature `T_c`, the term `F₀` and the coefficients `a` and `s`.
- `LandauTheory.freeEnergy` : the Landau free energy.
- `LandauTheory.equilibriumOrderParameter` : the equilibrium order parameter `m₀`.
- `LandauTheory.isMinOn_freeEnergy_iff` : the minima of the free energy are `m = ± m₀`.
- `LandauTheory.equilibriumOrderParameter_eq_zero_iff` : `m₀ = 0` exactly at or above `T_c`.
- `LandauTheory.equilibriumOrderParameter_eq_mul_sqrt` : `m₀` is proportional to `√(T_c - T)`.

## iii. Table of contents

- A. The Landau free energy
- B. The equilibrium order parameter
- C. Minimizing the free energy

## iv. References

* None.

-/

@[expose] public section

open Real

/-- A Landau theory with free energy `F₀(T) + a (T - T_c) m² + s m⁴`, where `m` is the order
parameter and `T` the temperature. -/
structure LandauTheory where
  /-- The critical temperature `T_c`. -/
  Tc : Temperature
  /-- The part `F₀(T)` of the free energy that does not depend on `m`. -/
  F₀ : Temperature → ℝ
  /-- The coefficient `a` of `(T - T_c) m²`. -/
  a : ℝ
  /-- The coefficient `s` of `m⁴`. -/
  s : ℝ
  /-- The coefficient `a` is positive, so that the disordered phase is the high-temperature one. -/
  a_pos : 0 < a
  /-- The coefficient `s` is positive, so that the free energy is bounded below. -/
  s_pos : 0 < s

namespace LandauTheory

variable (L : LandauTheory)

/-! ## A. The Landau free energy -/

/-- The Landau free energy `F₀(T) + a (T - T_c) m² + s m⁴` at temperature `T` and order parameter
`m`. -/
noncomputable def freeEnergy (T : Temperature) (m : ℝ) : ℝ :=
  L.F₀ T + L.a * ((T : ℝ) - L.Tc) * m ^ 2 + L.s * m ^ 4

/-- The Landau free energy is unchanged when the order parameter `m` is reversed. -/
lemma freeEnergy_neg (T : Temperature) (m : ℝ) : L.freeEnergy T (-m) = L.freeEnergy T m := by
  simp only [freeEnergy]
  ring

/-! ## B. The equilibrium order parameter -/

/-- The equilibrium order parameter `m₀ = √(a (T_c - T) / (2 s))` at temperature `T`. Above `T_c`
the square root is of a negative number, which Lean sets to `0`. -/
noncomputable def equilibriumOrderParameter (T : Temperature) : ℝ :=
  √(L.a * ((L.Tc : ℝ) - T) / (2 * L.s))

/-- At or below `T_c` the equilibrium order parameter satisfies `m₀² = a (T_c - T) / (2 s)`. -/
lemma equilibriumOrderParameter_sq {T : Temperature} (hT : (T : ℝ) ≤ L.Tc) :
    L.equilibriumOrderParameter T ^ 2 = L.a * ((L.Tc : ℝ) - T) / (2 * L.s) :=
  sq_sqrt (div_nonneg (mul_nonneg L.a_pos.le (sub_nonneg.mpr hT)) (by linarith [L.s_pos]))

/-- The equilibrium order parameter vanishes exactly at or above the critical temperature. -/
lemma equilibriumOrderParameter_eq_zero_iff (T : Temperature) :
    L.equilibriumOrderParameter T = 0 ↔ (L.Tc : ℝ) ≤ T := by
  rw [equilibriumOrderParameter, sqrt_eq_zero', div_le_iff₀ (mul_pos two_pos L.s_pos), zero_mul,
    ← mul_zero L.a, mul_le_mul_iff_right₀ L.a_pos, sub_nonpos]

/-- The equilibrium order parameter is proportional to `√(T_c - T)`, so its critical exponent is
`1/2`. -/
lemma equilibriumOrderParameter_eq_mul_sqrt (T : Temperature) :
    L.equilibriumOrderParameter T = √(L.a / (2 * L.s)) * √((L.Tc : ℝ) - T) := by
  rw [equilibriumOrderParameter, ← sqrt_mul (div_nonneg L.a_pos.le (by linarith [L.s_pos])),
    div_mul_eq_mul_div]

/-! ## C. Minimizing the free energy -/

/-- At or below `T_c` the free energy is `F₀(T) + s (m² - m₀²)² - s m₀⁴`, where `m₀` is the
equilibrium order parameter. -/
lemma freeEnergy_eq {T : Temperature} (hT : (T : ℝ) ≤ L.Tc) (m : ℝ) :
    L.freeEnergy T m = L.F₀ T + L.s * (m ^ 2 - L.equilibriumOrderParameter T ^ 2) ^ 2
      - L.s * L.equilibriumOrderParameter T ^ 4 := by
  have := L.s_pos.ne'
  rw [show L.equilibriumOrderParameter T ^ 4 = (L.equilibriumOrderParameter T ^ 2) ^ 2 by ring,
    L.equilibriumOrderParameter_sq hT, freeEnergy]
  field_simp
  ring

/-- At or above `T_c` the free energy is smallest only in the disordered state `m = 0`. -/
lemma isMinOn_freeEnergy_iff_of_le {T : Temperature} (hT : (L.Tc : ℝ) ≤ T) (m : ℝ) :
    IsMinOn (L.freeEnergy T) Set.univ m ↔ m = 0 := by
  have ha := mul_nonneg L.a_pos.le (sub_nonneg.mpr hT)
  have hs := L.s_pos
  simp only [isMinOn_univ_iff, freeEnergy]
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := h 0
    by_contra hm
    have : 0 < L.s * m ^ 4 := by positivity
    linarith [mul_nonneg ha (sq_nonneg m)]
  · rintro rfl x
    have : 0 ≤ L.s * x ^ 4 := by positivity
    linarith [mul_nonneg ha (sq_nonneg x)]

/-- At every temperature the free energy is smallest exactly at `m = m₀` and `m = -m₀`, where `m₀`
is the equilibrium order parameter. -/
lemma isMinOn_freeEnergy_iff (T : Temperature) (m : ℝ) :
    IsMinOn (L.freeEnergy T) Set.univ m ↔
      m = L.equilibriumOrderParameter T ∨ m = -L.equilibriumOrderParameter T := by
  rcases le_total (L.Tc : ℝ) T with hT | hT
  · simp [L.isMinOn_freeEnergy_iff_of_le hT, (L.equilibriumOrderParameter_eq_zero_iff T).mpr hT]
  · rw [← sq_eq_sq_iff_eq_or_eq_neg]
    simp only [isMinOn_univ_iff, L.freeEnergy_eq hT, sub_le_sub_iff_right,
      add_le_add_iff_left, mul_le_mul_iff_right₀ L.s_pos]
    refine ⟨fun h => ?_, fun h x => by simpa [h] using sq_nonneg _⟩
    simpa [sub_eq_zero] using (h (L.equilibriumOrderParameter T)).antisymm (by simp [sq_nonneg])

end LandauTheory
