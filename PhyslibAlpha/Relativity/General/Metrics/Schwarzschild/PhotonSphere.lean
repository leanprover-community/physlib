/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
/-!
# The photon sphere of a Schwarzschild black hole

Light around a black hole of mass `M` is captured when its impact parameter is below
`3√3 M`, the value set by the photon sphere at `r = 3M`.

## i. Overview

In units with `G = c = 1`, a light ray in the Schwarzschild geometry with impact parameter
`b` has a turning point at radius `r > 2M` exactly when `b² = r³/(r - 2M)`, equivalently
when `1/b²` equals the effective potential `V(r) = (1 - 2M/r)/r²`. The identity
`r³ - 27M²(r - 2M) = (r - 3M)² (r + 6M)` shows that `r³/(r - 2M) ≥ 27M²` outside the
horizon, with equality only at `r = 3M`, the photon sphere, where `V` has its maximum.
Rays with `b < 3√3 M` therefore meet no turning point and fall in: the capture
cross-section is `27πM²`, which is `27/16` of the horizon area `16πM²`. This is the
high-frequency limit of the absorption cross-section of a Schwarzschild black hole.

## ii. Key results

- `Schwarzschild.PhotonSphere.cube_sub_factor` : the factorization behind the bound.
- `Schwarzschild.PhotonSphere.impact_sq_ge` : `b² ≥ 27M²` at every turning point.
- `Schwarzschild.PhotonSphere.impact_sq_eq_iff` : equality holds only at `r = 3M`.
- `Schwarzschild.PhotonSphere.hasDerivAt_potential` : the derivative of the potential.
- `Schwarzschild.PhotonSphere.critical_impact` : the critical impact parameter is `3√3 M`.
- `Schwarzschild.PhotonSphere.capture_cross_section` : the capture cross-section is `27πM²`,
  `27/16` of the horizon area.

## iii. Table of contents

- A. Turning points and the impact parameter
- B. The effective potential
- C. Capture cross-section

## iv. References

- S. Chandrasekhar, *The Mathematical Theory of Black Holes*, Oxford University Press
  (1983), chapter 3.
- R. M. Wald, *General Relativity*, University of Chicago Press (1984), chapter 6.

-/

@[expose] public section

namespace Schwarzschild.PhotonSphere

/-!

## A. Turning points and the impact parameter

-/

/-- The factorization `r³ - 27M²(r - 2M) = (r - 3M)² (r + 6M)`. -/
lemma cube_sub_factor (M r : ℝ) :
    r ^ 3 - 27 * M ^ 2 * (r - 2 * M) = (r - 3 * M) ^ 2 * (r + 6 * M) := by ring

/-- At a turning point `r > 2M` the squared impact parameter `r³/(r - 2M)` is at least
  `27M²`. -/
lemma impact_sq_ge (M r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    27 * M ^ 2 ≤ r ^ 3 / (r - 2 * M) := by
  have hpos : 0 < r - 2 * M := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [sq_nonneg (r - 3 * M), mul_pos hM hpos, cube_sub_factor M r]

/-- The bound `b² ≥ 27M²` is attained only at the photon sphere `r = 3M`. -/
lemma impact_sq_eq_iff (M r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    r ^ 3 / (r - 2 * M) = 27 * M ^ 2 ↔ r = 3 * M := by
  have hpos : 0 < r - 2 * M := by linarith
  rw [div_eq_iff hpos.ne']
  constructor
  · intro h
    have h6 : 0 < r + 6 * M := by linarith
    have h0 : (r - 3 * M) ^ 2 * (r + 6 * M) = 0 := by rw [← cube_sub_factor]; linarith
    have := (mul_eq_zero.mp h0).resolve_right h6.ne'
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this]
  · rintro rfl; ring

/-!

## B. The effective potential

-/

/-- The effective potential `V(r) = (1 - 2M/r)/r² = 1/r² - 2M/r³` for light; a ray with
  impact parameter `b` turns where `V(r) = 1/b²`. -/
noncomputable def potential (M r : ℝ) : ℝ := 1 / r ^ 2 - 2 * M / r ^ 3

/-- A turning point `V(r) = 1/b²` is the same as `b² = r³/(r - 2M)`. -/
lemma potential_eq_inv_iff (M r b : ℝ) (hr : 2 * M < r) (hr0 : 0 < r) (hb : b ≠ 0) :
    potential M r = 1 / b ^ 2 ↔ b ^ 2 = r ^ 3 / (r - 2 * M) := by
  have hpos : r - 2 * M ≠ 0 := by linarith
  unfold potential
  rw [eq_div_iff hpos]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- The derivative of the potential is `V'(r) = -2/r³ + 6M/r⁴ = 2(3M - r)/r⁴`. -/
lemma hasDerivAt_potential (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (potential M) (2 * (3 * M - r) / r ^ 4) r := by
  have h2 := (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
  have h3 := ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul (2 * M)
  have := h2.sub h3
  unfold potential
  convert this using 1
  · funext x; simp [div_eq_mul_inv]
  · field_simp; ring

/-- The potential is stationary exactly at the photon sphere `r = 3M`. -/
lemma deriv_potential_eq_zero_iff (M r : ℝ) (hr : r ≠ 0) :
    2 * (3 * M - r) / r ^ 4 = 0 ↔ r = 3 * M := by
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd (pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h) hr
  · intro h; left; linarith

/-!

## C. Capture cross-section

-/

/-- The critical impact parameter is `3√3 M`: its square is `27M²`. -/
lemma critical_impact (M : ℝ) : (3 * Real.sqrt 3 * M) ^ 2 = 27 * M ^ 2 := by
  have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [this]

/-- The capture cross-section `π b_c²`, with `b_c = 3√3 M` the critical impact parameter, is
  `27πM²`: `27/16` of the horizon area `16πM²`. -/
lemma capture_cross_section (M : ℝ) :
    Real.pi * (3 * Real.sqrt 3 * M) ^ 2 = 27 / 16 * (16 * Real.pi * M ^ 2) := by
  rw [critical_impact]; ring

end Schwarzschild.PhotonSphere
