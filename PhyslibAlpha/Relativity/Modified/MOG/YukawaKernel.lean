/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Defs
public import PhyslibAlpha.Relativity.General.GravitationalConstant
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Basic
public import PhyslibAlpha.Relativity.Modified.MOG.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The MOG Yukawa kernel and radial field equation

The screened radial Poisson identities satisfied by the Yukawa kernel and the MOG potential.

## i. Overview

The Yukawa kernel `e^{-μr}/r` is the Green function of the screened radial Poisson operator
`∂_r² + 2/r ∂_r - μ²` away from the origin. The same radial equation holds for the MOG
potential, yielding the second-derivative identity used for the weak-field curvature. The
Yukawa kernel also gives the static point-source profile of a massive Proca vector potential in
the radial reduction.

## ii. Key results

- `MOGTheory.yukawaKernel`, `MOGTheory.yukawaCorrection` : the kernel and its potential
  correction.
- `MOGTheory.radialLaplacian_yukawaKernel`, `MOGTheory.radialLaplacian_potential` : the screened
  Poisson identities.
- `MOGTheory.deriv_deriv_potential` : the resulting second radial derivative of the potential.
- `MOGTheory.procaPointSourceProfile`, `MOGTheory.radialProca_pointSourceProfile` : the static
  point-source Proca profile and its homogeneous radial Proca equation.

## iii. Table of contents

- A. The Yukawa kernel and the radial field equation
- B. The static Proca point-source profile

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* J. W. Moffat, *A Modified Gravity and Its Consequences for the Solar System, Astrophysics and
  Cosmology*, *International Journal of Modern Physics D* 16, pp. 2075-2097 (2007), Sec. 2
  (https://arxiv.org/pdf/gr-qc/0608074#page=2). [ref: Moffat2007MOG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open SpaceTime Metrics.Spherical
open scoped SpaceTime


/-!

## A. The Yukawa kernel and the radial field equation

The Yukawa kernel `e^{-μr}/r` is the Green function of the screened radial Poisson operator
`∂_r² + 2/r ∂_r - μ²`. Away from `r = 0`, the kernel satisfies
`(∂_r² + 2/r ∂_r) (e^{-μr}/r) = μ² e^{-μr}/r`, and consequently the Yukawa correction to the MOG
potential satisfies the same radial screened equation.

-/

/-- The radial Laplacian of a spherically symmetric profile `f(r)`:
`∂_r² f + (2 / r) ∂_r f`. -/
noncomputable def radialLaplacian (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + (2 / r) * deriv f r

/-- The radial Laplacian is linear under multiplication by a constant. -/
@[simp] lemma radialLaplacian_const_mul (q : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    radialLaplacian (fun s : ℝ => q * f s) r = q * radialLaplacian f r := by
  have hderiv : deriv (fun s : ℝ => q * f s) = fun s : ℝ => q * deriv f s :=
    deriv_const_mul_field' (u := q) (v := f)
  unfold radialLaplacian
  rw [hderiv]
  simp only [deriv_const_mul_field]
  ring

/-- The Yukawa kernel `e^{-μr}/r` of a `MOGTheory`. -/
noncomputable def MOGTheory.yukawaKernel (T : MOGTheory) (r : ℝ) : ℝ :=
  Real.exp (-(T.μ * r)) / r

/-- The Yukawa correction `α G M e^{-μr}/r` to the MOG potential. -/
noncomputable def MOGTheory.yukawaCorrection (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) : ℝ :=
  T.α * (G.val * M) * T.yukawaKernel r

/-- The derivative of the Yukawa kernel is `-(μr + 1) e^{-μr} / r²`. -/
lemma MOGTheory.hasDerivAt_yukawaKernel (T : MOGTheory) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => T.yukawaKernel s)
      (-(T.μ * r + 1) * Real.exp (-(T.μ * r)) / r ^ 2) r := by
  have hlin : HasDerivAt (fun s : ℝ => -(T.μ * s)) (-T.μ) r := by
    simpa only [Pi.neg_def, id_eq, mul_one] using ((hasDerivAt_id r).const_mul T.μ).neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(T.μ * s)))
      (Real.exp (-(T.μ * r)) * (-T.μ)) r :=
    hlin.exp
  have hdiv := hexp.div (hasDerivAt_id r) hr
  convert hdiv using 1
  · funext s
    simp [MOGTheory.yukawaKernel]
  · simp only [id_eq]
    field_simp [hr]
    ring

/-- The derivative of the Yukawa kernel, as a `deriv` identity. -/
lemma MOGTheory.deriv_yukawaKernel (T : MOGTheory) {r : ℝ} (hr : r ≠ 0) :
    deriv (fun s : ℝ => T.yukawaKernel s) r =
      -(T.μ * r + 1) * Real.exp (-(T.μ * r)) / r ^ 2 :=
  (T.hasDerivAt_yukawaKernel hr).deriv

/-- The derivative of the kernel derivative is
`(μ² + 2μ/r + 2/r²) e^{-μr}/r`. -/
lemma MOGTheory.hasDerivAt_deriv_yukawaKernel (T : MOGTheory) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (fun s : ℝ => T.yukawaKernel s))
      ((T.μ ^ 2 + 2 * T.μ / r + 2 / r ^ 2) *
        Real.exp (-(T.μ * r)) / r) r := by
  have heq : (deriv (fun s : ℝ => T.yukawaKernel s)) =ᶠ[nhds r]
      fun s : ℝ => -(T.μ * s + 1) * Real.exp (-(T.μ * s)) / s ^ 2 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    exact T.deriv_yukawaKernel hs
  have hone : HasDerivAt (fun s : ℝ => -(T.μ * s + 1)) (-T.μ) r := by
    have h : HasDerivAt (fun s : ℝ => T.μ * s + 1) T.μ r := by
      simpa using ((hasDerivAt_id r).const_mul T.μ).add_const 1
    simpa only [Pi.neg_def] using h.neg
  have hlin' : HasDerivAt (fun s : ℝ => -(T.μ * s)) (-T.μ) r := by
    simpa only [Pi.neg_def, id_eq, mul_one] using ((hasDerivAt_id r).const_mul T.μ).neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(T.μ * s)))
      (Real.exp (-(T.μ * r)) * (-T.μ)) r :=
    hlin'.exp
  have hnum : HasDerivAt
      (fun s : ℝ => -(T.μ * s + 1) * Real.exp (-(T.μ * s)))
      ((-T.μ) * Real.exp (-(T.μ * r)) +
        (-(T.μ * r + 1)) * (Real.exp (-(T.μ * r)) * (-T.μ))) r :=
    hone.mul hexp
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hquot := hnum.div hpow (pow_ne_zero 2 hr)
  have hcongr : HasDerivAt
      (fun s : ℝ => -(T.μ * s + 1) * Real.exp (-(T.μ * s)) / s ^ 2)
      ((T.μ ^ 2 + 2 * T.μ / r + 2 / r ^ 2) *
        Real.exp (-(T.μ * r)) / r) r := by
    convert hquot using 1
    field_simp [hr]
    ring
  exact hcongr.congr_of_eventuallyEq heq

/-- The Yukawa kernel satisfies the radial screened Poisson equation away from the origin:
`(∂_r² + 2/r ∂_r) (e^{-μr}/r) = μ² e^{-μr}/r`. -/
lemma MOGTheory.radialLaplacian_yukawaKernel (T : MOGTheory) {r : ℝ} (hr : r ≠ 0) :
    radialLaplacian (fun s : ℝ => T.yukawaKernel s) r =
      T.μ ^ 2 * T.yukawaKernel r := by
  have h1 := T.hasDerivAt_yukawaKernel hr
  have h2 := T.hasDerivAt_deriv_yukawaKernel hr
  have h1' : deriv (fun s : ℝ => T.yukawaKernel s) r =
      -(T.μ * r + 1) * Real.exp (-(T.μ * r)) / r ^ 2 := h1.deriv
  have h2' : deriv (deriv (fun s : ℝ => T.yukawaKernel s)) r =
      (T.μ ^ 2 + 2 * T.μ / r + 2 / r ^ 2) *
        Real.exp (-(T.μ * r)) / r := h2.deriv
  rw [radialLaplacian, h2', h1']
  simp only [MOGTheory.yukawaKernel]
  field_simp [hr]
  ring

/-- The MOG potential satisfies the screened radial Poisson equation away from the origin:
`(∂_r² + 2/r ∂_r) Φ = μ² (α G M e^{-μr}/r)`. -/
lemma MOGTheory.radialLaplacian_potential (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) (hr : r ≠ 0) :
    radialLaplacian (fun s : ℝ => T.potential G M s) r =
      T.μ ^ 2 * T.yukawaCorrection G M r := by
  have heq : deriv (fun s : ℝ => T.potential G M s) =ᶠ[nhds r]
      fun s : ℝ => (1 + T.α) * (G.val * M) / s ^ 2
        + T.α * (G.val * M) * deriv (fun t : ℝ => T.yukawaKernel t) s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hr)] with s hs
    rw [T.deriv_potential G M s hs, T.deriv_yukawaKernel hs]
    field_simp [hs]
    ring
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hC : HasDerivAt (fun s : ℝ => (1 + T.α) * (G.val * M) / s ^ 2)
      (-(2 * ((1 + T.α) * (G.val * M))) / r ^ 3) r := by
    have hinv := hpow.inv (pow_ne_zero 2 hr)
    have h := hinv.const_mul ((1 + T.α) * (G.val * M))
    convert h using 1
    · funext s
      simp [div_eq_mul_inv]
    · field_simp [hr]
  have hD : HasDerivAt
      (fun s : ℝ => T.α * (G.val * M) * deriv (fun t : ℝ => T.yukawaKernel t) s)
      (T.α * (G.val * M) * ((T.μ ^ 2 + 2 * T.μ / r + 2 / r ^ 2) *
        Real.exp (-(T.μ * r)) / r)) r :=
    (T.hasDerivAt_deriv_yukawaKernel hr).const_mul (T.α * (G.val * M))
  have hsum := hC.add hD
  have hsecond : deriv (deriv (fun s : ℝ => T.potential G M s)) r =
      -(2 * ((1 + T.α) * (G.val * M))) / r ^ 3 +
        T.α * (G.val * M) * ((T.μ ^ 2 + 2 * T.μ / r + 2 / r ^ 2) *
          Real.exp (-(T.μ * r)) / r) := by
    rw [Filter.EventuallyEq.deriv_eq heq]
    exact hsum.deriv
  rw [radialLaplacian, hsecond, T.deriv_potential G M r hr]
  simp only [MOGTheory.yukawaCorrection, MOGTheory.yukawaKernel]
  field_simp [hr]
  ring

/-- The second radial derivative of the MOG potential follows from the screened Poisson equation:
`Φ'' = μ² α G M e^{-μr}/r - 2 Φ'/r`. -/
lemma MOGTheory.deriv_deriv_potential (T : MOGTheory) (G : GravitationalConstant)
    (M r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s : ℝ => T.potential G M s)) r =
      T.μ ^ 2 * T.yukawaCorrection G M r - (2 / r) * T.acceleration G M r := by
  have h := T.radialLaplacian_potential G M r hr
  rw [radialLaplacian, ← T.acceleration_eq_deriv_potential G M r hr] at h
  linarith

/-!
## B. The static Proca point-source profile

The temporal component `φ_0 = q e^{-μr}/r` of a static massive vector potential satisfies the
radial Proca equation `-Δ φ_0 + μ² φ_0 = 0` away from the origin, with the radial laplacian
`Δ = ∂_r² + (2/r) ∂_r`. It is the screened Coulomb profile of the STVG vector field.
-/

/-- The static point-source profile `q e^{-μr}/r` of a massive STVG vector potential, normalized by
the charge `q`. -/
noncomputable def MOGTheory.procaPointSourceProfile (T : MOGTheory) (q r : ℝ) : ℝ :=
  q * T.yukawaKernel r

/-- The static point-source Proca profile satisfies the homogeneous radial Proca equation away
from the origin: `-Δ (q e^{-μr}/r) + μ² q e^{-μr}/r = 0`. -/
lemma MOGTheory.radialProca_pointSourceProfile (T : MOGTheory) (q : ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    -radialLaplacian (fun s : ℝ => T.procaPointSourceProfile q s) r +
      T.μ ^ 2 * T.procaPointSourceProfile q r = 0 := by
  simp only [MOGTheory.procaPointSourceProfile]
  rw [radialLaplacian_const_mul, T.radialLaplacian_yukawaKernel hr]
  ring

end MOG

end GeneralRelativity.Modified
