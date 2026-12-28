/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.MOG.YukawaKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The static Proca point-source profile

The screened Coulomb profile of a static massive STVG vector potential.

## i. Overview

The temporal component `φ_0 = q e^{-μr}/r` of a static massive vector potential satisfies the
radial Proca equation `-Δ φ_0 + μ² φ_0 = 0` away from the origin, with the radial Laplacian
`Δ = ∂_r² + (2/r) ∂_r`. It is the screened Coulomb profile of the STVG vector field.

## ii. Key results

- `MOGTheory.procaPointSourceProfile` : the static point-source Proca profile.
- `MOGTheory.radialProca_pointSourceProfile` : its homogeneous radial Proca equation.

## iii. Table of contents

- A. The static Proca point-source profile

## iv. References

* J. W. Moffat, *Scalar-Tensor-Vector Gravity Theory*, *Journal of Cosmology and Astroparticle
  Physics* (2006), Sec. 2-4 (https://arxiv.org/pdf/gr-qc/0506021#page=3). [ref: Moffat2006STVG]
* Sreekanth Harikumar, *Moffat MOdified Gravity (MOG)*, *Universe* 8(5), 259 (2022), Sec. 2-3
  (https://www.mdpi.com/2218-1997/8/5/259/pdf#page=2). [ref: Harikumar2022MOG]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOG

open SpaceTime Metrics.Spherical
open scoped SpaceTime

/-! ## A. The static Proca point-source profile -/

/-- The static point-source profile `q e^{-μr}/r` of a massive STVG vector potential, normalized by
the charge `q`. -/
noncomputable def MOGTheory.procaPointSourceProfile (T : MOGTheory) (q r : ℝ) : ℝ :=
  q * T.yukawaKernel r

/-- The static point-source Proca profile satisfies the homogeneous radial Proca equation away
from the origin: `-Δ (q e^{-μr}/r) + μ² q e^{-μr}/r = 0`. -/
lemma MOGTheory.radialProca_pointSourceProfile (T : MOGTheory) (q : ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    -radialLaplacian (fun s : ℝ => T.procaPointSourceProfile q s) r +
      T.μ.val ^ 2 * T.procaPointSourceProfile q r = 0 := by
  have hlin : radialLaplacian (fun s : ℝ => q * T.yukawaKernel s) r =
      q * radialLaplacian (fun s : ℝ => T.yukawaKernel s) r := by
    have hderiv : deriv (fun s : ℝ => q * T.yukawaKernel s) =
        fun s : ℝ => q * deriv (fun t : ℝ => T.yukawaKernel t) s :=
      deriv_const_mul_field' (u := q) (v := fun s : ℝ => T.yukawaKernel s)
    rw [radialLaplacian, radialLaplacian, hderiv]
    simp only [deriv_const_mul_field]
    ring
  simp only [MOGTheory.procaPointSourceProfile]
  rw [hlin, T.radialLaplacian_yukawaKernel hr]
  ring

end MOG

end GeneralRelativity.Modified
