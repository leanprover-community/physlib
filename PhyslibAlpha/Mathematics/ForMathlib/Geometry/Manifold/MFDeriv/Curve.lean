/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart

/-!

# Differentiating along a curve in a manifold

## i. Overview

A curve `γ : 𝕜 → M` in a manifold has a one-dimensional parameter, so a function on `M`
restricted along it has an honest `HasDerivWithinAt` derivative rather than only a manifold
differential.  Mathlib's composition lemmas for `mvfderiv` are stated for a manifold source, and
its `deriv` composition lemmas for a normed-space source, so neither directly produces that
derivative.  This file records the resulting chain rule, and the special case of reading the
curve in the extended chart centred at the current point, where the derivative is the velocity
itself.

## ii. Key results

TODO

## iii. Table of contents

- A. Differentiating along a curve in a manifold

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Geometry.Manifold.MFDeriv.Curve`).

-/

public section

open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}

/-- **The chain rule along a curve.** If `g` is a normed-space-valued function which is
differentiable at `γ t`, and the curve `γ` has velocity `w` at `t` within the parameter set `s`,
then `g ∘ γ` has derivative `d g (γ t) w` there.  The velocity is presented as in Mathlib's
integral-curve API, as the value of the manifold derivative on the unit tangent vector. -/

theorem hasDerivWithinAt_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivWithinAt (g ∘ γ) (mvfderiv I g (γ t) w) s t := by
  have hmf : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, F) (g ∘ γ) s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv I 𝓘(𝕜, F) g (γ t) w)) :=
    (hg.hasMFDerivAt.comp_hasMFDerivWithinAt t hγ).congr_mfderiv
      (ContinuousLinearMap.comp_toSpanSingleton (mfderiv I 𝓘(𝕜, F) g (γ t)) w)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact hmf.hasFDerivWithinAt

/-- The unrestricted case of `Manifold.hasDerivWithinAt_comp_curve`. -/

theorem hasDerivAt_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivAt (g ∘ γ) (mvfderiv I g (γ t) w) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_comp_curve hg hγ.hasMFDerivWithinAt

variable (I) in
/-- The velocity of the curve `γ` at the parameter `t`, taken within the parameter set `s`: the
value at the unit tangent vector of the manifold derivative of `γ` within `s`.  Where `γ` is not
differentiable within `s` at `t`, or where the derivative within `s` is not unique there
(`Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt`), this carries Mathlib's
junk value `0`. -/

def curveVelocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  mfderivWithin 𝓘(𝕜, 𝕜) I γ s t (1 : 𝕜)

end Manifold

namespace MDifferentiableAt

open Bundle Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {t : 𝕜}

end MDifferentiableAt

namespace Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}

section Surface

variable {f : 𝕜 → 𝕜 → M} {u : 𝕜}

end Surface

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : 𝕜 → M → N}

end Family

section Variation

variable {F : 𝕜 → 𝕜 → M}

end Variation

variable
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 G H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {u : Set 𝕜}

variable [IsManifold I 1 M]

/-- Reading the curve in the extended chart centred at the *current* point differentiates it to
the velocity itself: the derivative of that chart at its own centre is the identity. -/

theorem hasDerivWithinAt_extChartAt_comp_curve
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivWithinAt (extChartAt I (γ t) ∘ γ) w s t := by
  have h := hasDerivWithinAt_comp_curve
    (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ t))) hγ
  have hv : mvfderiv I (extChartAt I (γ t)) (γ t) w = w := by
    simp only [mvfderiv, mfderiv_extChartAt_self]
    rfl
  rwa [hv] at h

/-- The unrestricted case of `Manifold.hasDerivWithinAt_extChartAt_comp_curve`. -/

theorem hasDerivAt_extChartAt_comp_curve
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivAt (extChartAt I (γ t) ∘ γ) w t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_extChartAt_comp_curve hγ.hasMFDerivWithinAt)

end Manifold

namespace Manifold

open Set

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {γ : ℝ → N} {p : N} {a t : ℝ}

end Manifold

end

namespace HasMFDerivWithinAt

open Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {x : M} {w : TangentSpace I (γ t)}

end HasMFDerivWithinAt

namespace HasMFDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {t : 𝕜}

section Prod

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {c : 𝕜 → M × M'}
  {v : TangentSpace (I.prod I') (c t)}

end Prod

end HasMFDerivAt

namespace Manifold

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} [IsManifold I n M] [I.Boundaryless]

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section ExtChartAtSymm

variable [IsManifold I 1 M] {x : M}

end ExtChartAtSymm

end Manifold
