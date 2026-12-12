/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.ContinuousAlternatingMap

/-!

# The exterior derivative of differential forms on a normed space

Locality, pullback and regularity of the exterior derivative `extDerivWithin` within a set.

## i. Overview

The exterior derivative `extDerivWithin ω s x` of a differential form on a normed space is the
alternatization of `fderivWithin 𝕜 ω s x`. Like the derivative it only sees the set `s` near `x`.
Hence the chart computation of the exterior derivative of forms on manifolds does not depend on
the set away from the base point.

The exterior derivative commutes with pullback when the map sends the source set into the target
set locally at the point. This version of Mathlib's `extDerivWithin_pullback` lets coordinate
changes be used only on their chart overlaps.

The exterior derivative of a `C^(r+1)` form is `C^r`. The statements use `UniqueDiffOn` rather
than openness, so they apply to boundary and corner chart ranges. Neither the model space nor the
coefficient space needs to be finite-dimensional or complete.

## ii. Key results

- `extDerivWithin_congr_set` : the exterior derivative within a set depends only on the germ of
  the set at the base point.
- `extDerivWithin_extDerivWithin_congr_set` : the same holds for the iterated exterior derivative.
- `extDerivWithin_smul_field` : the exterior derivative commutes with multiplication of the
  coefficients by a scalar.
- `extDerivWithin_pullback_of_preimage_mem_nhdsWithin` : the exterior derivative commutes with
  pullback when the map sends the source set locally into the target set.
- `contDiffWithinAt_extDerivWithin` : a `C^p` form has a `C^r` exterior derivative.

## iii. Table of contents

- A. Locality and linear pullback of the exterior derivative
- B. Local naturality of the exterior derivative within a set
- C. Regularity of the exterior derivative

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Analysis.Calculus.DifferentialForm.Basic`,
  `TauCeti.Analysis.Calculus.DifferentialForm.Pullback` and
  `TauCeti.Analysis.Calculus.DifferentialForm.Regularity`.

-/

/-! ## A. Locality and linear pullback of the exterior derivative -/

public section

open Filter Set
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ} {ω : E → E [⋀^Fin n]→L[𝕜] F} {s t : Set E} {x : E}

/-- The exterior derivative within a set does not change when the set is modified away from a
point `y`, as long as it is unchanged near the base point (punctured at `y`). -/
theorem extDerivWithin_congr_set' (y : E) (h : s =ᶠ[𝓝[{y}ᶜ] x] t) :
    extDerivWithin ω s x = extDerivWithin ω t x := by
  rw [extDerivWithin, extDerivWithin, fderivWithin_congr_set' y h]

/-- The exterior derivative within a set only depends on the germ of the set at the base
point. -/
theorem extDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin ω s x = extDerivWithin ω t x :=
  extDerivWithin_congr_set' x <| h.filter_mono inf_le_left

/-- Iterating the exterior derivative within a set still depends only on the germ of that set. -/
theorem extDerivWithin_extDerivWithin_congr_set (h : s =ᶠ[𝓝 x] t) :
    extDerivWithin (extDerivWithin ω s) s x = extDerivWithin (extDerivWithin ω t) t x := by
  rw [extDerivWithin_congr_set h]
  apply Filter.EventuallyEq.extDerivWithin_eq
  · filter_upwards [(Filter.Eventually.eventually_nhds h).filter_mono nhdsWithin_le_nhds] with y hy
    exact extDerivWithin_congr_set hy
  · exact extDerivWithin_congr_set h

/-- The exterior derivative within a set commutes with multiplication of the coefficients by a
scalar from a division semiring acting on the coefficient space, such as `ℂ` acting on a complex
space regarded over `ℝ`. No differentiability is needed. -/
theorem extDerivWithin_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) (ω : E → E [⋀^Fin n]→L[𝕜] F)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    extDerivWithin (c • ω) s x = c • extDerivWithin ω s x := by
  have h := fderivWithin_const_smul_field (f := ω) c hs
  rw [extDerivWithin, extDerivWithin, h]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_smul c _

end

/-! ## B. Local naturality of the exterior derivative within a set -/

public section

open Set Filter
open scoped Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {k : ℕ} {r : WithTop ℕ∞} {ω : F → F [⋀^Fin k]→L[𝕜] G}
  {f : E → F} {s : Set E} {t : Set F} {x : E}

/-- Exterior differentiation within a set commutes with pullback if the map sends that set into
the target set near the base point. No condition is imposed away from that neighbourhood. -/
theorem extDerivWithin_pullback_of_preimage_mem_nhdsWithin
    (hω : DifferentiableWithinAt 𝕜 ω t (f x)) (hf : ContDiffWithinAt 𝕜 r f s x)
    (hr : minSmoothness 𝕜 2 ≤ r) (hs : UniqueDiffOn 𝕜 s)
    (hxc : x ∈ closure (interior s)) (hxs : x ∈ s) (hst : f ⁻¹' t ∈ 𝓝[s] x) :
    extDerivWithin (fun y ↦ (ω (f y)).compContinuousLinearMap (fderivWithin 𝕜 f s y)) s x =
      (extDerivWithin ω t (f x)).compContinuousLinearMap (fderivWithin 𝕜 f s x) := by
  obtain ⟨u, hu, hxu, hut⟩ := mem_nhdsWithin.mp hst
  have hux : u ∈ 𝓝 x := hu.mem_nhds hxu
  have heq : s ∩ u =ᶠ[𝓝 x] s := by
    filter_upwards [hux] with y hy
    simp [hy]
  have hxc' : x ∈ closure (interior (s ∩ u)) := by
    rw [mem_closure_iff_nhds] at hxc ⊢
    intro v hv
    obtain ⟨y, ⟨hyv, hyu⟩, hys⟩ := hxc (v ∩ u) (inter_mem hv hux)
    refine ⟨y, hyv, ?_⟩
    simpa only [interior_inter, hu.interior_eq, mem_inter_iff] using And.intro hys hyu
  have hderiv : (fun y ↦ fderivWithin 𝕜 f (s ∩ u) y) =ᶠ[𝓝[s] x]
      (fun y ↦ fderivWithin 𝕜 f s y) := by
    filter_upwards [nhdsWithin_le_nhds hux] with y hy
    exact fderivWithin_inter (hu.mem_nhds hy)
  have hpull : (fun y ↦ (ω (f y)).compContinuousLinearMap (fderivWithin 𝕜 f (s ∩ u) y))
      =ᶠ[𝓝[s] x] (fun y ↦ (ω (f y)).compContinuousLinearMap (fderivWithin 𝕜 f s y)) := by
    filter_upwards [hderiv] with y hy
    rw [hy]
  have hlocal := extDerivWithin_pullback hω (hf.mono inter_subset_left) hr (hs.inter hu)
    hxc' ⟨hxs, hxu⟩ (fun y hy ↦ hut ⟨hy.2, hy.1⟩)
  rw [extDerivWithin_congr_set heq, fderivWithin_inter hux] at hlocal
  exact hpull.extDerivWithin_eq (by rw [fderivWithin_inter hux]) |>.symm.trans hlocal

end

/-! ## C. Regularity of the exterior derivative -/

public section

open ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ} {r p : WithTop ℕ∞} {ω : E → E [⋀^Fin k]→L[𝕜] F}
  {s : Set E} {x : E}

/-- A `C^p` form has a `C^r` exterior derivative within a unique-differentiability set
at a point of that set, provided `r + 1 ≤ p`. -/
theorem contDiffWithinAt_extDerivWithin (hω : ContDiffWithinAt 𝕜 p ω s x)
    (hs : UniqueDiffOn 𝕜 s) (hrp : r + 1 ≤ p) (hx : x ∈ s) :
    ContDiffWithinAt 𝕜 r (extDerivWithin ω s) s x := by
  simpa +unfoldPartialApp only [Function.comp_def, alternatizeUncurryFinCLM_apply,
    extDerivWithin] using
    (alternatizeUncurryFinCLM 𝕜 E F).contDiff.comp_contDiffWithinAt
      (hω.fderivWithin_right hs hrp hx)

end
