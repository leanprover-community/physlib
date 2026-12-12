/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ParametricFDeriv

/-!

# Velocities of a smooth family of curves

The velocities of a smooth two-parameter family of curves depend smoothly on both parameters.

## i. Overview

A map `f : 𝕜 → 𝕜 → M` that is jointly `C^n` is a family of curves `f q` in the manifold `M`.
The velocity `curveVelocity I (f q) t` of each curve together with its base point `f q t` is a
point of the tangent bundle. As a map of both parameters into the tangent bundle it is `C^m` for
every `m` with `m + 1 ≤ n`. The proof writes the velocity as the tangent map of the uncurried
family applied to the second coordinate vector. Fixing the time gives a `C^m` map of the family
parameter alone.

## ii. Key results

- `ContMDiffAt.contMDiffAt_curveVelocity_snd` : The velocities of a jointly `C^n` family form a
  `C^m` map of both parameters into the tangent bundle when `m + 1 ≤ n`.
- `ContMDiffAt.contMDiffAt_curveVelocity_snd_slice` : At a fixed time the velocities form a `C^m`
  map of the family parameter.

## iii. Table of contents

- A. Velocities of a smooth family of curves

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic`.

-/

@[expose] public section

/-!

## A. Velocities of a smooth family of curves

-/

noncomputable section

open scoped ContDiff Manifold Topology

section

open Bundle Filter Function Set

open scoped ContDiff Manifold Topology

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {F : 𝕜 → M → F'} {t : 𝕜} {x : M} {m n : WithTop ℕ∞}

variable [IsManifold I 1 M]

/-- Regularity of the velocity field of a two-parameter family. If `f : 𝕜 → 𝕜 → M` is jointly
`C^n` at `(u, v)`, then the velocities of its curves `f q`, as a map of both parameters to the
tangent bundle, are `C^m` at `(u, v)` for every `m` with `m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_snd {f : 𝕜 → 𝕜 → M} {u v : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, v)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I.tangent m
      (fun z : 𝕜 × 𝕜 ↦ TotalSpace.mk' E (f z.1 z.2) (curveVelocity I (f z.1) z.2)) (u, v) := by
  let ι : 𝕜 × 𝕜 → TangentBundle 𝓘(𝕜, 𝕜 × 𝕜) (𝕜 × 𝕜) := fun z ↦ TotalSpace.mk' (𝕜 × 𝕜) z (0, 1)
  have hι : ContMDiff 𝓘(𝕜, 𝕜 × 𝕜) 𝓘(𝕜, 𝕜 × 𝕜).tangent m ι := by
    intro z
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := ((0 : 𝕜), (1 : 𝕜)))).congr_of_eventuallyEq ?_
    filter_upwards with r
    rw [trivializationAt_model_space_apply]
  have htangent := (hf.contMDiffAt_tangentMap (X := ι (u, v)) hmn).comp (u, v) (hι (u, v))
  have hone : (1 : WithTop ℕ∞) ≤ n := le_trans le_add_self hmn
  have hnear : ∀ᶠ z in 𝓝 (u, v), MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hf.of_le hone)).mono fun z hz ↦
      hz.mdifferentiableAt one_ne_zero
  refine htangent.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with z hz
  simp only [Function.comp_apply, ι, tangentMap, curveVelocity_eq_mfderiv_snd hz]

/-- At a fixed time `t`, the velocities at `t` of the curves `f s` of a family which is jointly
`C^n` at `(u, t)` form a `C^m` map `s ↦ (f s t, ∂ₜ f (s, t))` to the tangent bundle at `u`, for
every `m` with `m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_snd_slice {f : 𝕜 → 𝕜 → M} {u t : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, t)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m
      (fun s ↦ TotalSpace.mk' E (f s t) (curveVelocity I (f s) t)) u :=
  (hf.contMDiffAt_curveVelocity_snd hmn).comp u (contDiff_prodMk_left t).contMDiff.contMDiffAt

end Manifold

end

end
