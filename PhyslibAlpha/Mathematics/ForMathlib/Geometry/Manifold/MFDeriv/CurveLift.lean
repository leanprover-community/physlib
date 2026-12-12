/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent

/-!

# Velocity lifts of manifold-valued curves

A curve and its velocity determine a curve in the tangent bundle. The regularity of this lift
characterizes the next order of differentiability of the original curve.

## i. Overview

The velocity lift of a curve `γ : 𝕜 → M` is the curve `t ↦ (γ t, γ' t)` in the tangent bundle.
`Manifold.curveVelocityLiftWithin` takes the velocity within a parameter set `s` and
`Manifold.curveVelocityLift` the unrestricted velocity. The velocity lift within `s` at `t`
depends only on the germ of the curve within `s` at `t` and on its value at `t`. Tangent maps
carry velocity lifts to velocity lifts.

A curve in the tangent bundle whose velocity projects to the curve itself is the velocity lift of
its base curve. This holds along integral curves of second-order vector fields.

The velocity lift of a `C^(m + 1)` curve is `C^m`. Conversely a differentiable curve whose
velocity lift is `C^n` is `C^(n + 1)`. A curve is therefore `C^(n + 1)` exactly when it is
differentiable with `C^n` velocity lift. This is the bootstrapping step for curves solving a
first-order equation on the tangent bundle, such as geodesics.

In a tangent-bundle chart the velocity lift of a curve `c` has coordinates `(ψ ∘ c, (ψ ∘ c)')`.
Two real curves meeting at `c` whose concatenation at `c` is differentiable there have the same
velocity at `c`.

## ii. Key results

- `Manifold.curveVelocityLiftWithin` : The velocity lift of a curve within a parameter set.
- `Manifold.curveVelocityLift` : The unrestricted velocity lift of a curve.
- `Filter.EventuallyEq.curveVelocityLiftWithin_eq` : The velocity lift depends only on the germ of
  the curve and its value at the parameter.
- `Manifold.tangentMap_curveVelocityLiftWithin` : Tangent maps carry velocity lifts to velocity
  lifts. `Manifold.tangentMap_curveVelocityLift` is the unrestricted form.
- `Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt` : A curve in the tangent bundle
  whose velocity projects to the curve itself is the velocity lift of its base curve.
  `Manifold.eq_curveVelocityLift_of_hasMFDerivAt` is the unrestricted form.
- `ContMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin` : The velocity lift of a `C^n`
  curve is `C^m` at a parameter when `m + 1 ≤ n`.
- `ContMDiffOn.contMDiffOn_curveVelocityLiftWithin` : The velocity lift of a `C^n` curve is `C^m`
  on a domain with unique derivatives when `m + 1 ≤ n`.
- `ContMDiffAt.contMDiffAt_curveVelocityLift` : The unrestricted velocity lift of a `C^n` curve is
  `C^m` at a parameter when `m + 1 ≤ n`.
- `ContMDiffOn.continuousOn_curveVelocityLiftWithin` : The velocity lift of a `C¹` curve is
  continuous.
- `Manifold.contMDiffOn_succ_iff_contMDiffOn_curveVelocityLiftWithin` : A curve is `C^(n + 1)`
  exactly when it is differentiable with `C^n` velocity lift.
- `Manifold.extChartAt_tangent_curveVelocityLift` : The velocity lift of a curve in a
  tangent-bundle chart.
- `Manifold.curveVelocityLift_mem_extChartAt_tangent_source` : The velocity lift of a curve
  through the source of an extended chart lies in the source of the tangent-bundle chart over it.
- `Manifold.curveVelocityLift_eq_of_mdifferentiableAt_if_le` : Two real curves whose
  concatenation is differentiable at the junction have the same velocity there.

## iii. Table of contents

- A. The velocity lift of a curve
- B. Tangent maps of velocity lifts
- C. Curves in the tangent bundle over their velocity
- D. Regularity of the velocity lift
- E. The velocity lift in a tangent-bundle chart
- F. Velocities at a differentiable junction

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift`.

-/

@[expose] public section

open scoped ContDiff Manifold Topology

noncomputable section

/-!

## A. The velocity lift of a curve

-/

namespace Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}

variable (I) in
/-- The velocity lift of a curve to the tangent bundle: the curve `t ↦ (γ t, γ' t)`, with the
velocity taken within the parameter set `s`. It inherits the junk values of
`Manifold.curveVelocityWithin` where `γ` is not differentiable within `s`. -/
def curveVelocityLiftWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentBundle I M :=
  TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t)

variable (I) in
/-- The velocity lift of a curve, with unrestricted velocity. This is the `s = Set.univ` case of
`Manifold.curveVelocityLiftWithin`. -/
def curveVelocityLift (γ : 𝕜 → M) : 𝕜 → TangentBundle I M :=
  curveVelocityLiftWithin I γ Set.univ

/-- The defining formula for the velocity lift. -/
theorem curveVelocityLiftWithin_apply (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    curveVelocityLiftWithin I γ s t =
      TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t) := (rfl)

/-- The defining formula for the unrestricted velocity lift. -/
theorem curveVelocityLift_apply (γ : 𝕜 → M) (t : 𝕜) :
    curveVelocityLift I γ t = TotalSpace.mk' E (γ t) (curveVelocity I γ t) := by
  rw [curveVelocityLift, curveVelocityLiftWithin_apply, curveVelocityWithin_univ]

/-- The velocity lift taken within the whole parameter space is the unrestricted lift. -/
@[simp]
theorem curveVelocityLiftWithin_univ (γ : 𝕜 → M) :
    curveVelocityLiftWithin I γ Set.univ = curveVelocityLift I γ := (rfl)

/-- The velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLiftWithin_proj (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).proj = γ t := (rfl)

/-- The fibre component of the velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLiftWithin_snd (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).snd = curveVelocityWithin I γ s t := (rfl)

/-- The unrestricted velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLift_proj (γ : 𝕜 → M) (t : 𝕜) :
    (curveVelocityLift I γ t).proj = γ t := (rfl)

/-- The fibre component of the unrestricted velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLift_snd (γ : 𝕜 → M) (t : 𝕜) :
    (curveVelocityLift I γ t).snd = curveVelocity I γ t := by
  rw [curveVelocityLift_apply]

/-- Two curves which agree within `s` near `t`, and at `t`, have the same velocity lift within
`s` at `t`. No differentiability is assumed; the velocities are compared as points of the tangent
bundle, since the two curves pass through `t` at propositionally equal points. -/
theorem _root_.Filter.EventuallyEq.curveVelocityLiftWithin_eq {δ : 𝕜 → M}
    (h : γ =ᶠ[𝓝[s] t] δ) (ht : γ t = δ t) :
    curveVelocityLiftWithin I γ s t = curveVelocityLiftWithin I δ s t := by
  have hv : curveVelocityWithin I γ s t =
      tangentSpaceCast I (δ t) (γ t) (curveVelocityWithin I δ s t) := by
    rw [curveVelocityWithin_apply, curveVelocityWithin_apply, h.mfderivWithin_eq ht]
    rfl
  refine TotalSpace.ext ht ?_
  rw [curveVelocityLiftWithin_snd, curveVelocityLiftWithin_snd, hv]
  exact heq_tangentSpaceCast ht.symm _

/-!

## B. Tangent maps of velocity lifts

-/

variable
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 G H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {u : Set 𝕜}

/-- Applying the tangent map of a curve to the canonical unit tangent vector of its parameter
space gives its velocity lift. -/
theorem tangentMapWithin_unit_eq_curveVelocityLiftWithin {u : Set 𝕜} (t : 𝕜) :
    tangentMapWithin 𝓘(𝕜, 𝕜) I γ u
        (TotalSpace.mk' 𝕜 t ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) t).symm 1)) =
      curveVelocityLiftWithin I γ u t := by
  rw [curveVelocityLiftWithin_apply, curveVelocityWithin_apply]
  ext <;> simp only [tangentMapWithin_proj, tangentMapWithin_snd, heq_eq_eq]
  rw [NormedSpace.fromTangentSpace_symm_apply]

/-- Tangent maps carry the velocity lift within a parameter set to the velocity lift of the
image curve. This is the tangent-bundle form of the within-domain chain rule. -/
theorem tangentMap_curveVelocityLiftWithin
    (hf : MDifferentiableAt I J f (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ u t) :
    tangentMap I J f (curveVelocityLiftWithin I γ u t) =
      curveVelocityLiftWithin J (f ∘ γ) u t := by
  by_cases hu : UniqueMDiffWithinAt 𝓘(𝕜, 𝕜) u t
  · rw [← tangentMapWithin_unit_eq_curveVelocityLiftWithin,
      ← tangentMapWithin_unit_eq_curveVelocityLiftWithin, ← tangentMapWithin_univ,
      ← tangentMapWithin_comp_at _ hf.mdifferentiableWithinAt hγ
        (fun _ _ ↦ Set.mem_univ _) hu]
  · -- Without unique derivatives both velocities are the junk value `0`.
    have hu' : ¬ UniqueDiffWithinAt 𝕜 u t := fun h ↦ hu h.uniqueMDiffWithinAt
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu',
      curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu']
    exact TotalSpace.ext rfl (heq_of_eq (map_zero _))

/-- Tangent maps carry the unrestricted velocity lift of a differentiable curve to the velocity
lift of its image. -/
theorem tangentMap_curveVelocityLift
    (hf : MDifferentiableAt I J f (γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    tangentMap I J f (curveVelocityLift I γ t) =
      curveVelocityLift J (f ∘ γ) t := by
  simpa only [curveVelocityLiftWithin_univ] using
    tangentMap_curveVelocityLiftWithin (u := Set.univ) hf hγ.mdifferentiableWithinAt

section IsManifold

variable [IsManifold I 1 M]

/-!

## C. Curves in the tangent bundle over their velocity

-/

/-- A curve in `TM` over the velocity of its base curve is a velocity lift. If the velocity `w`
of a curve `z` in the tangent bundle at `t`, within a parameter set `s` with unique derivatives at
`t`, projects under the derivative of the bundle projection to the point `z t` itself, then `z t`
is the velocity within `s` of the base curve `r ↦ (z r).proj` at `t`. This holds along every
integral curve of a second-order vector field on `TM`. -/
theorem eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt {z : 𝕜 → TangentBundle I M} {s : Set 𝕜}
    {t : 𝕜} {w : TangentSpace I.tangent (z t)} (hs : UniqueDiffWithinAt 𝕜 s t)
    (hz : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I.tangent z s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hw : mfderiv I.tangent I (π E (TangentSpace I)) (z t) w = (z t).snd) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t := by
  have hvel : curveVelocityWithin I (fun r ↦ (z r).proj) s t = (z t).snd := by
    refine (curveVelocityWithin_map (f := π E (TangentSpace I))
      ((contMDiff_proj (TangentSpace I) (z t)).mdifferentiableAt (n := 1) one_ne_zero)
      hs hz.mdifferentiableWithinAt).trans ?_
    rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt hz hs, hw]
  rw [curveVelocityLiftWithin_apply, hvel]

/-- The all-time case of `Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt`: a
curve in `TM` whose velocity at `t` projects to `z t` is the velocity lift of its base curve at
`t`. -/
theorem eq_curveVelocityLift_of_hasMFDerivAt {z : 𝕜 → TangentBundle I M} {t : 𝕜}
    {w : TangentSpace I.tangent (z t)}
    (hz : HasMFDerivAt 𝓘(𝕜, 𝕜) I.tangent z t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hw : mfderiv I.tangent I (π E (TangentSpace I)) (z t) w = (z t).snd) :
    z t = curveVelocityLift I (fun s ↦ (z s).proj) t := by
  rw [← curveVelocityLiftWithin_univ]
  exact eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt uniqueDiffWithinAt_univ
    hz.hasMFDerivWithinAt hw

/-!

## D. Regularity of the velocity lift

-/

/-- The within-domain velocity lift of a curve that is `C^n` within a set with unique
manifold derivatives is `C^m` there when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin
    {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I n γ u t) (ht : t ∈ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u t := by
  let ι : 𝕜 → TangentBundle 𝓘(𝕜, 𝕜) 𝕜 := fun r ↦
    TotalSpace.mk' 𝕜 r ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) r).symm 1)
  have hι : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜).tangent m ι t := by
    simp only [ι, NormedSpace.fromTangentSpace_symm_apply]
    exact contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have hcomp := (hγ.contMDiffWithinAt_tangentMapWithin (x₀ := ι t) ht hmn hu).comp t
    hι.contMDiffWithinAt (fun _ hr ↦ hr)
  exact hcomp.congr (fun r _ ↦
    (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) r).symm)
    (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) t).symm

/-- The within-domain velocity lift of a `C^n` curve is `C^m` on a domain with unique manifold
derivatives, when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffOn.contMDiffOn_curveVelocityLiftWithin {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I n γ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u :=
  fun t ht ↦ (hγ t ht).contMDiffWithinAt_curveVelocityLiftWithin ht hmn hu

/-- The velocity lift of a curve that is `C^n` at a parameter is `C^m` there when
`m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocityLift {m n : ℕ∞ω}
    (hγ : ContMDiffAt 𝓘(𝕜, 𝕜) I n γ t) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLift I γ) t := by
  simpa only [contMDiffWithinAt_univ, curveVelocityLiftWithin_univ] using
    hγ.contMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin (Set.mem_univ t) hmn
      uniqueMDiffOn_univ

/-- The velocity lift of a `C^n` curve is `C^m` when `m + 1 ≤ n`. -/
theorem _root_.ContMDiff.contMDiff_curveVelocityLift {m n : ℕ∞ω}
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I n γ) (hmn : m + 1 ≤ n) :
    ContMDiff 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLift I γ) :=
  fun _ ↦ hγ.contMDiffAt.contMDiffAt_curveVelocityLift hmn

/-- The within-domain velocity lift of a `C¹` curve is continuous on a domain with unique
manifold derivatives. -/
theorem _root_.ContMDiffOn.continuousOn_curveVelocityLiftWithin {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContinuousOn (curveVelocityLiftWithin I γ u) u :=
  (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp) hu).continuousOn

/-- The velocity lift of a `C¹` curve is continuous on an open parameter set. The openness
ensures that the unrestricted velocity in `curveVelocityLift` agrees with the derivative within
the parameter set. -/
theorem _root_.ContMDiffOn.continuousOn_curveVelocityLift {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u) (hu : IsOpen u) :
    ContinuousOn (curveVelocityLift I γ) u := by
  refine (ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ hu.uniqueMDiffOn).congr
    fun t ht ↦ ?_
  rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply,
    curveVelocityWithin_of_mem_nhds (hu.mem_nhds ht)]

/-- The unrestricted case of `ContMDiffOn.continuousOn_curveVelocityLift`. -/
theorem _root_.ContMDiff.continuous_curveVelocityLift
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I 1 γ) : Continuous (curveVelocityLift I γ) := by
  rw [← continuousOn_univ, ← curveVelocityLiftWithin_univ]
  exact ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ.contMDiffOn uniqueMDiffOn_univ

/-- A curve gains one derivative over its velocity lift. A curve which is differentiable on
a parameter set with unique derivatives, and whose velocity lift within that set is `C^n` there,
is `C^(n + 1)` there. -/
theorem contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin {n : ℕ}
    [IsManifold I (n + 1) M] (hs : UniqueDiffOn 𝕜 s) (hγ : MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s)
    (hlift : ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent n (curveVelocityLiftWithin I γ s) s) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I (n + 1) γ s := by
  -- In the chart at `γ t₀`, the derivative of the chart reading of the curve is the fibre
  -- coordinate of its velocity lift in the tangent-bundle trivialization at `γ t₀`.
  intro t₀ ht₀
  let c := chartAt H (γ t₀)
  let e := trivializationAt E (TangentSpace I) (γ t₀)
  let f := extChartAt I (γ t₀) ∘ γ
  -- the parameters of `s` at which the curve is still in the chart at `γ t₀`
  let s' := s ∩ γ ⁻¹' c.source
  have hnhds : ∀ r ∈ s', γ ⁻¹' c.source ∈ 𝓝[s] r := fun r hr ↦
    (hγ r hr.1).continuousWithinAt.preimage_mem_nhdsWithin (c.open_source.mem_nhds hr.2)
  have hs' : UniqueDiffOn 𝕜 s' := fun r hr ↦ (hs r hr.1).inter' (hnhds r hr)
  have hbase : ∀ r ∈ s', γ r ∈ e.baseSet := fun r hr ↦ by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hr.2
  -- the derivative of the chart reading is the fibre coordinate of the velocity lift
  have hderiv : ∀ r ∈ s',
      HasDerivWithinAt f (e (curveVelocityLiftWithin I γ s r)).2 s' r := by
    intro r hr
    rw [curveVelocityLiftWithin_apply,
      ← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) e (hbase r hr),
      TangentBundle.continuousLinearMapAt_trivializationAt hr.2]
    exact (hasDerivWithinAt_comp_curve (mdifferentiableAt_extChartAt hr.2)
      (hasMFDerivWithinAt_curveVelocityWithin (hγ r hr.1))).mono Set.inter_subset_left
  have hfibre : ContDiffOn 𝕜 n (fun r ↦ (e (curveVelocityLiftWithin I γ s r)).2) s' := by
    have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    intro r hr
    have hsource : curveVelocityLiftWithin I γ s r ∈ e.source :=
      e.mem_source.2 (hbase r hr)
    exact ((e.contMDiffWithinAt_iff hsource).1 (hlift r hr.1)).2.contDiffWithinAt.mono
      Set.inter_subset_left
  have hf : ContDiffOn 𝕜 (n + 1) f s' :=
    (contDiffOn_succ_iff_derivWithin hs').2 ⟨fun r hr ↦ (hderiv r hr).differentiableWithinAt,
      by simp, hfibre.congr fun r hr ↦ (hderiv r hr).derivWithin (hs' r hr)⟩
  rw [contMDiffWithinAt_iff_target_of_mem_source (mem_chart_source H (γ t₀))]
  refine ⟨(hγ t₀ ht₀).continuousWithinAt, ?_⟩
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  exact (contDiffWithinAt_inter' (hnhds t₀ ⟨ht₀, mem_chart_source H (γ t₀)⟩)).1
    (hf t₀ ⟨ht₀, mem_chart_source H (γ t₀)⟩)

/-- Regularity of a curve through its velocity lift. On a parameter set with unique
derivatives, a curve is `C^(n + 1)` exactly when it is differentiable and its velocity lift is
`C^n`. -/
theorem contMDiffOn_succ_iff_contMDiffOn_curveVelocityLiftWithin {n : ℕ}
    [IsManifold I (n + 1) M] (hs : UniqueDiffOn 𝕜 s) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I (n + 1) γ s ↔
      MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s ∧
        ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent n (curveVelocityLiftWithin I γ s) s :=
  ⟨fun hγ ↦ ⟨hγ.mdifferentiableOn (by simp),
      hγ.contMDiffOn_curveVelocityLiftWithin le_rfl hs.uniqueMDiffOn⟩,
    fun h ↦ contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin hs h.1 h.2⟩

/-!

## E. The velocity lift in a tangent-bundle chart

-/

/-- The velocity lift in a tangent-bundle chart. A curve `c` differentiable at `t`, with `c t`
in the source of the extended chart `ψ` at `w₀.proj`, has velocity lift with coordinates
`(ψ (c t), (ψ ∘ c)'(t))` in the tangent-bundle chart at `w₀`. -/
theorem extChartAt_tangent_curveVelocityLift {c : 𝕜 → M} {t : 𝕜}
    (hc : MDifferentiableAt 𝓘(𝕜, 𝕜) I c t) (w₀ : TangentBundle I M)
    (hsrc : c t ∈ (extChartAt I w₀.proj).source) :
    extChartAt I.tangent w₀ (curveVelocityLift I c t) =
      (extChartAt I w₀.proj (c t), deriv (extChartAt I w₀.proj ∘ c) t) := by
  rw [((hasMFDerivAt_curveVelocity hc).hasDerivAt_extChartAt_comp hsrc).deriv]
  refine Prod.ext ?_ ?_
  · simp only [extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_fst,
      TangentBundle.coe_chartAt_fst, curveVelocityLift_proj]
  · simp only [extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_snd,
      modelWithCornersSelf_coe, id_eq, TangentBundle.coe_chartAt_snd, curveVelocityLift_proj,
      curveVelocityLift_snd]

/-- The velocity lift of a curve `c` at `t`, with `c t` in the source of the extended chart at
`w₀.proj`, lies in the source of the tangent-bundle chart at `w₀`. -/
theorem curveVelocityLift_mem_extChartAt_tangent_source {c : 𝕜 → M} {t : 𝕜}
    (w₀ : TangentBundle I M) (hc : c t ∈ (extChartAt I w₀.proj).source) :
    curveVelocityLift I c t ∈ (extChartAt I.tangent w₀).source := by
  simpa [extChartAt_source, curveVelocityLift_proj] using hc

end IsManifold

end Manifold

/-!

## F. Velocities at a differentiable junction

-/

namespace Manifold

open Set

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {γ : ℝ → N}

/-- Velocities at a differentiable junction. Let `δ` and `γ` be real curves which meet at the
parameter `c` and are differentiable there. If the curve which follows `δ` up to `c` and `γ`
after `c` is differentiable at `c`, then `δ` and `γ` have the same velocity at `c`: their
velocity lifts at `c` are the same point of the tangent bundle. -/
theorem curveVelocityLift_eq_of_mdifferentiableAt_if_le {δ : ℝ → N} {c : ℝ}
    (hjoin : δ c = γ c) (hδ : MDifferentiableAt 𝓘(ℝ, ℝ) I δ c)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ c)
    (hη : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t ↦ if t ≤ c then δ t else γ t) c) :
    curveVelocityLift I δ c = curveVelocityLift I γ c := by
  set η : ℝ → N := fun t ↦ if t ≤ c then δ t else γ t
  have hηc : η c = δ c := ite_eq_left le_rfl
  have hL : η =ᶠ[𝓝[Iic c] c] δ := eventually_nhdsWithin_of_forall fun _ ht ↦ ite_eq_left ht
  have hR : η =ᶠ[𝓝[Ici c] c] γ := eventually_nhdsWithin_of_forall fun t ht ↦ by
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | hlt
    · exact hηc.trans hjoin
    · exact ite_eq_right hlt.not_ge
  have hlift {β : ℝ → N} {u : Set ℝ} (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) I β c)
      (hu : UniqueDiffWithinAt ℝ u c) :
      curveVelocityLiftWithin I β u c = curveVelocityLift I β c := by
    rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply,
      curveVelocityWithin_subset (subset_univ u) hu hβ.mdifferentiableWithinAt,
      curveVelocityWithin_univ]
  calc curveVelocityLift I δ c = curveVelocityLiftWithin I δ (Iic c) c :=
        (hlift hδ (uniqueDiffWithinAt_Iic c)).symm
    _ = curveVelocityLiftWithin I η (Iic c) c := (hL.curveVelocityLiftWithin_eq hηc).symm
    _ = curveVelocityLiftWithin I η (Ici c) c := by
        rw [hlift hη (uniqueDiffWithinAt_Iic c), hlift hη (uniqueDiffWithinAt_Ici c)]
    _ = curveVelocityLiftWithin I γ (Ici c) c := hR.curveVelocityLiftWithin_eq (hηc.trans hjoin)
    _ = curveVelocityLift I γ c := hlift hγ (uniqueDiffWithinAt_Ici c)

end Manifold
