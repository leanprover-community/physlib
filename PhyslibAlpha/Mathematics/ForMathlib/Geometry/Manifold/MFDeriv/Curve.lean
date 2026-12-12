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
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!

# Curves in a manifold and their velocities

The chain rule along a curve in a manifold, the velocity of a curve and the velocities of families
of curves.

## i. Overview

A curve `γ : 𝕜 → M` in a manifold has a one-dimensional parameter. A function on `M` composed with
the curve therefore has an ordinary derivative `HasDerivWithinAt` rather than only a manifold
differential. Mathlib's composition lemmas for `mvfderiv` are stated for a manifold source and its
composition lemmas for `deriv` for a normed-space source, so neither produces that derivative. This
file proves the resulting chain rule.

The velocity `curveVelocityWithin I γ s t` of a curve within a parameter set `s` is its manifold
derivative within `s` evaluated at the unit tangent vector. The unrestricted velocity is
`curveVelocity I γ t`. Velocities transform under a differentiable map by its differential. For a
curve in a normed space they are ordinary derivatives. Read in the extended chart centred at the
current point the curve differentiates to its velocity. Read in any fixed extended chart its
velocity becomes the coordinate expression of the velocity.

The last section treats a family `f : F → 𝕜 → M` of curves. The velocity of each curve is the
differential of the uncurried family in the direction of the curve parameter.

## ii. Key results

- `Manifold.hasDerivWithinAt_comp_curve` : the chain rule along a curve.
- `Manifold.hasDerivAt_comp_curve` : the unrestricted chain rule along a curve.
- `Manifold.curveVelocityWithin` : the velocity of a curve within a parameter set.
- `Manifold.curveVelocity` : the unrestricted velocity of a curve.
- `Manifold.curveVelocityWithin_map` : the velocity of the image of a curve under a differentiable
  map is the differential applied to the velocity.
- `Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt` : a velocity witnessed by
  `HasMFDerivWithinAt` is the velocity where the derivative is unique.
- `Manifold.curveVelocityWithin_Icc_eq_of_subset` : on a subinterval the velocity agrees with the
  velocity within the larger interval.
- `Manifold.curveVelocity_eq_deriv` : the velocity of a curve in a normed space is its derivative.
- `Manifold.hasDerivWithinAt_extChartAt_comp_curve` : the curve read in the chart at the current
  point has the velocity as derivative.
- `Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve` : the derivative within `s` of a
  `C²` curve read in the chart at its current point is differentiable within `s`.
- `HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp` : a curve read in a fixed extended chart
  has the coordinate expression of its velocity within a set as derivative.
- `HasMFDerivAt.hasDerivAt_extChartAt_comp` : the unrestricted version of the previous result.
- `MDifferentiableAt.curveVelocity_comp_mfderiv` : the chain rule for the velocity of a curve
  through a normed space.
- `Manifold.curveVelocity_eq_mfderiv_snd` : the velocity of a curve in a family is the
  differential of the uncurried family in the direction of the curve parameter.

## iii. Table of contents

- A. Differentiating along a curve in a manifold
- B. The velocity of a curve
- C. Velocities of families of curves

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.MFDeriv.Curve`.

-/

/-! ## A. Differentiating along a curve in a manifold -/

@[expose] public section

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

/-- The chain rule along a curve. If `g` is a normed-space-valued function which is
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

/-- The manifold derivative of a curve, read in a chart.  A curve has the velocity `w` within
the parameter set `s` at `t` exactly when it is continuous there and its reading in the extended
chart centred at `γ t` has the derivative `w`.  This is the definition of `HasMFDerivWithinAt`
once the extended chart of the parameter line is recognised as the identity. -/
theorem hasMFDerivWithinAt_curve_iff :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w) ↔
      ContinuousWithinAt γ s t ∧ HasDerivWithinAt (extChartAt I (γ t) ∘ γ) w s t := by
  unfold HasMFDerivWithinAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Set.preimage_id_eq, id_eq, ModelWithCorners.range_eq_univ,
    Set.inter_univ, Function.comp_id]
  -- `HasDerivWithinAt` is by definition `HasFDerivWithinAt` with the derivative
  -- `(1 : 𝕜 →L[𝕜] 𝕜).smulRight w`, and `tangentSpaceCastModel` is the identity of the model
  -- spaces, so the two sides agree.
  rfl

/-- The unrestricted case of `Manifold.hasMFDerivWithinAt_curve_iff`. -/
theorem hasMFDerivAt_curve_iff :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w) ↔
      ContinuousAt γ t ∧ HasDerivAt (extChartAt I (γ t) ∘ γ) w t := by
  refine hasMFDerivWithinAt_univ.symm.trans ?_
  rw [hasMFDerivWithinAt_curve_iff, continuousWithinAt_univ]
  -- `w` lives in `TangentSpace I (γ t)`, so `rw` cannot match `hasDerivWithinAt_univ`, whose
  -- derivative lives in `E`; the two types agree up to unfolding.
  exact and_congr_right' hasDerivWithinAt_univ

/-! ## B. The velocity of a curve -/

variable (I) in
/-- The velocity of the curve `γ` at the parameter `t`, taken within the parameter set `s`: the
value at the unit tangent vector of the manifold derivative of `γ` within `s`.  Where `γ` is not
differentiable within `s` at `t`, or where the derivative within `s` is not unique there
(`Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt`), this carries Mathlib's
junk value `0`. -/
def curveVelocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  mfderivWithin 𝓘(𝕜, 𝕜) I γ s t (1 : 𝕜)

variable (I) in
/-- The velocity of the curve `γ` at the parameter `t`, with unrestricted derivative.  This is the
`s = Set.univ` case of `Manifold.curveVelocityWithin`. -/
def curveVelocity (γ : 𝕜 → M) (t : 𝕜) : TangentSpace I (γ t) :=
  curveVelocityWithin I γ Set.univ t

@[simp]
theorem curveVelocityWithin_univ : curveVelocityWithin I γ Set.univ = curveVelocity I γ :=
  (rfl)

/-- The velocity within `s` is the derivative within `s` evaluated at the unit tangent vector.
This restates the definition, whose body is not exposed across the module boundary. -/
theorem curveVelocityWithin_apply :
    curveVelocityWithin I γ s t = mfderivWithin 𝓘(𝕜, 𝕜) I γ s t (1 : 𝕜) :=
  (rfl)

/-- Where the derivative within `s` is not unique, the velocity within `s` is Mathlib's junk
value `0`. -/
theorem curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt
    (hu : ¬ UniqueDiffWithinAt 𝕜 s t) : curveVelocityWithin I γ s t = 0 := by
  have h : mfderivWithin 𝓘(𝕜, 𝕜) I γ s t = 0 := by
    by_cases hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t
    · have hf : fderivWithin 𝕜 (writtenInExtChartAt 𝓘(𝕜, 𝕜) I t γ)
          ((extChartAt 𝓘(𝕜, 𝕜) t).symm ⁻¹' s ∩ Set.range 𝓘(𝕜, 𝕜)) ((extChartAt 𝓘(𝕜, 𝕜) t) t) = 0 :=
        fderivWithin_zero_of_not_uniqueDiffWithinAt (by simpa using hu)
      rw [hγ.mfderivWithin, hf]
      simp
    · exact mfderivWithin_zero_of_not_mdifferentiableWithinAt hγ
  rw [curveVelocityWithin_apply, h]
  exact zero_apply _

/-- The unrestricted velocity is the unrestricted derivative evaluated at the unit tangent
vector. -/
theorem curveVelocity_apply : curveVelocity I γ t = mfderiv 𝓘(𝕜, 𝕜) I γ t (1 : 𝕜) := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_apply, mfderivWithin_univ]

/-- The derivative of a curve sends a scalar `c` to `c` times the velocity. -/
theorem mfderiv_apply_eq_smul_curveVelocity (c : 𝕜) :
    mfderiv 𝓘(𝕜, 𝕜) I γ t c = c • curveVelocity I γ t := by
  rw [curveVelocity_apply]
  -- On the tangent space `𝕜`, the scalar action is multiplication, so `c • 1 = c`.
  exact (congrArg _ (mul_one c).symm).trans ((mfderiv 𝓘(𝕜, 𝕜) I γ t).map_smul c (1 : 𝕜))

/-- The derivative of a curve is injective exactly when its velocity is nonzero. -/
theorem injective_mfderiv_iff_curveVelocity_ne_zero :
    Function.Injective (mfderiv 𝓘(𝕜, 𝕜) I γ t) ↔ curveVelocity I γ t ≠ 0 := by
  -- The tangent space `TangentSpace 𝓘(𝕜, 𝕜) t` is `𝕜` by definition, so its vectors are scalars.
  refine ⟨fun h h0 ↦ one_ne_zero (α := 𝕜) (h (a₁ := (1 : 𝕜)) (a₂ := (0 : 𝕜)) ?_),
    fun h (c₁ c₂ : 𝕜) hc ↦ ?_⟩
  · rw [mfderiv_apply_eq_smul_curveVelocity, mfderiv_apply_eq_smul_curveVelocity, h0, smul_zero,
      smul_zero]
  · rw [mfderiv_apply_eq_smul_curveVelocity c₁, mfderiv_apply_eq_smul_curveVelocity c₂] at hc
    exact smul_left_injective 𝕜 h hc

/-- The velocity of the image of a curve under a differentiable map is the differential of the
map applied to the velocity of the curve. The derivative within the parameter set is uniquely
determined at `t`. -/
theorem curveVelocityWithin_map
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : MDifferentiableAt I J f (γ t))
    (hs : UniqueDiffWithinAt 𝕜 s t)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    curveVelocityWithin J (f ∘ γ) s t =
      mfderiv I J f (γ t) (curveVelocityWithin I γ s t) := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply]
  rw [mfderiv_comp_mfderivWithin t hf hγ hs.uniqueMDiffWithinAt]
  rfl

/-- The velocity of the image of a curve under a differentiable map is the differential of the
map applied to the velocity of the curve: the `s = Set.univ` case of `curveVelocityWithin_map`. -/
theorem curveVelocity_map
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : MDifferentiableAt I J f (γ t)) (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    curveVelocity J (f ∘ γ) t = mfderiv I J f (γ t) (curveVelocity I γ t) := by
  simpa only [curveVelocityWithin_univ] using
    curveVelocityWithin_map hf uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt

/-- A continuous linear map out of the scalar model is determined by its value at `1`; this is the
shape in which Mathlib's integral-curve API presents the velocity of a curve. -/
theorem mfderivWithin_eq_smulRight_curveVelocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    mfderivWithin 𝓘(𝕜, 𝕜) I γ s t = (1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocityWithin I γ s t) :=
  -- Reducing to the value at `1` needs `TangentSpace 𝓘(𝕜, 𝕜) t` to unfold to `𝕜`.
  ContinuousLinearMap.ext_ring (one_smul 𝕜 _).symm

/-- A curve differentiable within `s` at `t` has `Manifold.curveVelocityWithin` as its
velocity there. -/
theorem hasMFDerivWithinAt_curveVelocityWithin (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocityWithin I γ s t)) :=
  hγ.hasMFDerivWithinAt.congr_mfderiv (mfderivWithin_eq_smulRight_curveVelocityWithin γ s t)

/-- The unrestricted case of `Manifold.hasMFDerivWithinAt_curveVelocityWithin`. -/
theorem hasMFDerivAt_curveVelocity (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocity I γ t)) :=
  hasMFDerivWithinAt_univ.mp (hasMFDerivWithinAt_curveVelocityWithin hγ.mdifferentiableWithinAt)

/-- The derivative along a differentiable curve is the differential on its velocity. -/
theorem deriv_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    deriv (g ∘ γ) t = mvfderiv I g (γ t) (curveVelocity I γ t) :=
  (hasDerivAt_comp_curve hg (hasMFDerivAt_curveVelocity hγ)).deriv

/-- A velocity witnessed by a `HasMFDerivWithinAt` statement is *the* velocity, as soon as the
derivative within the parameter set is unique. -/
theorem curveVelocityWithin_eq_of_hasMFDerivWithinAt
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hs : UniqueDiffWithinAt 𝕜 s t) : curveVelocityWithin I γ s t = w := by
  rw [curveVelocityWithin_apply,
    hγ.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs)]
  exact one_smul 𝕜 w

/-- Restricting the parameter set does not change the velocity of a differentiable curve when
the smaller set has a unique derivative at the parameter. -/
theorem curveVelocityWithin_subset {u : Set 𝕜} (hus : u ⊆ s)
    (hu : UniqueDiffWithinAt 𝕜 u t) (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    curveVelocityWithin I γ u t = curveVelocityWithin I γ s t := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
    mfderivWithin_subset hus hu.uniqueMDiffWithinAt hγ]

open Set in
/-- On a nondegenerate subinterval `[c, d] ⊆ [a, b]`, the velocity of a curve within `[c, d]`
agrees at every point of `[c, d]` with its velocity within `[a, b]`, provided the curve is
differentiable at all interior points of `(a, b)`. -/
theorem curveVelocityWithin_Icc_eq_of_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} {a b c d x : ℝ}
    (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b) (hx : x ∈ Icc c d)
    (hγ : ∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    curveVelocityWithin I γ (Icc c d) x = curveVelocityWithin I γ (Icc a b) x := by
  have hxab : x ∈ Icc a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
  by_cases hxo : x ∈ Ioo a b
  · rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hcd _ hx)
        (hγ _ hxo).mdifferentiableWithinAt,
      curveVelocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc (hac.trans_lt (hcd.trans_le hdb)) _ hxab)
        (hγ _ hxo).mdifferentiableWithinAt]
  · have hset : Icc c d =ᶠ[𝓝 x] Icc a b := by
      rcases hxab.1.eq_or_lt with hax | hax
      · have hca : c = a := le_antisymm (hax ▸ hx.1) hac
        rw [← hax, hca]
        filter_upwards [Iio_mem_nhds (hca ▸ hcd)] with t ht
        exact ⟨fun h ↦ ⟨h.1, ht.le.trans hdb⟩, fun h ↦ ⟨h.1, ht.le⟩⟩
      · have hxb : x = b := hxab.2.eq_or_lt.resolve_right fun hlt ↦ hxo ⟨hax, hlt⟩
        have hdb' : d = b := le_antisymm hdb (hxb ▸ hx.2)
        rw [hxb, hdb']
        filter_upwards [Ioi_mem_nhds (hdb' ▸ hcd)] with t ht
        exact ⟨fun h ↦ ⟨hac.trans ht.le, h.2⟩, fun h ↦ ⟨ht.le, h.2⟩⟩
    simp only [curveVelocityWithin_apply, mfderivWithin_congr_set hset]

/-- The velocity within `s` of a curve in a normed space, read in its own model, is its derivative
within `s`. -/
@[simp]
theorem curveVelocityWithin_eq_derivWithin {γ : 𝕜 → F} :
    curveVelocityWithin 𝓘(𝕜, F) γ s t = derivWithin γ s t := by
  rw [curveVelocityWithin_apply, mfderivWithin_eq_fderivWithin]
  exact fderivWithin_derivWithin (f := γ) (s := s) (x := t)

/-- The velocity of a curve in a normed space, read in its own model, is its derivative. -/
@[simp]
theorem curveVelocity_eq_deriv {γ : 𝕜 → F} : curveVelocity 𝓘(𝕜, F) γ t = deriv γ t := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_eq_derivWithin, derivWithin_univ]

/-- Reading the curve in the extended chart centred at the *current* point differentiates it to
the velocity itself: the derivative of that chart at its own centre is the identity. -/
theorem hasDerivWithinAt_extChartAt_comp_curve
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivWithinAt (extChartAt I (γ t) ∘ γ) w s t :=
  (hasMFDerivWithinAt_curve_iff.1 hγ).2

/-- The unrestricted case of `Manifold.hasDerivWithinAt_extChartAt_comp_curve`. -/
theorem hasDerivAt_extChartAt_comp_curve
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivAt (extChartAt I (γ t) ∘ γ) w t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_extChartAt_comp_curve hγ.hasMFDerivWithinAt)

/-- A model-space curve through the centre of an extended chart has the same velocity after
composition with the inverse chart, provided the chart target is a neighbourhood of the centre. -/
theorem curveVelocity_chartInverse_eq
    (x : M) {γ : 𝕜 → E} {v : E}
    (htarget : (extChartAt I x).target ∈ nhds (extChartAt I x x))
    (hγt : γ t = extChartAt I x x) (hγ : HasDerivAt γ v t) :
    curveVelocity I ((extChartAt I x).symm ∘ γ) t = v := by
  have hc : MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm (γ t) := by
    rw [hγt]
    exact ((contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt htarget).mdifferentiableAt
      one_ne_zero
  have hdiff := hc.comp t hγ.differentiableAt.mdifferentiableAt
  have hbase : ((extChartAt I x).symm ∘ γ) t = x := by simp [Function.comp_def, hγt]
  have heq : (extChartAt I x) ∘ ((extChartAt I x).symm ∘ γ) =ᶠ[nhds t] γ := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hγt.symm ▸ htarget)] with s hs
    exact (extChartAt I x).right_inv hs
  have hvel := hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hdiff)
  rw [hbase] at hvel
  exact hvel.unique (hγ.congr_of_eventuallyEq heq)

/-- The derivative within `s` of a curve continuous within `s` at `t`, read in the chart centred
at the current point, is its velocity within `s`.  Where the curve is not differentiable within `s`
at `t`, or where the derivative within `s` is not unique, both sides are Mathlib's junk value
`0`. -/
theorem derivWithin_extChartAt_comp_curve (hγ : ContinuousWithinAt γ s t) :
    derivWithin (extChartAt I (γ t) ∘ γ) s t = curveVelocityWithin I γ s t := by
  by_cases hd : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t
  · by_cases hs : UniqueDiffWithinAt 𝕜 s t
    · exact (hasDerivWithinAt_extChartAt_comp_curve
        (hasMFDerivWithinAt_curveVelocityWithin hd)).derivWithin hs
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hs,
        curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hs]
      -- The zero of `E` and the zero of `TangentSpace I (γ t)` agree by definition.
      rfl
  · -- A continuous curve whose chart reading is differentiable is differentiable as a curve.
    have hchart : ¬ DifferentiableWithinAt 𝕜 (extChartAt I (γ t) ∘ γ) s t := fun h ↦
      hd (hasMFDerivWithinAt_curve_iff.2 ⟨hγ, h.hasDerivWithinAt⟩).mdifferentiableWithinAt
    rw [derivWithin_zero_of_not_differentiableWithinAt hchart, curveVelocityWithin_apply,
      mfderivWithin_zero_of_not_mdifferentiableWithinAt hd]
    rfl

/-- For a `C²` manifold-valued curve, the second within-derivative of its reading in the chart at
`γ t` is a genuine derivative of the first within-derivative.  This is the regularity needed to
read a second-order equation in coordinates without either `derivWithin` taking its junk value. -/
theorem hasDerivWithinAt_derivWithin_extChartAt_comp_curve
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I 2 γ s t) (hs : UniqueDiffOn 𝕜 s) (ht : t ∈ s) :
    HasDerivWithinAt (derivWithin (extChartAt I (γ t) ∘ γ) s)
      (derivWithin (derivWithin (extChartAt I (γ t) ∘ γ) s) s t) s t := by
  have hchart : ContDiffWithinAt 𝕜 2 (extChartAt I (γ t) ∘ γ) s t :=
    ((contMDiffWithinAt_iff_target.mp hγ).2).contDiffWithinAt
  have hderiv : ContDiffWithinAt 𝕜 1 (derivWithin (extChartAt I (γ t) ∘ γ) s) s t :=
    hchart.derivWithin hs (by norm_num) ht
  exact hderiv.differentiableWithinAt (by norm_num) |>.hasDerivWithinAt

/-- On a parameter set which is a neighbourhood of `t`, the restricted velocity is the
unrestricted one. -/
theorem curveVelocityWithin_of_mem_nhds (hs : s ∈ 𝓝 t) :
    curveVelocityWithin I γ s t = curveVelocity I γ t := by
  rw [curveVelocityWithin_apply, curveVelocity_apply, mfderivWithin_of_mem_nhds hs]


end Manifold

namespace HasMFDerivWithinAt

open Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {x : M} {w : TangentSpace I (γ t)}

/-- Reading a curve in a fixed extended chart converts its within-set velocity to its
coordinate expression. This includes derivatives at interval endpoints. -/
theorem hasDerivWithinAt_extChartAt_comp
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivWithinAt ((extChartAt I x) ∘ γ)
      (tangentCoordChange I (γ t) x (γ t) w) s t := by
  replace hsrc := extChartAt_source I x ▸ hsrc
  have hderiv := Manifold.hasDerivWithinAt_comp_curve
    (mdifferentiableAt_extChartAt (I := I) hsrc) hγ
  convert hderiv using 1
  simp only [mvfderiv]
  rw [(hasMFDerivAt_extChartAt (I := I) hsrc).mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange hsrc]
  rfl

end HasMFDerivWithinAt

namespace HasMFDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {t : 𝕜}

/-- A curve with velocity `w` at time `t`, read in any fixed extended chart containing its value,
has velocity the coordinate expression of `w` in that chart. For an integral curve this says
that, read in the chart, it solves the coordinate equation of the field. -/
theorem hasDerivAt_extChartAt_comp [IsManifold I 1 M] {γ : 𝕜 → M} {x : M}
    {w : TangentSpace I (γ t)} (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivAt ((extChartAt I x) ∘ γ) (tangentCoordChange I (γ t) x (γ t) w) t :=
  (hγ.hasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp hsrc).hasDerivAt Filter.univ_mem

end HasMFDerivAt

end

/-!

## C. Velocities of families of curves

-/

noncomputable section

open scoped ContDiff Manifold Topology

section

open scoped ContDiff Manifold Topology

section

namespace MDifferentiableAt

open Bundle Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {t : 𝕜}

/-- The manifold chain rule for the velocity of a curve. If `g` is a curve through a normed
space with velocity `w`, then the velocity of `f ∘ g` is the manifold differential of `f`
applied to `w`. -/
theorem curveVelocity_comp_mfderiv {f : F → M} {g : 𝕜 → F} {w : F}
    (hf : MDifferentiableAt 𝓘(𝕜, F) I f (g t)) (hg : HasDerivAt g w t) :
    curveVelocity I (f ∘ g) t = mfderiv 𝓘(𝕜, F) I f (g t) w := by
  simpa only [curveVelocityWithin_univ, curveVelocity_eq_deriv, hg.deriv] using
    curveVelocityWithin_map hf uniqueDiffWithinAt_univ
      hg.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt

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

variable {u : 𝕜}

/-- The velocity of a curve in a family. The velocity of the curve `f u` of a
family `f : F → 𝕜 → M` is the differential of the uncurried family in the direction of the
curve parameter. -/
theorem curveVelocity_eq_mfderiv_snd {f : F → 𝕜 → M} {u : F}
    (hf : MDifferentiableAt 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ f z.1 z.2) (u, t)) :
    curveVelocity I (f u) t =
      mfderiv 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ f z.1 z.2) (u, t) ((0 : F), (1 : 𝕜)) :=
  hf.curveVelocity_comp_mfderiv (g := fun r : 𝕜 ↦ (u, r))
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))

end Surface

end Manifold

end

end

end
