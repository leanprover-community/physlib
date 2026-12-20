/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth inverses near compact sets

A regular map that is injective on a compact set has a common inverse near that set.

## i. Overview

Local inverses can disagree on overlapping neighbourhoods. To obtain a single inverse,
consider pairs of points with the same image. Local invertibility controls pairs near
the diagonal, while injectivity and continuity separate pairs off it. Compactness then
gives a single open neighbourhood of injectivity.

## ii. Key results

- `open_image` proves openness when the source and target have equal dimension.
- `compact_inverse` constructs an inverse near a compact set.
- `smooth_inverse_near` propagates smoothness of the inverse to nearby points.

## iii. Table of contents

- A. Local inversion at a regular point
- B. Inversion along a compact set

## iv. References

We use the inverse function theorem in
`Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff`.
-/

@[expose] public section
open Set Filter Module
open scoped ContDiff Topology
namespace SmoothInverse

/-!

## A. Local inversion at a regular point

-/

/-- A regular map between spaces of equal dimension has an invertible derivative. -/
lemma equiv_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (he : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} {p : E} (hs : ContDiffAt ℝ ∞ f p)
    (hd : Function.Injective (fderiv ℝ f p)) :
    ∃ e : E ≃L[ℝ] F, HasFDerivAt f (e : E →L[ℝ] F) p := by
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (show Function.Injective (fderiv ℝ f p).toLinearMap from hd)
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f p)
    (LinearMap.ker_eq_bot.mpr hd) (LinearMap.range_eq_top.mpr h),
    (hs.differentiableAt (by simp)).hasFDerivAt⟩

/-- A local left inverse of a smooth regular map in equal dimensions is smooth. -/
lemma smooth_left_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → E} {p : E} (hs : ContDiffAt ℝ ∞ f p)
    (hd : Function.Injective (fderiv ℝ f p)) (hl : ∀ᶠ q in 𝓝 p, g (f q) = q) :
    ContDiffAt ℝ ∞ g (f p) := by
  obtain ⟨e, he⟩ := equiv_derivative rfl hs hd
  exact (hs.to_localInverse he (by simp)).congr_of_eventuallyEq
    ((hs.hasStrictFDerivAt he (by simp)).localInverse_unique hl)

/-- A regular map between spaces of equal dimension sends open sets to open sets. -/
lemma open_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (he : finrank ℝ E = finrank ℝ F)
    {S : Set E} (ho : IsOpen S) (f : E → F)
    (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hi : ∀ x ∈ S, Function.Injective (fderiv ℝ f x)) : IsOpen (f '' S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, hd⟩ := equiv_derivative he (hs x hx) (hi x hx)
  rw [← ((hs x hx).hasStrictFDerivAt hd (by simp)).map_nhds_eq_of_equiv]
  exact image_mem_map (ho.mem_nhds hx)

/-- The inverse on an open set of injectivity is smooth at each regular value. -/
lemma smooth_invFunOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (ho : IsOpen S)
    {f : E → E} (hi : InjOn f S) {p : E} (hp : p ∈ S)
    (hs : ContDiffAt ℝ ∞ f p) (hd : Function.Injective (fderiv ℝ f p)) :
    ContDiffAt ℝ ∞ (Function.invFunOn f S) (f p) := by
  exact smooth_left_inverse hs hd
    ((ho.eventually_mem hp).mono fun _ hq => hi.leftInvOn_invFunOn hq)

/-!

## B. Inversion along a compact set

-/

/-- A single smooth inverse works locally at every point of a compact set of injectivity. -/
lemma compact_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K) {f : E → E}
    (hi : InjOn f K) (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hd : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ∀ x ∈ K, ContDiffAt ℝ ∞ g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) := by
  have hstrict (x) (hx : x ∈ K) := equiv_derivative rfl (hs x hx) (hd x hx)
  let W := {p : E × E | f p.1 = f p.2 → p.1 = p.2}
  have hw : K ×ˢ K ⊆ interior W := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases h : f x = f y
    · have hxy : x = y := hi hx hy h
      subst y
      obtain ⟨e, he⟩ := hstrict x hx
      have hl := ((hs x hx).hasStrictFDerivAt he (by simp)).eventually_left_inverse
      filter_upwards [continuousAt_fst.eventually hl, continuousAt_snd.eventually hl] with p hp hq
      exact fun h => hp.symm.trans ((congrArg _ h).trans hq)
    · have h₁ : ContinuousAt (fun p : E × E => f p.1) (x, y) :=
        (hs x hx).continuousAt.comp continuousAt_fst
      have h₂ : ContinuousAt (fun p : E × E => f p.2) (x, y) :=
        (hs y hy).continuousAt.comp continuousAt_snd
      filter_upwards [(h₁.prodMk_nhds h₂).eventually
        (isClosed_diagonal.isOpen_compl.eventually_mem
          (show (f x, f y) ∈ (diagonal E)ᶜ from h))] with p hp
      exact fun h => (hp h).elim
  obtain ⟨u, v, hu, hv, hku, hkv, huv⟩ :=
    generalized_tube_lemma hk hk isOpen_interior hw
  have hinj : InjOn f (u ∩ v) := fun a ha b hb => interior_subset (huv (a := (a, b)) ⟨ha.1, hb.2⟩)
  refine ⟨Function.invFunOn f (u ∩ v), fun x hx => ?_⟩
  have hl := (hu.inter hv).eventually_mem (show x ∈ u ∩ v from ⟨hku hx, hkv hx⟩)
  have hg := hl.mono fun _ hz => hinj.leftInvOn_invFunOn hz
  obtain ⟨e, he⟩ := hstrict x hx
  have h := (hs x hx).hasStrictFDerivAt he (by simp)
  have heq := h.localInverse_unique hg
  refine ⟨((hs x hx).to_localInverse he (by simp)).congr_of_eventuallyEq heq, ?_, hg⟩
  filter_upwards [heq, h.eventually_right_inverse] with y hy hy'
  exact (congrArg f hy).trans hy'

/-- The local inverse stays smooth near the image if the map stays smooth near the point. -/
lemma smooth_inverse_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → E} {z : E}
    (hs : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g (f z))
    (hr : ∀ᶠ y in 𝓝 (f z), f (g y) = y) (hl : ∀ᶠ x in 𝓝 z, g (f x) = x) :
    ∀ᶠ y in 𝓝 (f z), ContDiffAt ℝ ∞ g y := by
  have ht : Tendsto g (𝓝 (f z)) (𝓝 z) := by
    simpa only [hl.self_of_nhds] using hg.continuousAt.tendsto
  have h₁ : ContDiffAt ℝ 1 g (f z) := hg.of_le (by simp)
  filter_upwards [ht.eventually hs, ht.eventually hl.eventually_nhds, hr,
    h₁.eventually (by simp)] with y hy hleft hright hd
  have df := (hy.differentiableAt (by simp)).hasFDerivAt
  have dg := (hd.differentiableAt (by simp)).hasFDerivAt
  rw [← hright] at dg
  have he := ((dg.comp _ df).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 (g y)] g ∘ f from (show g ∘ f =ᶠ[𝓝 (g y)] id from hleft).symm)).fderiv
  rw [fderiv_id] at he
  have hinj : Function.Injective (fderiv ℝ f (g y)) := by
    intro a b hab
    exact (DFunLike.congr_fun he a).trans
      ((congrArg (fderiv ℝ g (f (g y))) hab).trans (DFunLike.congr_fun he b).symm)
  exact hright ▸ smooth_left_inverse hy hinj hleft

end SmoothInverse
