/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Period lattices and equivariant maps

A discrete cocompact subgroup of real coordinate space is a full lattice.

## i. Overview

A compact set of representatives bounds every linear functional vanishing on the
subgroup. Such a functional must vanish everywhere, so the subgroup spans the space.

For a family of maps commuting with lattice translations, the derivative estimate
on one compact set of representatives extends to the whole space. This lets us
invert the maps globally for parameters near a translation. When two descriptions
of a quotient identify the same points, they also induce the same topology.

## ii. Key results

- `exists_basis` expresses the subgroup as the integer span of a real basis.
- `eventually_bijective` gives uniform invertibility for nearby parameters.

## iii. Table of contents

- A. Compact representatives and a lattice basis
- B. Uniform invertibility
- C. Comparing quotient descriptions

## iv. References

The basis construction uses `Mathlib.Algebra.Module.ZLattice.Basic`.
-/

@[expose] public section
open Set Filter Module
open scoped ContDiff Topology
namespace PeriodLattice
variable {d : ℕ}
local notation "Times" => (Fin d → ℝ)

/-!

## A. Compact representatives and a lattice basis

-/

/-- A compact quotient admits a compact set meeting each coset. -/
lemma exists_compact_representatives (P : AddSubgroup Times) (h : CompactSpace (Times ⧸ P)) :
    ∃ K : Set Times, IsCompact K ∧ ∀ t : Times, ∃ s ∈ K, t - s ∈ P := by
  let q : Times → Times ⧸ P := QuotientAddGroup.mk
  let V := fun r : ℝ => q '' Metric.ball 0 r
  have ho (r) : IsOpen (V r) := QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
  have hu : univ ⊆ ⋃ r, V r := by
    intro z _
    obtain ⟨x, rfl⟩ := (show Function.Surjective q from QuotientAddGroup.mk_surjective) z
    exact mem_iUnion.mpr ⟨dist x 0 + 1, x, Metric.mem_ball.mpr (by linarith), rfl⟩
  have hm : Monotone V := fun _ _ h => image_mono (Metric.ball_subset_ball h)
  obtain ⟨r, hr⟩ := isCompact_univ.elim_directed_cover V ho hu hm.directed_le
  refine ⟨_, isCompact_closedBall (0 : Times) r, fun t => ?_⟩
  obtain ⟨s, hs, he⟩ := hr (mem_univ (q t))
  exact ⟨s, Metric.ball_subset_closedBall hs, QuotientAddGroup.eq_iff_sub_mem.mp he.symm⟩

/-- A discrete cocompact subgroup has a real basis generatingFunction it over the integers. -/
lemma exists_basis (P : AddSubgroup Times) (hd : DiscreteTopology P)
    (h : CompactSpace (Times ⧸ P)) :
    ∃ B : Basis (Fin d) ℝ Times, Submodule.span ℤ (range B) = P.toIntSubmodule := by
  let M := P.toIntSubmodule
  let S := Submodule.span ℝ (P : Set Times)
  have hs : S = ⊤ := by
    by_contra hn
    obtain ⟨f, hf, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hn) inferInstance
    obtain ⟨K, hk, hr⟩ := exists_compact_representatives P h
    obtain ⟨z, hz, _⟩ := hr 0
    obtain ⟨m, hm, hmax⟩ := hk.exists_isMaxOn ⟨z, hz⟩ f.continuous_of_finiteDimensional.continuousOn
    have hb (x : Times) : f x ≤ f m := by
      obtain ⟨s, hs, hp⟩ := hr x
      have he : f (x-s) ∈ S.map f := ⟨x-s, Submodule.subset_span hp, rfl⟩
      rw [hzero, Submodule.mem_bot, map_sub, sub_eq_zero] at he
      exact he.le.trans (hmax hs)
    apply hf
    apply LinearMap.ext
    intro x
    have h₁ := hb (m+x)
    have h₂ := hb (m-x)
    rw [map_add] at h₁
    rw [map_sub] at h₂
    rw [LinearMap.zero_apply]
    linarith
  let : DiscreteTopology M := hd
  let : IsZLattice ℝ M := ⟨hs⟩
  let B := IsZLattice.basis M
  exact ⟨B.ofZLatticeBasis ℝ, B.ofZLatticeBasis_span ℝ⟩

/-!

## B. Uniform invertibility

-/

open scoped NNReal

private lemma bijective_near_id (f : Times → Times) (hd : Differentiable ℝ f)
    (h : ∀ t, ‖fderiv ℝ f t - ContinuousLinearMap.id ℝ Times‖ < (1/2 : ℝ)) :
    Function.Bijective f := by
  let e := ContinuousLinearEquiv.refl ℝ Times
  have ha : ApproximatesLinearOn f (e : Times →L[ℝ] Times) univ (1/2) := by
    intro x hx y hy
    simpa [e] using (convex_univ : Convex ℝ (univ : Set Times)).norm_image_sub_le_of_norm_fderiv_le'
      (fun t _ => hd t) (fun t _ => (h t).le) hy hx
  have hn : Subsingleton Times ∨ (1/2 : ℝ≥0) < ‖(e.symm : Times →L[ℝ] Times)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial Times with
    | inl h => exact .inl h
    | inr h =>
      right
      rw [show (e.symm : Times →L[ℝ] Times) = ContinuousLinearMap.id ℝ Times from rfl]
      rw [show ‖ContinuousLinearMap.id ℝ Times‖₊ = 1 from
        NNReal.eq (ContinuousLinearMap.norm_id)]
      norm_num
  exact ⟨injOn_univ.mp (ha.injOn hn), ha.surjective hn⟩

/-- Smooth maps commuting with lattice translations remain bijective local
diffeomorphisms near a parameter where the map is a translation. -/
lemma eventually_bijective (P : AddSubgroup Times) (hq : CompactSpace (Times ⧸ P))
    (c : Times) (f : Times × Times → Times)
    (hs : ∀ᶠ b in 𝓝 c, ∀ t, ContDiffAt ℝ ∞ f (b, t) ∧
      ∀ l ∈ P, f (b, t+l) = f (b, t) + l)
    (hc : ∀ t, f (c, t) = f (c, 0) + t) :
    ∀ᶠ b in 𝓝 c, Function.Bijective (fun t => f (b, t)) ∧
      ∀ t, (fderiv ℝ (fun s => f (b, s)) t).IsInvertible := by
  let D := fun p : Times × Times =>
    (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ Times Times)
  let I := ContinuousLinearMap.id ℝ Times
  have hd (p : Times × Times) (hp : ContDiffAt ℝ ∞ f p) :
      HasFDerivAt (fun s => f (p.1, s)) (D p) p.2 := by
    exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)))
  have hid : I.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ Times, rfl⟩
  let W := {p : Times × Times | ‖D p - I‖ < (1/2 : ℝ) ∧ (D p).IsInvertible}
  obtain ⟨K, hk, hr⟩ := exists_compact_representatives P hq
  have hw : {c} ×ˢ K ⊆ interior W := by
    rintro ⟨b, t⟩ ⟨hb, _⟩
    have hbc : b = c := hb
    subst b
    have h := (hs.self_of_nhds t).1
    have he : D (c, t) = I := (hd (c, t) h).unique
      (((hasFDerivAt_id t).const_add (f (c, 0))).congr_of_eventuallyEq
        (Eventually.of_forall hc))
    have hD : ContinuousAt D (c, t) :=
      (h.fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp continuousAt_const
    have ht : Tendsto D (𝓝 (c, t)) (𝓝 I) := he ▸ hD.tendsto
    apply mem_interior_iff_mem_nhds.mpr
    exact (ht.eventually (Metric.ball_mem_nhds I (show (0 : ℝ) < 1/2 by norm_num))).and
      (ht.eventually hid.eventually_nhds) |>.mono fun q hq =>
        ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hq.1, hq.2⟩
  obtain ⟨V, _, ho, _, hv, hu, hw'⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hw
  filter_upwards [ho.eventually_mem (hv rfl), hs] with b hb hs'
  let g := fun s => f (b, s)
  have hg (t) : HasFDerivAt g (D (b, t)) t := hd (b, t) (hs' t).1
  have hall (t) : ‖fderiv ℝ g t - I‖ < (1/2 : ℝ) ∧ (fderiv ℝ g t).IsInvertible := by
    obtain ⟨s, hs₀, hl⟩ := hr t
    let l := t - s
    have he : s + l = t := by simp [l]
    have der : HasFDerivAt g (D (b, t)) (s+l) := by rw [he]; exact hg t
    have h₁ := (der.comp s ((hasFDerivAt_id (𝕜 := ℝ) s).add_const l)).unique
      (((hg s).add_const l).congr_of_eventuallyEq
        (show g ∘ (fun u => u+l) =ᶠ[𝓝 s] (fun u => g u + l) from
          Eventually.of_forall fun u => (hs' u).2 l hl))
    have heq : D (b, t) = D (b, s) := by simpa using h₁
    rw [(hg t).fderiv, heq]
    exact (show (b, s) ∈ W from interior_subset (hw' ⟨hb, hu hs₀⟩))
  exact ⟨bijective_near_id g (fun t => (hg t).differentiableAt) (fun t => (hall t).1),
    fun t => (hall t).2⟩

/-!

## C. Comparing quotient descriptions

-/

open Topology

/-- Two quotient maps identifying exactly the same points give homeomorphic spaces. -/
lemma homeomorph_of_same_fibres {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (he : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  let F : C(X, Y) := ⟨f, hf.continuous⟩
  let G : C(X, Z) := ⟨g, hg.continuous⟩
  have hk : Setoid.ker F = Setoid.ker G := Setoid.ext he
  have hy : ∃ e : Quotient (Setoid.ker G) ≃ₜ Y, ∀ x, e ⟦x⟧ = f x := by
    rw [← hk]
    exact ⟨IsQuotientMap.homeomorph (f := F) hf, fun _ => rfl⟩
  obtain ⟨e, h⟩ := hy
  refine ⟨e.symm.trans (IsQuotientMap.homeomorph (f := G) hg), fun x => ?_⟩
  rw [← h x, Homeomorph.trans_apply, e.symm_apply_apply]
  rfl

end PeriodLattice
