/-
Copyright (c) 2026 Code-yD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Code-yD
-/
module
public import Mathlib.Algebra.Module.ZLattice.Basic
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.GeneratingFunction

/-!
# Normalisation of the actions and angles

The normalised angles have a common period lattice on nearby levels.

## i. Overview

Choose a basis of the period lattice. Extend the action integrals linearly in
the cycle variable, using the original joint times as the reference coordinates.
The resulting action map has identity derivative on the central level.
Transform the angles by the inverse transpose of the action derivative.
This preserves the symplectic form and makes the periods independent of the level.

A periodic perturbation of a translation stays bijective on the whole covering
space when its derivative stays sufficiently close to the identity. Compactness
of the quotient makes this estimate uniform in the angle variables.

## ii. Key results

- `period_basis` constructs a real basis generating the period lattice over the integers.
- `TorusFamily.angles_canonical` proves the canonical identity after normalisation.
- `TorusFamily.angles_period` computes the new angle periods.
- `periodic_bijective` extends bijectivity from the central level.

## iii. Table of contents

- A. Period lattices
- B. Action coordinates
- C. Normalised angles
- D. Uniform invertibility

## iv. References

See `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.GeneratingFunction`
for the unnormalised action integrals and angle covectors.
-/
@[expose] public section
open Set Filter Module
open scoped ContDiff Topology
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))
local notation "Times" => (Fin d → ℝ)

/-!

## A. Period lattices

-/

lemma compact_reps (P : AddSubgroup Times) (h : CompactSpace (Times ⧸ P)) :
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

lemma period_basis (P : AddSubgroup Times) (hd : DiscreteTopology P)
    (h : CompactSpace (Times ⧸ P)) :
    ∃ B : Basis (Fin d) ℝ Times, Submodule.span ℤ (range B) = P.toIntSubmodule := by
  let M := P.toIntSubmodule
  let S := Submodule.span ℝ (P : Set Times)
  have hs : S = ⊤ := by
    by_contra hn
    obtain ⟨f, hf, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hn) inferInstance
    obtain ⟨K, hk, hr⟩ := compact_reps P h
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
    change f x = 0
    linarith
  let : DiscreteTopology M := hd
  let : IsZLattice ℝ M := ⟨hs⟩
  let := ZLattice.module_free ℝ M
  let := ZLattice.module_finite ℝ M
  have hr : finrank ℤ M = d := by rw [ZLattice.rank ℝ M, finrank_pi, Fintype.card_fin]
  let B := finBasisOfFinrankEq ℤ M hr
  exact ⟨B.ofZLatticeBasis ℝ, B.ofZLatticeBasis_span ℝ⟩

/-!

## B. Action coordinates

-/

/-- The pairing of a joint time with an action vector. -/
noncomputable def pairing : Times →L[ℝ] Times →L[ℝ] ℝ :=
  ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

lemma pairing_apply (v w : Times) : pairing v w = ∑ i, v i * w i := by
  simp [pairing, sum_apply]

lemma pairing_comm (v w : Times) : pairing v w = pairing w v := by
  simp [pairing_apply, mul_comm]

lemma pairing_single (v : Times) (i : Fin d) : pairing (Pi.single i 1) v = v i := by
  simp [pairing_apply, Pi.single_apply]

lemma pairing_coords (f : Times →L[ℝ] ℝ) (w : Times) :
    pairing (fun i => f (Pi.single i 1)) w = f w := by
  have he : w = ∑ i, w i • (Pi.single i 1 : Times) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [he]
  simp [pairing_apply, mul_comm]

namespace TorusFamily
variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  {LI : LiouvilleIntegrableOn U H} {x : Phase(d)} {c : Fin d → ℝ}
  {hc : IsCompact (connectedComponentIn (LI.jointLevel c) x)}
  {y : connectedComponentIn (LI.jointLevel c) x} (A : LI.TorusFamily hc y)
  (B : Basis (Fin d) ℝ (Fin d → ℝ))
  (hB : Submodule.span ℤ (range B) = (LI.periods hc y).toIntSubmodule)

/-- Components of the linear extension of the cycle integrals. -/
noncomputable def actions (b : Times) : Times :=
  fun i => B.constr ℝ (fun j => A.action (B j) b) (Pi.single i 1)

lemma smooth_actions {b : Times} (hb : b ∈ A.base) :
    ContDiffAt ℝ ∞ (A.actions B) b := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [actions, Basis.constr_apply_fintype]
  apply ContDiffAt.sum
  intro j _
  have h (s : Times) := (A.smooth_generating (p := (b, s)) hb).comp b
    (contDiffAt_id.prodMk (contDiffAt_const (c := s)))
  exact contDiffAt_const (c := B.repr (Pi.single i 1) j) |>.smul ((h (B j)).sub (h 0))

include hB in
lemma basis_period (i : Fin d) : B i ∈ LI.periods hc y := by
  change B i ∈ (LI.periods hc y).toIntSubmodule
  rw [← hB]
  exact Submodule.subset_span (mem_range_self _)

include hB in
lemma pairing_action {b : Times} (hb : b ∈ A.base) {l : Times} (hl : l ∈ LI.periods hc y) :
    pairing l (A.actions B b) = A.action l b := by
  have hmem : l ∈ Submodule.span ℤ (range B) := hB.symm ▸
    (show l ∈ (LI.periods hc y).toIntSubmodule from hl)
  clear hl
  induction hmem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    let f := (B.constr ℝ (fun j => A.action (B j) b)).toContinuousLinearMap
    rw [pairing_comm]
    exact (pairing_coords f (B i)).trans (B.constr_basis ℝ _ i)
  | zero => simp [action]
  | add a z ha hz h₁ h₂ =>
    have hp : z ∈ LI.periods hc y := (show z ∈ (LI.periods hc y).toIntSubmodule from hB ▸ hz)
    have he := A.generating_period hb hp a
    rw [map_add, add_apply, h₁, h₂]
    unfold action at *
    linarith
  | smul r a ha he =>
    have hp : a ∈ LI.periods hc y := (show a ∈ (LI.periods hc y).toIntSubmodule from hB ▸ ha)
    have hadd (k : ℤ) : A.action ((k+1) • a) b = A.action (k • a) b + A.action a b := by
      rw [add_smul, one_smul]
      have h := A.generating_period hb hp (k • a)
      unfold action at *
      linarith
    induction r using Int.induction_on with
    | zero => simp [action]
    | succ n ih => rw [hadd, ← ih, ← he, add_smul, one_smul, map_add, add_apply]
    | pred n ih =>
      have h := hadd (-(n : ℤ)-1)
      rw [sub_add_cancel, ← ih, ← he, sub_smul, one_smul] at h
      rw [sub_smul, one_smul, map_sub, sub_apply]
      linarith

include hB in
lemma pairing_deriv {b : Times} (hb : b ∈ A.base) {l : Times} (hl : l ∈ LI.periods hc y)
    (v : Times) : pairing l (fderiv ℝ (A.actions B) b v) = fderiv ℝ (A.action l) b v := by
  have h := ((pairing l).hasFDerivAt.comp b
    ((A.smooth_actions B hb).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      ((A.isOpen.eventually_mem hb).mono fun _ ha => (A.pairing_action B hB ha hl).symm)
  exact DFunLike.congr_fun h.fderiv.symm v

include hB in
lemma actions_deriv : fderiv ℝ (A.actions B) c = ContinuousLinearMap.id ℝ Times := by
  apply ContinuousLinearMap.ext
  intro v
  have he : pairing (fderiv ℝ (A.actions B) c v) = pairing v := by
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    intro i
    change pairing _ (B i) = pairing v (B i)
    have hp := basis_period B hB i
    rw [pairing_comm, A.pairing_deriv B hB A.mem hp, A.action_deriv_centre hp,
      pairing_comm v, pairing_apply]
  ext i
  simpa [pairing_comm _ (Pi.single i 1), pairing_single] using
    DFunLike.congr_fun he (Pi.single i 1)

/-!

## C. Normalised angles

-/

/-- The inverse transpose of the action derivative applied to the angle covector. -/
noncomputable def angles (p : Times × Times) : Times :=
  fun i => A.angle p ((fderiv ℝ (A.actions B) p.1).inverse (Pi.single i 1))

lemma angles_pairing (p : Times × Times) (v : Times) :
    pairing (A.angles B p) v = A.angle p ((fderiv ℝ (A.actions B) p.1).inverse v) :=
  pairing_coords ((A.angle p).comp (fderiv ℝ (A.actions B) p.1).inverse) v

include hB in
lemma angles_period {b : Times} (hb : b ∈ A.base)
    (hi : (fderiv ℝ (A.actions B) b).IsInvertible)
    {l : Times} (hl : l ∈ LI.periods hc y) (t : Times) :
    A.angles B (b, t+l) = A.angles B (b, t) + l := by
  ext i
  have h := DFunLike.congr_fun (A.angle_period hb hl t)
    ((fderiv ℝ (A.actions B) b).inverse (Pi.single i 1))
  rw [sub_apply, ← A.pairing_deriv B hB hb hl, hi.self_apply_inverse, pairing_comm,
    pairing_single] at h
  exact (sub_eq_iff_eq_add'.mp h)

lemma smooth_angles {p : Times × Times} (hp : p.1 ∈ A.base)
    (hi : (fderiv ℝ (A.actions B) p.1).IsInvertible) :
    ContDiffAt ℝ ∞ (A.angles B) p := by
  apply contDiffAt_pi.mpr
  intro i
  have h := (A.smooth_actions B hp).fderiv_right (m := ∞) (by simp)
  have hinv : ContDiffAt ℝ ∞ (fun q : Times × Times =>
      (fderiv ℝ (A.actions B) q.1).inverse) p := by
    exact ContDiffAt.comp (g := ContinuousLinearMap.inverse) p hi.contDiffAt_map_inverse
      (h.comp p contDiffAt_fst)
  exact (A.smooth_angle hp).clm_apply
    ((hinv).clm_apply
      (contDiffAt_const (c := (Pi.single i 1 : Times))))

lemma angles_canonical {p : Times × Times} (hp : p.1 ∈ A.base)
    (hi : (fderiv ℝ (A.actions B) p.1).IsInvertible) (v w : Times × Times) :
    pairing (fderiv ℝ (A.angles B) p w) (fderiv ℝ (A.actions B) p.1 v.1) -
      pairing (fderiv ℝ (A.angles B) p v) (fderiv ℝ (A.actions B) p.1 w.1) =
      liouvilleForm (fderiv ℝ A.chart p v) (fderiv ℝ A.chart p w) -
        liouvilleForm (fderiv ℝ A.chart p w) (fderiv ℝ A.chart p v) := by
  have hs := A.smooth_actions B hp
  have hd := hs.fderiv_right (m := ∞) (by simp)
  have h (a b : Times × Times) :
      fderiv ℝ A.angle p a b.1 =
        pairing (fderiv ℝ (A.angles B) p a) (fderiv ℝ (A.actions B) p.1 b.1) +
        pairing (A.angles B p) (fderiv ℝ (fderiv ℝ (A.actions B)) p.1 a.1 b.1) := by
    have h₁ := ((A.smooth_angle hp).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const b.1 p)
    have h₂ := (pairing.hasFDerivAt.comp p
      ((A.smooth_angles B hp hi).differentiableAt (by simp)).hasFDerivAt).clm_apply
        ((((hd.comp p contDiffAt_fst).differentiableAt (by simp)).hasFDerivAt).clm_apply
          (hasFDerivAt_const b.1 p))
    have he := h₁.unique (h₂.congr_of_eventuallyEq
      ((((hd.comp p contDiffAt_fst).continuousAt).eventually hi.eventually_nhds).mono
        fun q hq => ((A.angles_pairing B q (fderiv ℝ (A.actions B) q.1 b.1)).trans
          (congrArg _ (hq.inverse_apply_self b.1))).symm))
    have he' := DFunLike.congr_fun he a
    have hf := (((hd.differentiableAt (by simp)).hasFDerivAt).comp p
      hasFDerivAt_fst).fderiv
    simpa [hf, add_comm] using he'
  rw [← A.canonical hp, h w v, h v w, hs.isSymmSndFDerivAt (by simp) w.1 v.1]
  ring

include hB in
lemma angles_centre (t : Times) : A.angles B (c, t) = A.angles B (c, 0) + t := by
  have h (s : Times) : HasFDerivAt (fun u => A.angles B (c, u))
      (ContinuousLinearMap.id ℝ Times) s := by
    apply hasFDerivAt_pi'.mpr
    intro i
    let e : Times := Pi.single i 1
    have he : (fderiv ℝ (A.actions B) c).inverse e = e := by
      rw [A.actions_deriv B hB]
      simp
    have hd := (((A.smooth_angle (p := (c, s)) A.mem).differentiableAt
      (by simp)).hasFDerivAt.comp s ((hasFDerivAt_const (𝕜 := ℝ) c s).prodMk
        (hasFDerivAt_id s))).clm_apply (hasFDerivAt_const e s)
    change HasFDerivAt (fun u => A.angle (c, u) ((fderiv ℝ (A.actions B) c).inverse e)) _ s
    rw [he]
    convert hd using 1
    · rfl
    ext w
    have hh := A.angle_speed_apply s e w
    simpa [e, Pi.single_apply, eq_comm] using hh.symm
  have hd (s) := (h s).sub (hasFDerivAt_id (𝕜 := ℝ) s)
  have he := is_const_of_fderiv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => by rw [(hd s).fderiv, sub_self]) t 0
  simpa [sub_eq_iff_eq_add] using he

end TorusFamily

/-!

## D. Uniform invertibility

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
      change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ Times‖₊⁻¹
      norm_cast
      rw [show ‖ContinuousLinearMap.id ℝ Times‖₊ = 1 from
        NNReal.eq (ContinuousLinearMap.norm_id)]
      norm_num
  exact ⟨injOn_univ.mp (ha.injOn hn), ha.surjective hn⟩

lemma periodic_bijective (P : AddSubgroup Times) (hq : CompactSpace (Times ⧸ P))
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
  obtain ⟨K, hk, hr⟩ := compact_reps P hq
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

end ClassicalMechanics.LiouvilleIntegrableOn
