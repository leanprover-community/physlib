/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Flows on invariant sets

A uniform existence time gives complete integral curves, and commuting fields
transport each other's tangent vectors.

## i. Overview

Two overlapping solution segments that agree at one time can be joined by uniqueness.
A uniform time step extends the joined segment in either direction. The reachable
times thus form a nonempty open and closed subset of the real line.

For vector fields `X` and `Y` with vanishing Lie bracket, perturb an integral curve
of `X` by a small multiple of `Y`. The velocity error is smaller than first order
uniformly on a compact invariant set. Grönwall's inequality controls its effect up
to any fixed positive time.

## ii. Key results

- `complete_of_uniform` extends a solution to all real times.
- `hasDerivAt_of_lieBracket_eq_zero` transports a derivative along a flow.

## iii. Table of contents

- A. Continuation by uniqueness
- B. Uniform first-order estimates
- C. Transport of a derivative along the flow

## iv. References

We use the uniqueness and comparison estimates from `Mathlib.Analysis.ODE.Gronwall`.
-/

@[expose] public section
open Set Filter
open scoped ContDiff Topology NNReal
namespace InvariantFlow

/-!

## A. Continuation by uniqueness

-/

section Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {F : E → E} {L : ℝ≥0} {α β : ℝ → E} {a b u v : ℝ}

/-- A solution segment taking its values in the invariant set. -/
def Segment (K : Set E) (F : E → E) (α : ℝ → E) (S : Set ℝ) :=
  ∀ t ∈ S, HasDerivAt α (F (α t)) t ∧ α t ∈ K

private lemma agree (hL : LipschitzOnWith L F K)
    (hα : Segment K F α (Ioo a b)) (hβ : Segment K F β (Ioo u v))
    {s : ℝ} (hs : s ∈ Ioo a b ∩ Ioo u v) (heq : α s = β s) :
    EqOn α β (Ioo a b ∩ Ioo u v) := by
  rw [Ioo_inter_Ioo] at hs ⊢
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => K)
    (fun _ _ => hL) hs
    (fun t ht => hα t ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    (fun t ht => hβ t ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩) heq

private lemma join (hL : LipschitzOnWith L F K)
    (hα : Segment K F α (Ioo a b)) (hβ : Segment K F β (Ioo u v))
    {s : ℝ} (hs : s ∈ Ioo a b ∩ Ioo u v) (heq : α s = β s) :
    Segment K F ((Ioo a b).piecewise α β) (Ioo (min a u) (max b v)) := by
  have h := agree hL hα hβ hs heq
  intro t ht
  by_cases ht' : t ∈ Ioo a b
  · have he : (Ioo a b).piecewise α β =ᶠ[𝓝 t] α := by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with r hr
      exact piecewise_eq_of_mem _ _ _ hr
    rw [he.eq_of_nhds]
    exact ⟨(hα _ ht').1.congr_of_eventuallyEq he, (hα _ ht').2⟩
  · have htv : t ∈ Ioo u v := by
      simp only [mem_inter_iff, mem_Ioo] at *
      grind
    have he : (Ioo a b).piecewise α β =ᶠ[𝓝 t] β := by
      filter_upwards [isOpen_Ioo.mem_nhds htv] with r hr
      by_cases ha : r ∈ Ioo a b
      · exact (piecewise_eq_of_mem _ _ _ ha).trans (h ⟨ha, hr⟩)
      · exact piecewise_eq_of_notMem _ _ _ ha
    rw [he.eq_of_nhds]
    exact ⟨(hβ _ htv).1.congr_of_eventuallyEq he, (hβ _ htv).2⟩

/-- Uniform local existence and uniqueness on an invariant set give a global solution. -/
lemma complete_of_uniform (hL : LipschitzOnWith L F K)
    {ε : ℝ} (hε : 0 < ε) (hloc : ∀ y ∈ K, ∃ γ : ℝ → E, γ 0 = y ∧
      Segment K F γ (Ioo (-ε) ε)) {y : E} (hy : y ∈ K) :
    ∃ γ : ℝ → E, γ 0 = y ∧ ∀ t, HasDerivAt γ (F (γ t)) t ∧ γ t ∈ K := by
  let R : Set ℝ := {s | ∃ (a b : ℝ) (γ : ℝ → E), 0 ∈ Ioo a b ∧ s ∈ Ioo a b ∧
    γ 0 = y ∧ Segment K F γ (Ioo a b)}
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hR : 0 ∈ R := by
    obtain ⟨γ, hγ, h⟩ := hloc y hy
    exact ⟨_, _, γ, hz, hz, hγ, h⟩
  have step (s : ℝ) (hs : s ∈ R) : Ioo (s - ε) (s + ε) ⊆ R := by
    obtain ⟨a, b, γ, h0, ht, hγ, h⟩ := hs
    obtain ⟨β, hb, hh⟩ := hloc _ (h s ht).2
    let shifted := fun t => β (t - s)
    have hd : Segment K F shifted (Ioo (s - ε) (s + ε)) := by
      intro t hu
      obtain ⟨hl, hr⟩ := hu
      have hh' := hh (t - s) ⟨by linarith, by linarith⟩
      exact ⟨hh'.1.comp_sub_const t s, hh'.2⟩
    have he : γ s = shifted s := by simp [shifted, hb]
    have hj := join hL h hd (s := s) ⟨ht, sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩ he
    intro r hr
    exact ⟨_, _, _, ⟨(min_le_left _ _).trans_lt h0.1, h0.2.trans_le (le_max_left _ _)⟩,
      ⟨(min_le_right _ _).trans_lt hr.1, hr.2.trans_le (le_max_right _ _)⟩,
      (piecewise_eq_of_mem _ _ _ h0).trans hγ, hj⟩
  have hcl : IsClopen R := by
    have hn (s : ℝ) : Ioo (s - ε) (s + ε) ∈ 𝓝 s :=
      Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs => ?_),
      isOpen_iff_mem_nhds.mpr fun s hs => Filter.mem_of_superset (hn s) (step s hs)⟩
    refine Filter.mem_of_superset (hn s) fun t ht htR => hs (step t htR ?_)
    obtain ⟨hl, hr⟩ := ht
    exact ⟨by linarith, by linarith⟩
  have hall : ∀ t, t ∈ R := fun t => (hcl.eq_univ ⟨0, hR⟩).symm ▸ mem_univ t
  unfold R at hall
  simp only [mem_ofPred_eq] at hall
  choose a b γ h0 ht hγ h using hall
  refine ⟨fun t => γ t t, hγ 0, fun t => ⟨?_, (h t t (ht t)).2⟩⟩
  apply (h t t (ht t)).1.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (ht t)] with u hu
  exact agree hL (h u) (h t) (s := 0) ⟨h0 u, h0 t⟩
    ((hγ u).trans (hγ t).symm) ⟨ht u, hu⟩

end Continuation

/-!

## B. Uniform first-order estimates

-/

section Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K W : Set E} {X Y : E → E}

/-- Strict differentiability together with continuity of the derivative controls Taylor
remainders even when both endpoints vary. -/
private lemma taylor_near {x : E} (hx : ContDiffAt ℝ 1 X x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : E × E in 𝓝 (x, x),
      ‖X p.1 - X p.2 - fderiv ℝ X p.2 (p.1 - p.2)‖ ≤ η * ‖p.1 - p.2‖ := by
  have h1 := (hx.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound (half_pos hη)
  have h2 : ContinuousAt (fun p : E × E => fderiv ℝ X x - fderiv ℝ X p.2) (x, x) :=
    continuousAt_const.sub ((hx.continuousAt_fderiv one_ne_zero).comp continuousAt_snd)
  have h3 := h2.norm.tendsto.eventually (gt_mem_nhds (show
      ‖fderiv ℝ X x - fderiv ℝ X x‖ < η / 2 by simpa using half_pos hη))
  filter_upwards [h1, h3] with p hp hq
  let L := fderiv ℝ X x - fderiv ℝ X p.2
  have hL : ‖L (p.1 - p.2)‖ ≤ η / 2 * ‖p.1 - p.2‖ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_of_lt hq) (norm_nonneg _))
  have he : X p.1 - X p.2 - fderiv ℝ X p.2 (p.1 - p.2) =
      X p.1 - X p.2 - fderiv ℝ X x (p.1 - p.2) + L (p.1 - p.2) := by
    simp only [L, sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hp hL).trans (by rw [← add_mul, add_halves]))

/-- Moving each point a short distance along a continuous vector field gives a uniform
first-order approximation on a compact set. -/
private lemma uniform_taylor (hc : IsCompact K) (hW : K ⊆ interior W)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContinuousAt Y x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ K, z + h • Y z ∈ W ∧
      ‖X (z + h • Y z) - X z - h • fderiv ℝ X z (Y z)‖ ≤ η * ‖h‖ := by
  refine hc.eventually_forall_of_forall_eventually fun x h => ?_
  let B := ‖Y x‖ + 1
  have hb : 0 < B := by unfold B; positivity
  let f := fun p : ℝ × E => p.2 + p.1 • Y p.2
  have hY : ContinuousAt (fun p : ℝ × E => Y p.2) (0, x) :=
    (hy x h).comp continuousAt_snd
  have hf : Tendsto f (𝓝 (0, x)) (𝓝 x) := by
    have hf' : ContinuousAt f (0, x) := continuousAt_snd.add (continuousAt_fst.smul hY)
    simpa [ContinuousAt, f] using hf'
  have ht := (hf.prodMk_nhds continuousAt_snd).eventually
    (taylor_near (hx x h) (div_pos hη hb))
  filter_upwards [ht, hf (mem_interior_iff_mem_nhds.mp (hW h)),
    hY.norm.tendsto.eventually (gt_mem_nhds (show ‖Y x‖ < B by dsimp [B]; linarith))]
    with p hp hw hp'
  refine ⟨hw, ?_⟩
  simp only [f, add_sub_cancel_left, map_smul, norm_smul] at hp
  refine hp.trans ?_
  rw [mul_left_comm]
  calc
    _ ≤ ‖p.1‖ * (η / B * B) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp'.le
        (div_pos hη hb).le) (norm_nonneg _)
    _ = _ := by rw [div_mul_cancel₀ _ hb.ne', mul_comm]

/-!

## C. Transport of a derivative along the flow

-/

/-- The first-order perturbation of an integral curve follows the same ODE up to a
uniformly small error when the Lie bracket vanishes. -/
private lemma perturbed_estimate (hc : IsCompact K) (hW : K ⊆ interior W)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (hcomm : ∀ x ∈ K, VectorField.lieBracket ℝ X Y x = 0)
    {L : ℝ≥0} (hL : LipschitzOnWith L X W) {η : ℝ} (hη : 0 < η)
    {α : ℝ → E} (ha : ∀ s, HasDerivAt α (X (α s)) s ∧ α s ∈ K)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ β : ℝ → E,
      (∀ s, HasDerivAt β (X (β s)) s ∧ β s ∈ K) →
      ‖β 0 - α 0 - h • Y (α 0)‖ ≤ η * ‖h‖ →
      ‖β T - α T - h • Y (α T)‖ ≤ gronwallBound (η * ‖h‖) L (η * ‖h‖) T := by
  filter_upwards [uniform_taylor hc hW hx (fun x h => (hy x h).continuousAt) hη] with h hh
  intro β hb h0
  let g := fun s => α s + h • Y (α s)
  let g' := fun s => X (α s) + h • fderiv ℝ X (α s) (Y (α s))
  have hg (s : ℝ) : HasDerivAt g (g' s) s := by
    have hd := (hy _ (ha s).2).differentiableAt one_ne_zero
    have hd' := hd.hasFDerivAt.comp_hasDerivAt s (ha s).1
    have he := sub_eq_zero.mp (show fderiv ℝ Y (α s) (X (α s)) -
      fderiv ℝ X (α s) (Y (α s)) = 0 from hcomm _ (ha s).2)
    rw [he] at hd'
    exact (ha s).1.add (hd'.const_smul h)
  have herr (s : ℝ) : dist (g' s) (X (g s)) ≤ η * ‖h‖ := by
    rw [dist_comm, dist_eq_norm]
    simpa only [g, g', ← sub_sub] using (hh _ (ha s).2).2
  have hd : dist (β 0) (g 0) ≤ η * ‖h‖ := by
    simpa only [dist_eq_norm, g, ← sub_sub] using h0
  have hbound := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => X) (s := fun _ => W) (a := 0) (b := T) (f := β) (g := g)
    (f' := fun t => X (β t)) (g' := g') (εf := 0) (εg := η * ‖h‖)
    (fun _ _ => hL) (fun s _ => (hb s).1.continuousAt.continuousWithinAt)
    (fun s _ => (hb s).1.hasDerivWithinAt) (fun _ _ => (dist_self _).le)
    (fun s _ => interior_subset (hW (hb s).2))
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ => (hg s).hasDerivWithinAt) (fun s _ => herr s)
    (fun s _ => (hh _ (ha s).2).1) hd T ⟨hT, le_rfl⟩
  simpa only [dist_eq_norm, g, ← sub_sub, zero_add, sub_zero] using hbound

/-- Transport of a transverse derivative by the flow of a commuting vector field. -/
lemma hasDerivAt_of_lieBracket_eq_zero (hc : IsCompact K) (hW : K ⊆ interior W)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (hcomm : ∀ x ∈ K, VectorField.lieBracket ℝ X Y x = 0)
    {L : ℝ≥0} (hL : LipschitzOnWith L X W)
    {α : ℝ → ℝ → E} (ha : ∀ u s, HasDerivAt (α u) (X (α u s)) s ∧ α u s ∈ K)
    {u : ℝ} (h0 : HasDerivAt (fun t => α t 0) (Y (α u 0)) u)
    {T : ℝ} (hT : 0 ≤ T) : HasDerivAt (fun t => α t T) (Y (α u T)) u := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h0 ⊢
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  let B := gronwallBound 1 L 1 T
  let η := ε / (|B| + 1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [h0.bound hη, perturbed_estimate hc hW hx hy hcomm hL hη (ha u) hT]
    with h hh hest
  refine (hest (α (u + h)) (ha _) hh).trans ?_
  have he : gronwallBound (η * ‖h‖) L (η * ‖h‖) T = (η * B) * ‖h‖ := by
    unfold B gronwallBound
    split <;> ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    η * B ≤ η * (|B| + 1) := by gcongr; linarith [le_abs_self B]
    _ = ε := div_mul_cancel₀ _ (by positivity)

end Transport

end InvariantFlow
