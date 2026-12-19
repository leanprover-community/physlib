/-
Copyright (c) 2026 Code-yD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Code-yD
-/
module
public import Mathlib.Analysis.ODE.Gronwall
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Flow
/-!
# Commutation of the Hamiltonian flows

The time maps of the first integrals commute on a compact regular component.

## i. Overview

Let `X` and `Y` be two commuting vector fields. Perturb an integral curve `α` of `X`
to `α + h • Y ∘ α`. Its velocity differs from the prescribed velocity by a term
of order `o(|h|)`, uniformly on a compact level component. The Grönwall estimate
transports this first-order approximation to any fixed positive time. Thus evolving
under `X` takes an integral curve of `Y` to another integral curve of `Y`.
Uniqueness gives commutation, and the time-addition law handles negative times.

## ii. Key results

- `evolution_commute` : the order of the two Hamiltonian evolutions does not matter.

## iii. Table of contents

- A. Uniform first-order estimates
- B. Transport of a derivative along the flow
- C. Commutation on compact regular components

## iv. References

The comparison estimate is from `Mathlib.Analysis.ODE.Gronwall`.
-/

@[expose] public section
open Set Filter
open scoped ContDiff Topology NNReal
namespace ClassicalMechanics.LiouvilleIntegrableOn

/-!

## A. Uniform first-order estimates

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

## B. Transport of a derivative along the flow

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
private lemma transport (hc : IsCompact K) (hW : K ⊆ interior W)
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

/-!

## C. Commutation on compact regular components

-/

variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}
  {c : Fin d → ℝ} (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

private lemma evolution_commute_nonneg (i j : Fin d) {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolution hc i t (LI.evolution hc j s y) =
      LI.evolution hc j s (LI.evolution hc i t y) := by
  let K := connectedComponentIn (LI.jointLevel c) x
  have hK : K ⊆ U := fun _ hz => (connectedComponentIn_subset _ _ hz).1
  obtain ⟨W, hw, hkw, hwu⟩ := exists_compact_between hc LI.isOpen hK
  obtain ⟨L, hL⟩ := LI.lipschitz_velocity hw hwu i
  let α := fun u r => (LI.evolution hc i r (LI.evolution hc j u y)).val
  have ha (u r : ℝ) : HasDerivAt (α u) (LI.velocity (α u r) i) r ∧ α u r ∈ K :=
    ⟨LI.evolution_deriv hc i _ r, Subtype.property _⟩
  have hd (u : ℝ) : HasDerivAt (fun r => α r t) (LI.velocity (α u t) j) u := by
    refine transport hc hkw (fun z hz => (LI.contDiffAt_velocity (hK hz) i).of_le (by simp))
      (fun z hz => (LI.contDiffAt_velocity (hK hz) j).of_le (by simp))
      (fun z hz => LI.lieBracket_velocity (hK hz) i j) hL ha ?_ ht
    simpa only [α, evolution_zero] using LI.evolution_deriv hc j y u
  have heq := LI.global_solution_unique hc j
    (α := fun r => α r t)
    (β := fun r => (LI.evolution hc j r (LI.evolution hc i t y)).val)
    (fun r => ⟨hd r, (ha r t).2⟩)
    (fun r => ⟨LI.evolution_deriv hc j _ r, Subtype.property _⟩) (by simp [α])
  exact Subtype.ext (congrFun heq s)

/-- The Hamiltonian flows commute for arbitrary real times on a compact regular component. -/
lemma evolution_commute (i j : Fin d) (t s : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolution hc i t (LI.evolution hc j s y) =
      LI.evolution hc j s (LI.evolution hc i t y) := by
  rcases le_total 0 t with ht | ht
  · exact LI.evolution_commute_nonneg hc i j ht s y
  · have he := LI.evolution_commute_nonneg hc i j (neg_nonneg.mpr ht) s
      (LI.evolution hc i t y)
    simpa only [← evolution_add, neg_add_cancel, add_neg_cancel, evolution_zero] using
      (congrArg (LI.evolution hc i t) he).symm

end ClassicalMechanics.LiouvilleIntegrableOn
