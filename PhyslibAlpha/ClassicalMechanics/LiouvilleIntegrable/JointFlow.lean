/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Commutation
public import PhyslibAlpha.Mathematics.Calculus.RegularLevel
/-!
# Joint Hamiltonian flow

The flows of the first integrals act transitively on a compact regular component.

## i. Overview

The commuting flows define an action of the additive group of real time vectors.
Varying one coordinate gives a known Hamiltonian velocity. A coordinate-by-coordinate
mean value estimate yields strict differentiability, and the differential equation
then gives smoothness of the orbit map.

At a regular point the derivative fills the common level kernel. Adding transverse
directions and applying the inverse function theorem shows that each orbit is open
in the component. Connectedness forces transitivity.

## ii. Key results

- `contDiff_jointFlow` : smoothness of the parametrisation by joint times.
- `jointFlow_transitive` : any two points of the component are related by a joint time.

## iii. Table of contents

- A. The joint time action
- B. Regularity of the orbit map
- C. Local surjectivity and transitivity

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10, §49.
  [ref: arnold_mechanics]

See the formulation of Liouville integrability in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Basic`.
-/

@[expose] public section
open RegularLevel Set Filter
open scoped ContDiff Topology NNReal
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}
  {c : Fin d → ℝ} (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

/-!

## A. The joint time action

-/

/-- Apply a list of commuting evolutions, using the corresponding time for each. -/
noncomputable def evolutionAlong (l : List (Fin d)) (t : Fin d → ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :=
  l.foldr (fun i z => LI.evolution hc i (t i) z) y

private lemma evolutionAlong_cons (i : Fin d) (l : List (Fin d)) (t : Fin d → ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolutionAlong hc (i :: l) t y = LI.evolution hc i (t i) (LI.evolutionAlong hc l t y) := rfl

private lemma evolutionAlong_commute (l : List (Fin d)) (t : Fin d → ℝ) (i : Fin d) (s : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolutionAlong hc l t (LI.evolution hc i s y) =
      LI.evolution hc i s (LI.evolutionAlong hc l t y) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [LI.evolutionAlong_cons, LI.evolutionAlong_cons, ih, LI.evolution_commute hc j i]

private lemma evolutionAlong_add (l : List (Fin d)) (t s : Fin d → ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolutionAlong hc l (t + s) y = LI.evolutionAlong hc l t (LI.evolutionAlong hc l s y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [LI.evolutionAlong_cons, Pi.add_apply, ih, LI.evolution_add,
      LI.evolutionAlong_commute]

private lemma evolutionAlong_single (l : List (Fin d)) (hn : l.Nodup) (i : Fin d) (s : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolutionAlong hc l (Pi.single i s) y = if i ∈ l then LI.evolution hc i s y else y := by
  induction l with
  | nil => simp [evolutionAlong]
  | cons j l ih =>
    rw [LI.evolutionAlong_cons, ih hn.of_cons]
    by_cases hij : j = i
    · subst j
      simp [(List.nodup_cons.mp hn).1]
    · simp [Ne.symm hij]

/-- The joint time action on a compact regular component. -/
noncomputable def jointFlow (t : Fin d → ℝ) (y : connectedComponentIn (LI.jointLevel c) x) :=
  LI.evolutionAlong hc (List.finRange d) t y

/-- Starting all clocks at zero fixes the initial state. -/
@[simp]
lemma jointFlow_zero (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.jointFlow hc 0 y = y := by
  suffices ∀ l, LI.evolutionAlong hc l 0 y = y from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => exact (LI.evolution_zero hc i _).trans ih

/-- Composing two joint evolutions adds their time vectors. -/
lemma jointFlow_add (t s : Fin d → ℝ) (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.jointFlow hc (t + s) y = LI.jointFlow hc t (LI.jointFlow hc s y) :=
  LI.evolutionAlong_add hc _ _ _ _

/-- Running one clock recovers the corresponding Hamiltonian flow. -/
@[simp]
lemma jointFlow_single (i : Fin d) (s : ℝ) (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.jointFlow hc (Pi.single i s) y = LI.evolution hc i s y := by
  simpa [jointFlow] using
    LI.evolutionAlong_single hc (List.finRange d) (List.nodup_finRange d) i s y

/-!

## B. Regularity of the orbit map

-/

/-- Varying a single time amounts to one further Hamiltonian evolution. -/
lemma jointFlow_update (z : Fin d → ℝ) (i : Fin d) (t : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.jointFlow hc (Function.update z i t) y =
      LI.evolution hc i t (LI.jointFlow hc (Function.update z i 0) y) := by
  have he : Function.update z i t = (Pi.single i t : Fin d → ℝ) + Function.update z i 0 := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [he, LI.jointFlow_add, LI.jointFlow_single]

/-- Each time derivative is the velocity of the corresponding integral. -/
lemma jointFlow_deriv_update (z : Fin d → ℝ) (i : Fin d) (t : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    HasDerivAt (fun u => (LI.jointFlow hc (Function.update z i u) y).val)
      (LI.velocity (LI.jointFlow hc (Function.update z i t) y).val i) t := by
  rw [LI.jointFlow_update hc z i t]
  apply (LI.evolution_deriv hc i (LI.jointFlow hc (Function.update z i 0) y)
    t).congr_of_eventuallyEq
  exact Eventually.of_forall fun u => congrArg Subtype.val (LI.jointFlow_update hc z i u y)

/-- Bounded velocities on the compact component make each orbit map continuous. -/
lemma continuous_jointFlow (y : connectedComponentIn (LI.jointLevel c) x) :
    Continuous (fun z => (LI.jointFlow hc z y).val) := by
  have hv : ContinuousOn LI.velocity (connectedComponentIn (LI.jointLevel c) x) := by
    intro z hz
    apply continuousWithinAt_pi.mpr
    intro i
    exact (LI.contDiffAt_velocity (connectedComponentIn_subset _ _ hz).1
      i).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hv
  have hc0 := (norm_nonneg _).trans (hC _ y.property)
  refine LipschitzWith.continuous (K := ⟨d * C, by positivity⟩) ?_
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, dist_eq_norm]
  exact box_estimate (f := fun z => (LI.jointFlow hc z y).val)
    (g := fun z => LI.velocity (LI.jointFlow hc z y).val)
    (fun z i t => LI.jointFlow_deriv_update hc z i t y) hc0 (norm_nonneg (a - b))
    (z := b) (fun w _ i => (norm_le_pi_norm _ i).trans
      (hC _ (LI.jointFlow hc w y).property)) le_rfl (by simp)

/-- Linear combination of the Hamiltonian velocities with the given infinitesimal times. -/
noncomputable def orbitDifferential (z : Phase(d)) : (Fin d → ℝ) →L[ℝ] Phase(d) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (LI.velocity z i)

/-- The unit time vector in direction `i` gives the velocity of integral `i`. -/
lemma orbitDifferential_single (z : Phase(d)) (i : Fin d) :
    LI.orbitDifferential z (Pi.single i 1) = LI.velocity z i := by
  simp [orbitDifferential, Pi.single_apply, ite_smul]

/-- Infinitesimal joint evolutions span the tangent space of the level. -/
lemma range_orbitDifferential (hz : x ∈ U) :
    (LI.orbitDifferential x).range = (LI.integralDifferential x).ker := by
  rw [LI.ker_integralDifferential, ← LI.span_velocity_eq_levelKernel hz]
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, orbitDifferential, sum_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      ⟨Pi.single i 1, LI.orbitDifferential_single x i⟩)

/-- The Hamiltonian velocities give the strict derivative of the orbit map. -/
lemma hasStrictFDerivAt_jointFlow (y : connectedComponentIn (LI.jointLevel c) x) (z : Fin d → ℝ) :
    HasStrictFDerivAt (fun w => (LI.jointFlow hc w y).val)
      (LI.orbitDifferential (LI.jointFlow hc z y).val) z := by
  have hz : (LI.jointFlow hc z y).val ∈ U :=
    (connectedComponentIn_subset _ _ (LI.jointFlow hc z y).property).1
  refine hasStrictFDerivAt_of_continuousAt_partials
    (g := fun t => LI.velocity (LI.jointFlow hc t y).val) ?_
    (fun w i t => LI.jointFlow_deriv_update hc w i t y) _ (LI.orbitDifferential_single _)
  exact continuousAt_pi.mpr fun i =>
    (LI.contDiffAt_velocity hz i).continuousAt.comp (f := fun w => (LI.jointFlow hc w y).val)
      (LI.continuous_jointFlow hc y).continuousAt

/-- The orbit map is smooth on the whole covering space of joint times. -/
lemma contDiff_jointFlow (y : connectedComponentIn (LI.jointLevel c) x) :
    ContDiff ℝ ∞ (fun w => (LI.jointFlow hc w y).val) := by
  let f := fun w => (LI.jointFlow hc w y).val
  have hd (w) := (LI.hasStrictFDerivAt_jointFlow hc y w).hasFDerivAt
  have he : fderiv ℝ f = fun w => LI.orbitDifferential (f w) := funext fun w => (hd w).fderiv
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (LI.continuous_jointFlow hc y)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, he]
    refine ⟨fun w => (hd w).differentiableAt, by simp, ?_⟩
    unfold orbitDifferential
    apply ContDiff.sum
    intro i _
    apply contDiff_const.smulRight
    rw [contDiff_iff_contDiffAt]
    intro w
    have hw : f w ∈ U := (connectedComponentIn_subset _ _ (LI.jointFlow hc w y).property).1
    exact ((LI.contDiffAt_velocity hw i).of_le (by simp)).comp w ih.contDiffAt

/-!

## C. Local surjectivity and transitivity

-/

/-- The image of each neighbourhood of zero under the orbit map is a neighbourhood
of the initial point in the component. -/
lemma jointFlow_image_mem_nhds (y : connectedComponentIn (LI.jointLevel c) x)
    {V : Set (Fin d → ℝ)} (hV : V ∈ 𝓝 0) :
    (fun t => LI.jointFlow hc t y) '' V ∈ 𝓝 y := by
  have hval (z : connectedComponentIn (LI.jointLevel c) x) :
      LI.integralMap z.val = c :=
    funext (connectedComponentIn_subset _ _ z.property).2
  have hz : (LI.jointFlow hc 0 y).val ∈ U :=
    (connectedComponentIn_subset _ _ (LI.jointFlow hc 0 y).property).1
  have h := image_mem_nhds_level (LI.hasStrictFDerivAt_jointFlow hc y 0)
    (LI.hasStrictFDerivAt_integralMap hz) (LI.range_integralDifferential hz)
    (LI.range_orbitDifferential hz) (fun _ => (hval _).trans (hval _).symm) hV
  simp only [LI.jointFlow_zero] at h
  filter_upwards [Topology.IsEmbedding.subtypeVal.continuous.continuousAt.preimage_mem_nhds h]
    with z hz'
  obtain ⟨t, ht, he⟩ := hz' ((hval z).trans (hval y).symm)
  exact ⟨t, ht, Subtype.ext he⟩

/-- All points on the connected component lie on one joint orbit. -/
lemma jointFlow_transitive (y z : connectedComponentIn (LI.jointLevel c) x) :
    ∃ t, LI.jointFlow hc t y = z := by
  have : PreconnectedSpace (connectedComponentIn (LI.jointLevel c) x) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let P := fun a b : connectedComponentIn (LI.jointLevel c) x =>
    ∃ t, LI.jointFlow hc t a = b
  apply isPreconnected_univ.induction₂ P _ _ _ (mem_univ y) (mem_univ z)
  · intro a _
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (LI.jointFlow_image_mem_nhds hc a (V := Set.univ) univ_mem)] with b hb
    obtain ⟨t, _, ht⟩ := hb
    exact ⟨t, ht⟩
  · rintro a b e _ _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
    exact ⟨s + t, LI.jointFlow_add hc _ _ _⟩
  · rintro a b _ _ ⟨t, rfl⟩
    exact ⟨-t, by rw [← LI.jointFlow_add, neg_add_cancel, LI.jointFlow_zero]⟩

end ClassicalMechanics.LiouvilleIntegrableOn
