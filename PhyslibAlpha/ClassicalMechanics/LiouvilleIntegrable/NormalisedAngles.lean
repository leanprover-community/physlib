/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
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

## ii. Key results

- `TorusFamily.pairing_action` recovers the cycle integral from the action coordinates.
- `TorusFamily.angles_canonical` proves the canonical identity after normalisation.
- `TorusFamily.angles_period` computes the new angle periods.
- `TorusFamily.angles_centre` identifies angles with joint times up to translation.

## iii. Table of contents

- A. Action coordinates
- B. Normalised angles

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10, §49.
  [ref: arnold_mechanics]

See `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.GeneratingFunction`
for the unnormalised action integrals and angle covectors.
-/
@[expose] public section
open CanonicalForm Set Filter Module
open scoped ContDiff Topology
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))
local notation "Times" => (Fin d → ℝ)

/-!

## A. Action coordinates

-/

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

/-- The actions vary smoothly with the first integrals. -/
lemma smooth_actions {b : Times} (hb : b ∈ A.base) :
    ContDiffAt ℝ ∞ (A.actions B) b := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [actions, Basis.constr_apply_fintype]
  apply ContDiffAt.sum
  intro j _
  have h (s : Times) := (A.smooth_generatingFunction (p := (b, s)) hb).comp b
    (contDiffAt_id.prodMk (contDiffAt_const (c := s)))
  exact contDiffAt_const (c := B.repr (Pi.single i 1) j) |>.smul ((h (B j)).sub (h 0))

include hB in
/-- Each basis vector of the period lattice closes a cycle on the torus. -/
lemma basis_period (i : Fin d) : B i ∈ LI.periods hc y := by
  exact (show B i ∈ (LI.periods hc y).toIntSubmodule by
    rw [← hB]
    exact Submodule.subset_span (mem_range_self _))

include hB in
/-- Evaluating the actions on any period recovers the integral around that cycle. -/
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
    rw [map_add, add_apply, h₁, h₂, A.action_add_of_period hb hp]
  | smul r a ha he =>
    have hp : a ∈ LI.periods hc y := (show a ∈ (LI.periods hc y).toIntSubmodule from hB ▸ ha)
    have hadd (k : ℤ) : A.action ((k+1) • a) b = A.action (k • a) b + A.action a b := by
      rw [add_smul, one_smul, A.action_add_of_period hb hp]
    induction r using Int.induction_on with
    | zero => simp [action]
    | succ n ih => rw [hadd, ← ih, ← he, add_smul, one_smul, map_add, add_apply]
    | pred n ih =>
      have h := hadd (-(n : ℤ)-1)
      rw [sub_add_cancel, ← ih, ← he, sub_smul, one_smul] at h
      rw [sub_smul, one_smul, map_sub, sub_apply]
      linarith

include hB in
/-- A cycle integral and its action pairing have the same differential. -/
lemma pairing_deriv {b : Times} (hb : b ∈ A.base) {l : Times} (hl : l ∈ LI.periods hc y)
    (v : Times) : pairing l (fderiv ℝ (A.actions B) b v) = fderiv ℝ (A.action l) b v := by
  have h := ((pairing l).hasFDerivAt.comp b
    ((A.smooth_actions B hb).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
      ((A.isOpen.eventually_mem hb).mono fun _ ha => (A.pairing_action B hB ha hl).symm)
  exact DFunLike.congr_fun h.fderiv.symm v

include hB in
/-- At the original level the action map has identity derivative. -/
lemma actions_deriv : fderiv ℝ (A.actions B) c = ContinuousLinearMap.id ℝ Times := by
  apply ContinuousLinearMap.ext
  intro v
  have he : pairing (fderiv ℝ (A.actions B) c v) = pairing v := by
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    intro i
    simp only [ContinuousLinearMap.coe_coe]
    have hp := basis_period B hB i
    rw [pairing_comm, A.pairing_deriv B hB A.mem hp, A.action_deriv_centre hp,
      pairing_comm v, pairing_apply]
  ext i
  simpa [pairing_comm _ (Pi.single i 1), pairing_single] using
    DFunLike.congr_fun he (Pi.single i 1)

/-!

## B. Normalised angles

-/

/-- The inverse transpose of the action derivative applied to the angle covector. -/
noncomputable def angles (p : Times × Times) : Times :=
  fun i => A.angle p ((fderiv ℝ (A.actions B) p.1).inverse (Pi.single i 1))

/-- Pairing with an action displacement recovers the original angle covector. -/
lemma angles_pairing (p : Times × Times) (v : Times) :
    pairing (A.angles B p) v = A.angle p ((fderiv ℝ (A.actions B) p.1).inverse v) :=
  pairing_coords ((A.angle p).comp (fderiv ℝ (A.actions B) p.1).inverse) v

include hB in
/-- A time period shifts the normalised angles by the same period. -/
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

/-- The normalised angles are smooth wherever the action derivative is invertible. -/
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

/-- Normalising the angles and actions preserves the symplectic form. -/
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
/-- On the central torus the lifted angles equal joint times up to a fixed offset. -/
lemma angles_centre (t : Times) : A.angles B (c, t) = A.angles B (c, 0) + t := by
  ext i
  have h := A.angle_sub_zero t (Pi.single i 1)
  rw [sub_apply, pairing_comm, pairing_single] at h
  simpa [angles, A.actions_deriv B hB] using sub_eq_iff_eq_add'.mp h

end TorusFamily

end ClassicalMechanics.LiouvilleIntegrableOn
