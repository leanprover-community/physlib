/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Jones

/-!

# Geometric phase of a cycle of polarization projections

The three-state Bargmann invariant determines the phase of a closed sequence of ideal polarizers.

## i. Overview

Start with a Jones vector `u` and project onto the lines of `v`, `w` and finally `u`.
The transmitted field is proportional to `u`. Its phase relative to the input is unchanged
when any representative is multiplied by a nonzero complex number. If any two states
are orthogonal, no light emerges and the phase is undefined.

The inner product is conjugate-linear in the first argument. Each projection uses the
overlap of the target with the input, so the return amplitude contains the conjugate of
the Bargmann invariant in the order `u, v, w`.

## ii. Key results

- `bargmannInvariant_ne_zero_iff` characterizes the triples with a well-defined phase.
- `pancharatnamPhase_smul` proves invariance under independent nonzero complex rescalings.
- `project_cycle` computes the transmitted field without assuming unit intensity.
- `pancharatnamPhase_eq_arg` identifies the phase of the transmitted amplitude.

## iii. Table of contents

- A. Bargmann invariant and geometric phase
- B. Closed cycle of polarizers

## iv. References

- S. Pancharatnam, *Generalized theory of interference, and its applications*,
  Proc. Indian Acad. Sci. A **44** (1956), 247–262. [ref: pancharatnam1956]

-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Submodule

namespace Optics.JonesVector

/-!

## A. Bargmann invariant and geometric phase

-/

/-- Cyclic product of the three polarization overlaps, including their amplitudes. -/
def bargmannInvariant (u v w : JonesVector) : ℂ :=
  ⟪u, v⟫_ℂ * ⟪v, w⟫_ℂ * ⟪w, u⟫_ℂ

/-- The invariant is nonzero exactly when the polarizations are pairwise nonorthogonal. -/
lemma bargmannInvariant_ne_zero_iff (u v w : JonesVector) :
    bargmannInvariant u v w ≠ 0 ↔ ⟪u, v⟫_ℂ ≠ 0 ∧ ⟪v, w⟫_ℂ ≠ 0 ∧ ⟪w, u⟫_ℂ ≠ 0 := by
  simp only [bargmannInvariant, mul_ne_zero_iff, and_assoc]

/-- Rescaling the fields multiplies the invariant by the product of the intensity factors. -/
lemma bargmannInvariant_smul (a b c : ℂ) (u v w : JonesVector) :
    bargmannInvariant (a • u) (b • v) (c • w) =
      ↑(Complex.normSq a * Complex.normSq b * Complex.normSq c) * bargmannInvariant u v w := by
  simp only [bargmannInvariant, inner_smul_left, inner_smul_right, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self]
  ring

/-- Phase acquired on projecting along `u → v → w → u`, modulo `2π`.
A dark output has no phase. -/
def pancharatnamPhase (u v w : JonesVector) : Option Real.Angle :=
  if bargmannInvariant u v w = 0 then none
  else some (-(Complex.arg (bargmannInvariant u v w) : Real.Angle))

/-- Changing the amplitude and phase of each representative preserves the geometric phase. -/
lemma pancharatnamPhase_smul {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (u v w : JonesVector) :
    pancharatnamPhase (a • u) (b • v) (c • w) = pancharatnamPhase u v w := by
  have h := mul_pos (mul_pos (Complex.normSq_pos.mpr ha) (Complex.normSq_pos.mpr hb))
    (Complex.normSq_pos.mpr hc)
  simp only [pancharatnamPhase, bargmannInvariant_smul, Complex.arg_ofReal_mul h, mul_eq_zero,
    Complex.ofReal_eq_zero, h.ne', false_or]

/-!

## B. Closed cycle of polarizers

-/

/-- Complex transmission coefficient for the cycle `u → v → w → u`.
The intensity factors account for arbitrary choices of representatives.
The coefficient is zero if any representative vanishes. -/
def cycleAmplitude (u v w : JonesVector) : ℂ :=
  conj (bargmannInvariant u v w) / ↑(u.intensity * v.intensity * w.intensity)

/-- The output of three successive ideal polarizers is proportional to the initial field. -/
lemma project_cycle (u v w : JonesVector) :
    (ℂ ∙ u).starProjection ((ℂ ∙ w).starProjection ((ℂ ∙ v).starProjection u)) =
      cycleAmplitude u v w • u := by
  simp only [Submodule.starProjection_singleton, inner_smul_right, cycleAmplitude,
    bargmannInvariant, map_mul, inner_conj_symm, intensity, Complex.ofReal_mul,
    div_eq_mul_inv, mul_inv_rev]
  congr 1
  ac_rfl

/-- When all three overlaps are nonzero the phase is the argument of the return amplitude. -/
lemma pancharatnamPhase_eq_arg {u v w : JonesVector} (h : bargmannInvariant u v w ≠ 0) :
    pancharatnamPhase u v w = some ((cycleAmplitude u v w).arg : Real.Angle) := by
  obtain ⟨huv, hvw, hwu⟩ := (bargmannInvariant_ne_zero_iff u v w).mp h
  have hu : u ≠ 0 := by rintro rfl; simp at huv
  have hv : v ≠ 0 := by rintro rfl; simp at hvw
  have hw : w ≠ 0 := by rintro rfl; simp at hwu
  have hp : 0 < u.intensity * v.intensity * w.intensity := by
    unfold intensity
    positivity
  rw [pancharatnamPhase, ite_eq_right h, cycleAmplitude, Complex.arg_div_ofReal _ hp,
    Complex.arg_conj_coe_angle]

end Optics.JonesVector
