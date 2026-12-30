/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Physlib.SpaceAndTime.GalileanGroup.Basic

/-!

# The Galilean group acts faithfully

A Galilean transformation is determined by its action on time and space.

## i. Overview

The translations of a Galilean transformation can be read off from the image of the origin of time
and space, its boost velocity from the image of a later event at the origin of space, and its
rotation from the images of the events simultaneous with the origin. Two Galilean transformations
with the same action are therefore equal.

## ii. Key results

- `GalileanGroup.eq_of_forall_smul_eq` : Two Galilean transformations with the same action on time
  and space are equal.
- The instance `FaithfulSMul (GalileanGroup d) (Time × Space d)`.

## iii. Table of contents

- A. Transformations with the same action

## iv. References

* None.

-/

@[expose] public section

namespace GalileanGroup

variable {d : ℕ}

/-!

## A. Transformations with the same action

-/

/-- Two Galilean transformations with the same action on time and space are equal. -/
lemma eq_of_forall_smul_eq {g k : GalileanGroup d} (h : ∀ p : Time × Space d, g • p = k • p) :
    g = k := by
  have h1 : g.timeTranslation = k.timeTranslation := by
    simpa using congrArg Prod.fst (h (0, 0))
  have h2 : ∀ (t : Time) (x : Space d) (i : Fin d),
      (g.rotation • (x -ᵥ (0 : Space d))) i + t.val * g.velocity i + g.spaceTranslation i =
        (k.rotation • (x -ᵥ (0 : Space d))) i + t.val * k.velocity i + k.spaceTranslation i :=
    fun t x i => by
      simpa only [smul_snd, actSpace_apply] using congrArg (fun p => p.2 i) (h (t, x))
  have h3 : g.spaceTranslation = k.spaceTranslation := by
    ext i
    simpa using h2 0 0 i
  have h4 : g.velocity = k.velocity := by
    ext i
    simpa [h3] using h2 1 0 i
  refine GalileanGroup.ext (Subtype.ext (Matrix.ext fun i j => ?_)) h4 h3 h1
  have h5 := h2 0 (EuclideanSpace.single j (1 : ℝ) +ᵥ (0 : Space d)) i
  rw [vadd_vsub, h3] at h5
  simpa [Submonoid.smul_def, Matrix.smul_eq_mulVec] using h5

instance : FaithfulSMul (GalileanGroup d) (Time × Space d) := ⟨eq_of_forall_smul_eq⟩

end GalileanGroup
