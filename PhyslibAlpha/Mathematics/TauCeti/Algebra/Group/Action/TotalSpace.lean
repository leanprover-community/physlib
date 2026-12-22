/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Bundle
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Fibrewise actions on total spaces

An action on each fibre acts on the total space without changing the base point.

## i. Overview

An action on each fibre acts on the total space without changing the base point. This lets
fibrewise bundle actions use the usual group-action interfaces on their total spaces.

## ii. Key results

- `Bundle.TotalSpace.instSMul` : the fibrewise scalar action on the total space.
- `Bundle.TotalSpace.instMulAction` : the fibrewise monoid action on the total space.

## iii. Table of contents

- A. Fibrewise actions

## iv. References

* Vendored from Tau Ceti, release `v4.36.0`, file
  `TauCeti/Algebra/Group/Action/TotalSpace.lean`, https://github.com/TauCetiProject/TauCeti.

-/

public section

/-! ## A. Fibrewise actions -/

namespace Bundle.TotalSpace

variable {B F G : Type*} {E : B → Type*}

/-- The fibrewise scalar action on the total space, which fixes the base point. -/
instance instSMul [∀ b, SMul G (E b)] : SMul G (TotalSpace F E) where
  smul g p := ⟨p.proj, g • p.snd⟩

@[simp]
lemma smul_mk [∀ b, SMul G (E b)] (g : G) (b : B) (v : E b) :
    g • (⟨b, v⟩ : TotalSpace F E) = ⟨b, g • v⟩ := rfl

@[simp]
lemma proj_smul [∀ b, SMul G (E b)] (g : G) (p : TotalSpace F E) :
    (g • p).proj = p.proj := rfl

@[simp]
lemma snd_smul [∀ b, SMul G (E b)] (g : G) (p : TotalSpace F E) :
    (g • p).snd = g • p.snd := rfl

/-- The fibrewise monoid action on the total space. -/
instance instMulAction [Monoid G] [∀ b, MulAction G (E b)] : MulAction G (TotalSpace F E) where
  one_smul p := by cases p; simp
  mul_smul g h p := by cases p; simp [mul_smul]

end Bundle.TotalSpace
