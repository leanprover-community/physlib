/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Init
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.ChartFamily
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.DegenerationKind

/-!

# Chart family transitions

The allowed transitions between chart families and their degeneration kinds.

## i. Overview

The spheroidal and hyperboloidal charts meet the spherical chart at focal parameter zero. The
spheroidal chart also meets the paraboloidal chart at focal parameter infinity. The paraboloidal
and spherical charts meet through an exact quadratic coordinate change. The toroidal chart meets
the spherical chart through an exact flat-space link. `FamilyTransition` lists these pairs and
`degenerationKind` records the kind of each.

## ii. Key results

- `Metrics.Transitions.FamilyTransition`, `DegenerationKind`, `degenerationKind`,
  `familyTransition_iff` : the allowed chart transitions, their degeneration kinds and the
  transition table.

## iii. Table of contents

- A. Family transitions

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

/-!

## A. Family transitions

The spheroidal and hyperboloidal charts meet the spherical chart at focal parameter zero. The
spheroidal chart also meets the paraboloidal chart at focal parameter infinity. The paraboloidal
and spherical charts meet through an exact quadratic coordinate change. The toroidal chart meets
the spherical chart through an exact flat-space link.

-/

/-- The allowed transitions between chart families of the layer. The constructors are the
complete list of family degenerations. The spheroidal and hyperboloidal charts meet the spherical
chart at focal parameter zero. The spheroidal chart meets the paraboloidal chart at focal
parameter infinity. The paraboloidal and spherical charts meet through the exact quadratic
coordinate change. The toroidal chart meets the spherical chart through the exact flat-space
link. -/
inductive FamilyTransition : ChartFamily → ChartFamily → Prop where
  | spheroidal_spherical : FamilyTransition .spheroidal .spherical
  | spheroidal_paraboloidal : FamilyTransition .spheroidal .paraboloidal
  | paraboloidal_spherical : FamilyTransition .paraboloidal .spherical
  | hyperboloidal_spherical : FamilyTransition .hyperboloidal .spherical
  | toroidal_spherical : FamilyTransition .toroidal .spherical

/-- The parameter degeneration attached to a pair of chart families, if the pair is an allowed
transition. -/
def degenerationKind : ChartFamily → ChartFamily → Option DegenerationKind
  | .spheroidal, .spherical => some .focalZero
  | .spheroidal, .paraboloidal => some .focalInfinity
  | .paraboloidal, .spherical => some .quadraticChange
  | .hyperboloidal, .spherical => some .focalZero
  | .toroidal, .spherical => some .exactChange
  | _, _ => none

/-- The family-level transition table, written as a disjunction. -/
lemma familyTransition_iff {source target : ChartFamily} :
    FamilyTransition source target ↔
      (source = .spheroidal ∧ target = .spherical) ∨
      (source = .spheroidal ∧ target = .paraboloidal) ∨
      (source = .paraboloidal ∧ target = .spherical) ∨
      (source = .hyperboloidal ∧ target = .spherical) ∨
      (source = .toroidal ∧ target = .spherical) := by
  constructor
  · intro h
    cases h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .spheroidal_spherical
    · exact .spheroidal_paraboloidal
    · exact .paraboloidal_spherical
    · exact .hyperboloidal_spherical
    · exact .toroidal_spherical

end Transitions

end Metrics

end GeneralRelativity
