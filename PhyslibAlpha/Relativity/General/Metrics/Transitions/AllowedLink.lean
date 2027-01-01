/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Transitions.AllowedTransition
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.FamilyLink

/-!

# Links between chart phases

The equivalence closure of the allowed phase transitions.

## i. Overview

`AllowedLink` closes the allowed phase transitions under reflexivity, symmetry and transitivity.
Every allowed phase link projects to a chart family link. It also preserves the mass, charge and
cosmological constant of the profile.

## ii. Key results

- `Metrics.Transitions.AllowedLink`, `AllowedLink.familyLink`, `AllowedLink.profile_eq` : the
  allowed phase links, their projection to chart family links and their profile conservation.

## iii. Table of contents

- A. Allowed phase links

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

/-!

## A. Allowed phase links

`AllowedLink` closes the allowed phase transitions under reflexivity, symmetry and transitivity.
Every allowed phase link projects to a chart family link. It also preserves the mass, charge and
cosmological constant of the profile.

-/

/-- The reflexive, symmetric and transitive closure of the allowed phase transitions. -/
inductive AllowedLink : Phase → Phase → Prop where
  | refl (P : Phase) : AllowedLink P P
  | ofTransition {P Q : Phase} (h : AllowedTransition P Q) : AllowedLink P Q
  | symm {P Q : Phase} (h : AllowedLink P Q) : AllowedLink Q P
  | trans {P Q R : Phase} (h₁ : AllowedLink P Q) (h₂ : AllowedLink Q R) :
      AllowedLink P R

/-- Every allowed phase link projects to a chart-family link. -/
lemma AllowedLink.familyLink {P Q : Phase} (h : AllowedLink P Q) :
    FamilyLink P.family Q.family := by
  induction h with
  | refl P => exact .refl P.family
  | ofTransition h => exact .ofTransition h.familyTransition
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Every allowed phase link preserves the profile parameters of the phase. -/
lemma AllowedLink.profile_eq {P Q : Phase} (h : AllowedLink P Q) :
    P.state.mass = Q.state.mass ∧ P.state.charge = Q.state.charge ∧
      P.state.cosmologicalConstant = Q.state.cosmologicalConstant := by
  induction h with
  | refl _ => exact ⟨rfl, rfl, rfl⟩
  | ofTransition h =>
      cases h with
      | spheroidal_spherical a M Q Λ ha => exact ⟨rfl, rfl, rfl⟩
      | spheroidal_paraboloidal a M Q Λ ha => exact ⟨rfl, rfl, rfl⟩
      | paraboloidal_spherical M Q Λ => exact ⟨rfl, rfl, rfl⟩
      | hyperboloidal_spherical a M Q Λ ha => exact ⟨rfl, rfl, rfl⟩
      | toroidal_spherical a M Q Λ ha => exact ⟨rfl, rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, ih₁.2.1.trans ih₂.2.1, ih₁.2.2.trans ih₂.2.2⟩

end Transitions

end Metrics

end GeneralRelativity
