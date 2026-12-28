/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Transitions.FamilyTransition

/-!

# Links between chart families

The equivalence closure of the chart family transitions.

## i. Overview

`FamilyLink` closes the family transitions under reflexivity, symmetry and transitivity.
Because every chart family meets the spherical chart, every pair of chart families is linked.

## ii. Key results

- `Metrics.Transitions.FamilyLink`, `familyLink_all` : the chart family links and the fact that
  every pair of chart families is linked.

## iii. Table of contents

- A. Family links

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

/-!

## A. Family links

`FamilyLink` closes the family transitions under reflexivity, symmetry and transitivity.
Because every chart family meets the spherical chart, every pair of chart families is linked.

-/

/-- The reflexive, symmetric and transitive closure of the chart degenerations. A chart link
records that two families are connected by a sequence of allowed degenerations and their
inverses. -/
inductive FamilyLink : ChartFamily → ChartFamily → Prop where
  | refl (F : ChartFamily) : FamilyLink F F
  | ofTransition {F G : ChartFamily} (h : FamilyTransition F G) : FamilyLink F G
  | symm {F G : ChartFamily} (h : FamilyLink F G) : FamilyLink G F
  | trans {F G H : ChartFamily} (h₁ : FamilyLink F G) (h₂ : FamilyLink G H) :
      FamilyLink F H

/-- Every pair of chart families in the layer is linked. -/
lemma familyLink_all (F G : ChartFamily) : FamilyLink F G := by
  have hspherical : ∀ F : ChartFamily, FamilyLink F .spherical := by
    intro F
    cases F
    · exact .refl _
    · exact .ofTransition .spheroidal_spherical
    · exact .ofTransition .paraboloidal_spherical
    · exact .ofTransition .hyperboloidal_spherical
    · exact .ofTransition .toroidal_spherical
  exact .trans (hspherical F) (.symm (hspherical G))

end Transitions

end Metrics

end GeneralRelativity
