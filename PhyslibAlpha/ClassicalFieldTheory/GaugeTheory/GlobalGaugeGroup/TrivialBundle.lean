/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibAlpha.Mathematics.TauCeti.Topology.FiberBundle.Principal.Basic
/-!
# The trivial principal bundle over spacetime

The trivial principal bundle of a global gauge group over spacetime, with local gauge
transformations as its automorphisms.

## i. Overview

Geometrically, a gauge theory with global gauge group `G` is described by a principal
`G`-bundle over spacetime, and a gauge transformation is an automorphism of this bundle which
maps each fiber to itself and commutes with the right action of `G`. Minkowski spacetime is
contractible, so every principal bundle over it is isomorphic to the trivial bundle
`SpaceTime d × G`. This is `G.TrivialBundle d`, which is a principal bundle by
`TauCeti.PrincipalBundle.trivial`.

A local gauge transformation `U : SpaceTime d → G` acts on the trivial bundle by left
multiplication in each fiber, `(x, p) ↦ (x, U x * p)`. Left multiplication commutes with right
multiplication, so this map preserves the principal bundle structure, and it is continuous when
`U` is. Conversely, every fiber-preserving map of the bundle which commutes with the right action
of `G` arises from exactly one local gauge transformation, with `U x` the image of the identity in
the fiber over `x`. A global gauge transformation, which takes the same value at every point,
is the case of a constant `U`.

## ii. Key results

- `GlobalGaugeGroup.TrivialBundle` : the trivial principal `G`-bundle over spacetime.
- `GlobalGaugeGroup.gaugeAction` : the action of local gauge transformations on the trivial
  bundle.
- `GlobalGaugeGroup.gaugeAction_op_smul` : local gauge transformations commute with the right
  action of `G`.
- `GlobalGaugeGroup.continuous_gaugeAction` : a continuous local gauge transformation acts
  continuously.
- `GlobalGaugeGroup.existsUnique_gaugeAction_eq` : every fiber-preserving map of the trivial
  bundle commuting with the right action of `G` is a unique local gauge transformation.

## iii. Table of contents

- A. The trivial principal bundle
- B. The action of local gauge transformations
- C. Properties of the action
- D. Equivariant maps are local gauge transformations

## iv. References

* None.

-/

@[expose] public section

open Bundle
open scoped RightActions

namespace GlobalGaugeGroup

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-!

## A. The trivial principal bundle

-/

/-- The trivial principal `G`-bundle `SpaceTime d × G` over spacetime, whose fiber over each
  point is a copy of the global gauge group `G`. -/
abbrev TrivialBundle (G : GlobalGaugeGroup κ) (d : ℕ) : SpaceTime d → Type :=
  Bundle.Trivial (SpaceTime d) G.toSubgroup

/-!

## B. The action of local gauge transformations

-/

variable {G : GlobalGaugeGroup κ} {d : ℕ}

/-- The action of a local gauge transformation `U` on the trivial principal bundle, by left
  multiplication `(x, p) ↦ (x, U x * p)` in each fiber. -/
def gaugeAction :
    (SpaceTime d → G.toSubgroup) →* Equiv.Perm (TotalSpace G.toSubgroup (G.TrivialBundle d)) where
  toFun U :=
    { toFun z := ⟨z.proj, U z.proj * z.snd⟩
      invFun z := ⟨z.proj, (U z.proj)⁻¹ * z.snd⟩
      left_inv _ := by simp
      right_inv _ := by simp }
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul_assoc]

@[simp]
lemma gaugeAction_apply (U : SpaceTime d → G.toSubgroup) (x : SpaceTime d) (p : G.toSubgroup) :
    gaugeAction U ⟨x, p⟩ = ⟨x, U x * p⟩ := rfl

/-!

## C. Properties of the action

-/

@[simp]
lemma gaugeAction_proj (U : SpaceTime d → G.toSubgroup)
    (z : TotalSpace G.toSubgroup (G.TrivialBundle d)) :
    (gaugeAction U z).proj = z.proj := rfl

/-- Local gauge transformations commute with the right action of `G` on the trivial bundle. -/
lemma gaugeAction_op_smul (U : SpaceTime d → G.toSubgroup)
    (z : TotalSpace G.toSubgroup (G.TrivialBundle d)) (g : G.toSubgroup) :
    gaugeAction U (z <• g) = gaugeAction U z <• g := by
  obtain ⟨x, p⟩ := z
  simp [mul_assoc]

/-- A continuous local gauge transformation acts continuously on the trivial bundle. -/
lemma continuous_gaugeAction {U : SpaceTime d → G.toSubgroup} (hU : Continuous U) :
    Continuous (gaugeAction U) := by
  let e := Trivial.homeomorphProd (SpaceTime d) G.toSubgroup
  have h : Continuous fun z : TotalSpace G.toSubgroup (G.TrivialBundle d) =>
      ((e z).1, U (e z).1 * (e z).2) :=
    (continuous_fst.comp e.continuous).prodMk
      ((hU.comp (continuous_fst.comp e.continuous)).mul (continuous_snd.comp e.continuous))
  exact e.symm.continuous.comp h

/-!

## D. Equivariant maps are local gauge transformations

-/

/-- Every map of the trivial principal bundle which preserves fibers and commutes with the right
  action of `G` is the action of exactly one local gauge transformation, whose value at `x` is
  the image of the identity in the fiber over `x`. -/
lemma existsUnique_gaugeAction_eq
    (f : TotalSpace G.toSubgroup (G.TrivialBundle d) → TotalSpace G.toSubgroup (G.TrivialBundle d))
    (hproj : ∀ z, (f z).proj = z.proj) (hsmul : ∀ z (g : G.toSubgroup), f (z <• g) = f z <• g) :
    ∃! U : SpaceTime d → G.toSubgroup, ⇑(gaugeAction U) = f := by
  refine ⟨fun x => (f ⟨x, 1⟩).snd, funext fun ⟨x, p⟩ => ?_, fun V hV => funext fun x => ?_⟩
  · have h : (⟨x, p⟩ : TotalSpace G.toSubgroup (G.TrivialBundle d)) = ⟨x, 1⟩ <• p := by simp
    refine (TotalSpace.toProd _ _).injective (Prod.ext (hproj ⟨x, p⟩).symm ?_)
    show (f ⟨x, 1⟩).snd * p = (f ⟨x, p⟩).snd
    rw [h, hsmul]
    simp
  · simpa using congrArg TotalSpace.snd (congrFun hV ⟨x, 1⟩)

end GlobalGaugeGroup
