/-
Copyright (c) 2026 Robert Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Sneiderman
-/
module

public import Physlib.Mathematics.ForMathlib.SpecialOrthogonalConnected
public import Physlib.Relativity.LorentzGroup.Restricted.FromBoostRotation
/-!

# The connected components of the Lorentz group

The restricted Lorentz group is connected, and is the identity component of the Lorentz group.

## i. Overview

The restricted Lorentz group `SO⁺(1, d)` consists of the Lorentz transformations which are
proper and orthochronous. In this file we prove that it is path connected, and deduce that it
is the connected component of the identity in the Lorentz group `O(1, d)`.

The proof uses the homeomorphism `toBoostRotation` between the restricted Lorentz group and the
product of the Lorentz velocities with the rotation group `SO(d)`. Physically, every restricted
Lorentz transformation is a rotation followed by a boost. The Lorentz velocities form one sheet
of a hyperboloid, which is path connected, and `SO(d)` is path connected, so their product is.

As a consequence, two Lorentz transformations lie in the same connected component if and only
if they agree on whether they are proper and on whether they are orthochronous. In particular,
a time reversal is never in the connected component of the identity, and the parity
transformation is in it exactly when the number of spatial dimensions `d` is even.

## ii. Key results

- `LorentzGroup.restricted_isConnected` states that the restricted Lorentz group is connected.
- `LorentzGroup.restricted_eq_identity_component` states that the restricted Lorentz group is
  the connected component of the identity in the Lorentz group.
- `LorentzGroup.mem_connectedComponent_iff` characterizes the connected components of the
  Lorentz group in terms of the properties of being proper and orthochronous.

## iii. Table of contents

- A. The restricted Lorentz group is connected
- B. The connected components of the Lorentz group

## iv. References

* Weinberg, The Quantum Theory of Fields, Vol 1, Section 2.3. [ref: weinberg_qft1]
-/

@[expose] public section

namespace LorentzGroup

/-!

## A. The restricted Lorentz group is connected

-/

/-- The restricted Lorentz group is a path connected space. -/
instance restricted_pathConnectedSpace {d : ℕ} : PathConnectedSpace (restricted d) :=
  haveI : PathConnectedSpace (Lorentz.Velocity d) :=
    pathConnectedSpace_iff_univ.mpr Lorentz.Velocity.isPathConnected
  toBoostRotation.symm.surjective.pathConnectedSpace toBoostRotation.symm.continuous

/-- The restricted Lorentz group is path connected, as a subset of the Lorentz group. -/
lemma restricted_isPathConnected {d : ℕ} :
    IsPathConnected (restricted d : Set (LorentzGroup d)) :=
  isPathConnected_iff_pathConnectedSpace.mpr restricted_pathConnectedSpace

/-- The restricted Lorentz group is connected. -/
theorem restricted_isConnected {d : ℕ} :
    IsConnected (restricted d : Set (LorentzGroup d)) :=
  restricted_isPathConnected.isConnected

/-- The restricted Lorentz group is the connected component of the identity in the
Lorentz group. -/
lemma restricted_eq_identity_component {d : ℕ} :
    (restricted d) = connectedComponent (1 : LorentzGroup d) :=
  restricted_eq_identity_component_of_isConnected restricted_isConnected

/-!

## B. The connected components of the Lorentz group

-/

/-- Two Lorentz transformations lie in the same connected component of the Lorentz group if and
only if they agree on whether they are proper and on whether they are orthochronous. -/
theorem mem_connectedComponent_iff {d : ℕ} {Λ Λ' : LorentzGroup d} :
    Λ' ∈ connectedComponent Λ ↔
    (IsProper Λ ↔ IsProper Λ') ∧ (IsOrthochronous Λ ↔ IsOrthochronous Λ') := by
  refine ⟨fun h => ⟨isProper_on_connected_component h, isOrthochronous_on_connected_component h⟩,
    fun ⟨hp, ho⟩ => ?_⟩
  /- The transformation `Λ⁻¹ * Λ'` is restricted, and so lies in the identity component. -/
  have hmem : Λ⁻¹ * Λ' ∈ (restricted d : Set (LorentzGroup d)) := by
    refine ⟨?_, ?_⟩
    · simp only [isProper_iff] at hp ⊢
      rw [map_mul, map_inv, inv_mul_eq_one]
      generalize detRep Λ = x at hp ⊢
      generalize detRep Λ' = y at hp ⊢
      revert x y
      decide
    · rw [isOrthochronous_mul_iff, isOrthochronous_inv_iff]
      exact propext ho
  rw [restricted_eq_identity_component] at hmem
  /- Left multiplication by `Λ` maps the identity component into the component of `Λ`. -/
  simpa using (Homeomorph.mulLeft Λ).continuous.image_connectedComponent_subset 1
    ⟨Λ⁻¹ * Λ', hmem, rfl⟩

end LorentzGroup
