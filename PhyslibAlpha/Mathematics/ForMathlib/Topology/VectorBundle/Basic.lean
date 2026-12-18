/-
Copyright (c) 2020 Nicolò Cavalleri. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolò Cavalleri, Sébastien Gouëzel, Heather Macbeth, Patrick Massot, Floris van Doorn,
  Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Basic

/-!
# Composition and inversion in bundle coordinates

`ContinuousLinearMap.inCoordinates` reads a linear map between fibres of two vector bundles in
the reference trivializations.

## i. Overview

This file shows that the readout commutes with composition and
with `ContinuousLinearMap.inverse`, the local forms of composing and inverting bundle maps.

## ii. Key results

* `ContinuousLinearMap.inCoordinates_comp`: the readout of `w ∘ u` is the composite of the
  readouts, for semilinear maps over three possibly different scalar fields; only the middle
  point must lie in its reference base set.
* `ContinuousLinearMap.inverse_inCoordinates` commutes inversion with coordinate readout
  for every pair of points, even outside the chart domains.
* `ContinuousLinearMap.isInvertible_inCoordinates_iff` detects invertibility on the chart domains.

## iii. Table of contents

- A. Composition and inversion in bundle coordinates

## iv. References

* `Mathlib.Topology.VectorBundle.Basic`
-/

/-!
## A. Composition and inversion in bundle coordinates
-/

@[expose] public section

noncomputable section

open Bundle Set Topology

namespace ContinuousLinearMap

section Semilinear

variable {𝕜₁ 𝕜₂ 𝕜₃ B₁ B₂ B₃ F₁ F₂ F₃ : Type*}
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜₁ →+* 𝕜₃}
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
  [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace B₃]
  {E₁ : B₁ → Type*} [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜₁ (E₁ x)]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜₁ F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜₁ F₁ E₁]
  {E₂ : B₂ → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜₂ (E₂ x)]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜₂ F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜₂ F₂ E₂]
  {E₃ : B₃ → Type*} [∀ x, AddCommMonoid (E₃ x)] [∀ x, Module 𝕜₃ (E₃ x)]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜₃ F₃]
  [TopologicalSpace (TotalSpace F₃ E₃)] [∀ x, TopologicalSpace (E₃ x)]
  [FiberBundle F₃ E₃] [VectorBundle 𝕜₃ F₃ E₃]

/-- A map has zero coordinates outside the product of the two chart domains. -/
lemma inCoordinates_eq_zero_of_notMem {x₀ x : B₁} {y₀ y : B₂} (ϕ : E₁ x →SL[σ₁₂] E₂ y)
    (h : (x, y) ∉ (trivializationAt F₁ E₁ x₀).baseSet ×ˢ
      (trivializationAt F₂ E₂ y₀).baseSet) :
    inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ = 0 := by
  ext v
  by_cases hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet
  · have hy : y ∉ (trivializationAt F₂ E₂ y₀).baseSet := fun hy ↦ h ⟨hx, hy⟩
    rw [inCoordinates, comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_notMem _ hy]
    rfl
  · rw [inCoordinates, comp_apply, comp_apply, Trivialization.symmL_apply_of_notMem _ hx,
      map_zero, map_zero, zero_apply]

/-- Coordinate readouts preserve composition. Only the middle point must belong to its
reference frame, where the two inserted coordinate maps cancel. -/
lemma inCoordinates_comp {x₁ : B₁} {x₂ : B₂} {x₃ : B₃}
    (y₁ : B₁) (y₂ : B₂) (y₃ : B₃) (hx₂ : x₂ ∈ (trivializationAt F₂ E₂ y₂).baseSet)
    (u : E₁ x₁ →SL[σ₁₂] E₂ x₂) (w : E₂ x₂ →SL[σ₂₃] E₃ x₃) :
    inCoordinates F₁ E₁ F₃ E₃ y₁ x₁ y₃ x₃ (w.comp u : E₁ x₁ →SL[σ₁₃] E₃ x₃) =
      (inCoordinates F₂ E₂ F₃ E₃ y₂ x₂ y₃ x₃ w).comp
        (inCoordinates F₁ E₁ F₂ E₂ y₁ x₁ y₂ x₂ u) := by
  ext v
  simp only [inCoordinates, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Trivialization.symmL_continuousLinearMapAt _ hx₂]

end Semilinear

section Inverse

variable {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₂ : B' → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- On the two reference base sets the coordinate legs are equivalences. -/
lemma isInvertible_inCoordinates_iff {x₀ x : B} {y₀ y : B'} {ϕ : E₁ x →L[𝕜] E₂ y}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) :
    (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ).IsInvertible ↔ ϕ.IsInvertible := by
  rw [inCoordinates_eq hx hy, isInvertible_equiv_comp, isInvertible_comp_equiv]

/-- `ContinuousLinearMap.inverse` intertwines `ContinuousLinearMap.inCoordinates` in the two
directions. Invertibility of `ϕ` is not needed: on the base sets of the reference trivializations
the coordinate legs are invertible, and `inverse` reverses composition with an invertible map
whether or not the middle map is invertible. -/
lemma inCoordinates_inverse {x₀ x : B} {y₀ y : B'} (ϕ : E₁ x →L[𝕜] E₂ y)
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) :
    inCoordinates F₂ E₂ F₁ E₁ y₀ y x₀ x (inverse ϕ) =
      inverse (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ) := by
  rw [inCoordinates_eq hy hx, inCoordinates_eq hx hy, inverse_equiv_comp, inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.comp_assoc]

/-- The inverse of the coordinate map equals the coordinate map of the inverse
everywhere. Off either chart domain both maps vanish, and `inverse 0 = 0`. -/
lemma inverse_inCoordinates {x₀ x : B} {y₀ y : B'} (ϕ : E₁ x →L[𝕜] E₂ y) :
    inverse (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ) =
      inCoordinates F₂ E₂ F₁ E₁ y₀ y x₀ x (inverse ϕ) := by
  by_cases h : (x, y) ∈ (trivializationAt F₁ E₁ x₀).baseSet ×ˢ
      (trivializationAt F₂ E₂ y₀).baseSet
  · exact (inCoordinates_inverse ϕ h.1 h.2).symm
  · rw [inCoordinates_eq_zero_of_notMem ϕ h, inverse_zero]
    symm
    exact inCoordinates_eq_zero_of_notMem _ (fun h' ↦ h ⟨h'.2, h'.1⟩)

end Inverse

end ContinuousLinearMap
