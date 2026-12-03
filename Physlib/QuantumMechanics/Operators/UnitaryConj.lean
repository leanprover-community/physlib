/-
Copyright (c) 2026 Adam Bornemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Bornemann, Gregory J. Loges
-/
module

public import Physlib.QuantumMechanics.Operators.Basic
/-!

# Unitary conjugation

## i. Overview

## ii. Key results

## iii. Table of contents

- A. Definition of unitary conjugation
  - A.1. Domain
  - A.2. Linear map
- B. Miscellanea

## iv. References

-/

@[expose] public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  (u : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H)

namespace LinearIsometryEquiv

/-!
## A. Definition of unitary conjugation
-/

/-- The conjugation `u A u⁻¹` of a partially-defined operator `A : H →ₗ.[ℂ] H` by a unitary
`u : H ≃ₗᵢ[ℂ] H'`, with domain `u (A.domain) = u⁻¹ ⁻¹' (A.domain)` and action
`y ↦ u (A (u⁻¹ y))`. Since `u` and `u⁻¹` are `ℂ`-linear, the result is again `ℂ`-linear. -/
def unitaryConj : H' →ₗ.[ℂ] H' where
  domain := A.domain.comap u.symm.toLinearMap
  toFun := u.toLinearMap ∘ₗ A.toFun ∘ₗ
    (u.symm ∘ₗ (A.domain.comap u.symm.toLinearMap).subtype).codRestrict A.domain Subtype.mem

variable {u A}

/-!
### A.1. Domain
-/

/-- Membership in the conjugated domain: `x ∈ D(u A u⁻¹) ↔ u⁻¹ x ∈ D(A)`. -/
lemma mem_unitaryConj_domain_iff {x : H'} :
    x ∈ (unitaryConj u A).domain ↔ u.symm x ∈ A.domain := Iff.rfl

variable (u) in
/-- `u` maps `D(A)` into `D(u A u⁻¹)`. -/
lemma map_mem_unitaryConj_domain (y : A.domain) : u (y : H) ∈ (unitaryConj u A).domain := by
  simpa only [mem_unitaryConj_domain_iff, u.symm_apply_apply] using y.2

/-!
### A.2. Linear map
-/

/-- The defining formula `(u A u⁻¹) x = u (A (u⁻¹ x))`. -/
lemma unitaryConj_apply (x : (u.unitaryConj A).domain) :
    u.unitaryConj A x = u (A ⟨u.symm x, mem_unitaryConj_domain_iff.mp x.2⟩) := rfl

variable (u) in
/-- The action on the image domain: `(u A u⁻¹)(u y) = u (A y)` for `y ∈ D(A)`. -/
lemma unitaryConj_apply_map (y : A.domain) :
    u.unitaryConj A ⟨u y, u.map_mem_unitaryConj_domain y⟩ = u (A y) := by
  simp only [unitaryConj_apply, u.symm_apply_apply]

end LinearIsometryEquiv

/-!
## B. Miscellanea
-/

namespace LinearPMap

variable {A}

open scoped InnerProductSpace in
/-- Unitary conjugation preserves formal adjointness. If `A` is a formal adjoint of `B`, then
`u A u⁻¹` is a formal adjoint of `u B u⁻¹`. Unitary conjugation preserves symmetry when `A = B`. -/
lemma IsFormalAdjoint.unitaryConj {B : H →ₗ.[ℂ] H} (h : A.IsFormalAdjoint B) :
    (u.unitaryConj A).IsFormalAdjoint (u.unitaryConj B) := by
  intro x y
  let x' : A.domain := ⟨u.symm x, u.mem_unitaryConj_domain_iff.mp x.2⟩
  let y' : B.domain := ⟨u.symm y, u.mem_unitaryConj_domain_iff.mp y.2⟩
  calc
    _ = ⟪A x', (y' : H)⟫_ℂ := u.inner_map_eq_flip _ _
    _ = ⟪(x' : H), B y'⟫_ℂ := h x' y'
    _ = ⟪(x : H'), u.unitaryConj B y⟫_ℂ := u.symm.inner_map_eq_flip _ _

/-- If `A` has dense domain, then so does `u A u⁻¹`: the domain `u⁻¹ ⁻¹' (A.domain)` is the
preimage of a dense set under a homeomorphism. -/
lemma HasDenseDomain.unitaryConj (hdense : A.HasDenseDomain) : (u.unitaryConj A).HasDenseDomain :=
  hdense.preimage u.symm.toHomeomorph.isOpenMap

/-- If `A - z` is surjective for a scalar `z : ℂ`, then so is `u A u⁻¹ - z`. -/
lemma unitaryConj_sub_smul_surjective {z : ℂ} (h : Function.Surjective (A - z • 1).toFun) :
    Function.Surjective (u.unitaryConj A - z • 1).toFun := by
  intro φ
  obtain ⟨ξ, hξ⟩ := h (u.symm φ)
  obtain ⟨w, hw⟩ : ∃ w : A.domain, A w - z • (w : H) = u.symm φ :=
    ⟨⟨(ξ : H), (Submodule.mem_inf.mp ξ.2).1⟩, hξ⟩
  refine ⟨⟨u (w : H), Submodule.mem_inf.mpr
    ⟨u.map_mem_unitaryConj_domain w, Submodule.mem_top⟩⟩, ?_⟩
  show u.unitaryConj A ⟨u (w : H), u.map_mem_unitaryConj_domain w⟩ - z • (u (w : H)) = φ
  rw [u.unitaryConj_apply_map, ← _root_.map_smul u, ← _root_.map_sub, hw, u.apply_symm_apply]

end LinearPMap
