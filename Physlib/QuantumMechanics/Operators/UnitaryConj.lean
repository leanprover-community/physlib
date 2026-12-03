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

This module defines the conjugation of partially-defined operators by a unitary operator
(*i.e.* lineary isometry equivalence).

## ii. Key results

Definitions
- `unitaryConj u` : For `u : H ≃ₗᵢ[ℂ] H'`, the map from `H →ₗ.[ℂ] H` to `H' →ₗ.[ℂ] H'` which sends
  `A` to the conjugated operator "`u A u⁻¹`".
- `unitaryConjAddHom u` : `unitaryConj u` bundled as an additive monoid homomorphism.
- `unitaryConjMulHom u` : `unitaryConj u` bundled as a multiplicative monoid homomorphism.

Results
- `unitaryConj_comp_unitaryConj` / `unitaryConj_map_unitaryConj` :
  The identity `v (u A u⁻¹) v⁻¹ = (v u) A (v u)⁻¹`.
- `unitaryConj_map_mul` : The identity `(A * B) u⁻¹ = (u A u⁻¹) * (u B u⁻¹)`.
- `IsFormalAdjoint.unitaryConj` : Conjugation by `u` preserves formal adjoints.
- `HasDenseDomain.unitaryConj` : Conjugation by `u` preserves dense domains.
- `unitaryConj_sub_smul_surjective` : For a partially-defined operator `A`,
  if `A - z • 1` is surjective then so too is `(u A u⁻¹) - z • 1`.

## iii. Table of contents

- A. Definition of unitary conjugation
  - A.1. Domain
  - A.2. Linear map
- B. Basic properties
- C. As monoid homomorphisms
- D. Miscellanea

## iv. References

-/

@[expose] public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  (u : H ≃ₗᵢ[ℂ] H') (A B : H →ₗ.[ℂ] H)

namespace LinearIsometryEquiv

/-!
## A. Definition of unitary conjugation
-/

/-- For a unitary operator `u : H ≃ₗᵢ[ℂ] H'`, the map which sends a partially-defined
operator `A : H →ₗ.[ℂ] H` to the conjugated operator `u A u⁻¹ : H' →ₗ.[ℂ] H'`
that has domain `u (A.domain) = u⁻¹ ⁻¹' (A.domain)` and acts as `y ↦ u (A (u⁻¹ y)) `. -/
def unitaryConj : H' →ₗ.[ℂ] H' where
  domain := A.domain.comap u.symm.toLinearMap
  toFun := u.toLinearMap ∘ₗ A.toFun ∘ₗ
    (u.symm ∘ₗ (A.domain.comap u.symm.toLinearMap).subtype).codRestrict A.domain Subtype.mem

/-!
### A.1. Domain
-/

/-- The domain of `u A u⁻¹` is the pull-back of `D(A)` by `u⁻¹`. -/
lemma unitaryConj_domain : (u.unitaryConj A).domain = A.domain.comap u.symm.toLinearMap := rfl

/-- The domain of `u A u⁻¹` is the push-forward of `D(A)` by `u`. -/
lemma unitaryConj_domain' : (u.unitaryConj A).domain = A.domain.map u.toLinearMap := by
  ext
  simp [unitaryConj_domain]

variable {u A}

/-- Membership in the conjugated domain: `x ∈ D(u A u⁻¹) ↔ u⁻¹ x ∈ D(A)`. -/
@[simp]
lemma mem_unitaryConj_domain_iff {x : H'} : x ∈ (u.unitaryConj A).domain ↔ u.symm x ∈ A.domain :=
  Iff.rfl

variable (u) in
/-- `u` maps `D(A)` into `D(u A u⁻¹)`. -/
lemma map_mem_unitaryConj_domain (y : A.domain) : u y ∈ (u.unitaryConj A).domain := by simp

/-!
### A.2. Linear map
-/

/-- The defining formula `(u A u⁻¹) x = u (A (u⁻¹ x))`. -/
lemma unitaryConj_map_apply (x : (u.unitaryConj A).domain) :
    u.unitaryConj A x = u (A ⟨u.symm x, mem_unitaryConj_domain_iff.mp x.2⟩) := rfl

variable (u) in
/-- The action on the image domain: `(u A u⁻¹)(u y) = u (A y)` for `y ∈ D(A)`. -/
@[simp]
lemma unitaryConj_map_apply' (y : A.domain) :
    u.unitaryConj A ⟨u y, u.map_mem_unitaryConj_domain y⟩ = u (A y) := by
  simp only [unitaryConj_map_apply, u.symm_apply_apply]

/-!
## B. Basic properties
-/

variable (u A)

@[simp]
lemma refl_unitaryConj : (refl ℂ H).unitaryConj = id := rfl

@[simp]
lemma neg_unitaryConj : (neg _ : H ≃ₗᵢ[ℂ] H).unitaryConj = id := by
  funext A
  rw [id_eq]
  refine LinearPMap.dExt ?_ fun x y h ↦ ?_
  · ext; simp
  · simp only [unitaryConj_map_apply, h, symm_neg, coe_neg, ← Submodule.coe_neg,
      ← LinearPMap.map_neg, neg_neg y]

lemma unitaryConj_comp_unitaryConj
    {H'' : Type*} [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] (u' : H' ≃ₗᵢ[ℂ] H'') :
    u'.unitaryConj ∘ u.unitaryConj = (u.trans u').unitaryConj :=
  rfl

/-- The identity `u' (u A u⁻¹) u'⁻¹ = (u' u) A (u' u)⁻¹`. -/
lemma unitaryConj_map_unitaryConj
    {H'' : Type*} [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] (u' : H' ≃ₗᵢ[ℂ] H'') :
    u'.unitaryConj (u.unitaryConj A) = (u.trans u').unitaryConj A :=
  rfl

@[simp]
lemma symm_unitaryConj_map_unitaryConj : u.symm.unitaryConj (u.unitaryConj A) = A := by
  simp [unitaryConj_map_unitaryConj]

@[simp]
lemma unitaryConj_map_symm_unitaryConj (A' : H' →ₗ.[ℂ] H') :
    u.unitaryConj (u.symm.unitaryConj A') = A' := by
  simp [unitaryConj_map_unitaryConj]

@[simp]
lemma unitaryConj_map_zero : u.unitaryConj 0 = 0 := by ext <;> simp [unitaryConj_map_apply]

@[simp]
lemma unitaryConj_map_one : u.unitaryConj 1 = 1 := by ext <;> simp [unitaryConj_map_apply]

lemma unitaryConj_map_neg : u.unitaryConj (-A) = -u.unitaryConj A := by
  ext <;> simp [u.unitaryConj_map_apply]

lemma unitaryConj_map_smul (c : ℂ) : u.unitaryConj (c • A) = c • u.unitaryConj A := by
  ext <;> simp [u.unitaryConj_map_apply]

lemma unitaryConj_map_add : u.unitaryConj (A + B) = u.unitaryConj A + u.unitaryConj B := by
  ext <;> simp [LinearPMap.add_domain, LinearPMap.add_apply, u.unitaryConj_map_apply]

lemma unitaryConj_map_sub : u.unitaryConj (A - B) = u.unitaryConj A - u.unitaryConj B := by
  ext <;> simp [LinearPMap.sub_domain, LinearPMap.sub_apply, u.unitaryConj_map_apply]

/-- The identity `u (A * B) u⁻¹ = (u A u⁻¹) * (u B u⁻¹)`. -/
lemma unitaryConj_map_mul : u.unitaryConj (A * B) = u.unitaryConj A * u.unitaryConj B := by
  ext <;> simp [LinearPMap.mul_def, LinearPMap.compRestricted_domain, u.unitaryConj_map_apply]

/-!
## C. As monoid homomorphisms

`u.unitaryConj` is both an additive and multiplicative homomorphism.
It cannot be upgraded to a ring homomorphism because `H →ₗ.[ℂ] H` is not a `Module`
(*e.g.* because `0 * A ≤ 0`, not `0 * A = 0`: in general the domains do not match).
-/

/-- `u.unitaryConj` bundled as an additive monoid homomorphism. -/
@[simps]
def unitaryConjAddHom : (H →ₗ.[ℂ] H) →+ H' →ₗ.[ℂ] H' where
  toFun := u.unitaryConj
  map_zero' := u.unitaryConj_map_zero
  map_add' _ _ := u.unitaryConj_map_add _ _

/-- `u.unitaryConj` bundled as a multiplicative monoid homomorphism. -/
@[simps]
def unitaryConjMulHom : (H →ₗ.[ℂ] H) →* H' →ₗ.[ℂ] H' where
  toFun := u.unitaryConj
  map_mul' _ _ := u.unitaryConj_map_mul _ _
  map_one' := u.unitaryConj_map_one

end LinearIsometryEquiv

/-!
## D. Miscellanea
-/

namespace LinearPMap

variable {A B}

open scoped InnerProductSpace in
/-- Unitary conjugation preserves formal adjointness. If `A` is a formal adjoint of `B`, then
`u A u⁻¹` is a formal adjoint of `u B u⁻¹`. Unitary conjugation preserves symmetry when `A = B`. -/
lemma IsFormalAdjoint.unitaryConj (h : A.IsFormalAdjoint B) :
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
  obtain ⟨w, hw⟩ : ∃ w : A.domain, A w - z • w = u.symm φ := ⟨⟨ξ, (Submodule.mem_inf.mp ξ.2).1⟩, hξ⟩
  use ⟨u w, Submodule.mem_inf.mpr ⟨u.map_mem_unitaryConj_domain w, Submodule.mem_top⟩⟩
  simp_all [sub_apply, u.unitaryConj_map_apply, sub_eq_iff_eq_add]

end LinearPMap
