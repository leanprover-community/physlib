/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Hamiltonian.Cotangent
public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.Force
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.LocalDiffeomorph

/-!

# Hyperregular Lagrangians

A hyperregular Lagrangian system is equivalent to a Hamiltonian system on the cotangent bundle.

## i. Overview

A Lagrangian `L` is hyperregular when it is regular and its Legendre map `FL : TQ → T*Q` is a
bijection. Then `FL` is a diffeomorphism from the states of motion onto the phase space. The
Hamiltonian `H = E ∘ FL⁻¹` is the energy written in positions and momenta. A trajectory `γ` in
`Q` is a motion of `L` exactly when its momenta `t ↦ FL(γ̇ t)` form a motion of `H` in `T*Q`. The
Lagrangian and the Hamiltonian description of the system are therefore equivalent.

## ii. Key results

- `Lagrangian.IsHyperregular` : A regular Lagrangian with a bijective Legendre map.
- `Lagrangian.IsHyperregular.legendreDiffeomorph` : The Legendre map as a diffeomorphism.
- `Lagrangian.IsHyperregular.hamiltonian` : The Hamiltonian `H = E ∘ FL⁻¹`.
- `Lagrangian.IsHyperregular.isMotion_iff` : Lagrange's and Hamilton's equations describe the
  same motions.

## iii. Table of contents

- A. Hyperregular Lagrangians
- B. The Hamiltonian of a hyperregular Lagrangian
- C. Lagrange's and Hamilton's equations

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.6, in
  particular Theorem 3.6.2 [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  section 7.4 [ref: MarsdenRatiu1999].
- Sections A and B are adapted from the Tau Ceti library,
  `TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hyperregular`.

-/

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

namespace Lagrangian

/-!

## A. Hyperregular Lagrangians

-/

/-- A Lagrangian is hyperregular when it is regular and its Legendre map is a bijection from the
states of motion onto the phase space. -/
structure IsHyperregular (L : Lagrangian I Q) : Prop where
  /-- A hyperregular Lagrangian is regular. -/
  isRegular : L.IsRegular
  /-- The Legendre map of a hyperregular Lagrangian is a bijection. -/
  bijective_legendre : Function.Bijective L.legendre

/-- The Legendre map is a bijection when it is one on every fibre: when at every position `q` the
momentum `u ↦ ∂L/∂v(q, u)` is a bijection from the velocities onto the covectors at `q`. -/
lemma bijective_legendre_of_forall {L : Lagrangian I Q}
    (h : ∀ q : Q, Function.Bijective (β := E →L[ℝ] ℝ) fun u : E ↦
      (L.legendre (TotalSpace.mk' E q u)).2) :
    Function.Bijective L.legendre := by
  refine ⟨fun v w hvw ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨q, u⟩ := v
    obtain ⟨q', u'⟩ := w
    obtain rfl : q = q' := congrArg TotalSpace.proj hvw
    have hξ : (L.legendre (TotalSpace.mk' E q u)).2 = (L.legendre (TotalSpace.mk' E q u')).2 :=
      eq_of_heq (TotalSpace.mk.inj hvw).2
    exact congrArg (TotalSpace.mk' E q) ((h q).1 hξ)
  · obtain ⟨q, ξ⟩ := p
    obtain ⟨u, hu⟩ := (h q).2 ξ
    exact ⟨TotalSpace.mk' E q u, congrArg (TotalSpace.mk' (E →L[ℝ] ℝ) q) hu⟩

/-- Subtracting a potential energy keeps a Lagrangian hyperregular. -/
lemma IsHyperregular.sub_potential {L : Lagrangian I Q} (hL : L.IsHyperregular)
    (V : C^∞⟮I, Q; ℝ⟯) : (L - potential I V).IsHyperregular where
  isRegular := (L.isRegular_sub_potential_iff V).2 hL.isRegular
  bijective_legendre := by
    rw [legendre_sub_potential]
    exact hL.bijective_legendre

namespace IsHyperregular

variable [CompleteSpace E] [BoundarylessManifold I.tangent (TangentBundle I Q)]
  {L : Lagrangian I Q} (hL : L.IsHyperregular)

/-- The Legendre map of a hyperregular Lagrangian, as a diffeomorphism from the states of motion
onto the phase space. -/
def legendreDiffeomorph :
    TangentBundle I Q ≃ₘ⟮I.tangent, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ CotangentBundle I Q :=
  hL.isRegular.isLocalDiffeomorph_legendre.diffeomorphOfBijective hL.bijective_legendre

/-- The Legendre diffeomorphism is the Legendre map. -/
@[simp]
lemma coe_legendreDiffeomorph : ⇑hL.legendreDiffeomorph = L.legendre :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The inverse of the Legendre diffeomorphism undoes the Legendre map. -/
@[simp]
lemma legendreDiffeomorph_symm_legendre (v : TangentBundle I Q) :
    hL.legendreDiffeomorph.symm (L.legendre v) = v := by
  rw [← hL.coe_legendreDiffeomorph, Diffeomorph.symm_apply_apply]

/-!

## B. The Hamiltonian of a hyperregular Lagrangian

-/

/-- The Hamiltonian `H = E ∘ FL⁻¹` of a hyperregular Lagrangian: the energy of a state of motion,
written as a function of its momentum. -/
def hamiltonian : Hamiltonian (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) :=
  Hamiltonian.ofContMDiff (L.energy ∘ hL.legendreDiffeomorph.symm)
    (L.contMDiff_energy.comp hL.legendreDiffeomorph.symm.contMDiff)

/-- The Hamiltonian of a hyperregular Lagrangian takes the value `E(v)` at the momentum `FL(v)`. -/
@[simp]
lemma hamiltonian_legendre (v : TangentBundle I Q) :
    hL.hamiltonian (L.legendre v) = L.energy v := by
  simp [hamiltonian]

/-- The Hamiltonian of a hyperregular Lagrangian composed with the Legendre map is the energy. -/
lemma hamiltonian_comp_legendre : hL.hamiltonian ∘ L.legendre = L.energy :=
  funext hL.hamiltonian_legendre

/-!

## C. Lagrange's and Hamilton's equations

-/

/-- At a state of motion `v` of a hyperregular Lagrangian, a tangent vector `X` obeys Lagrange's
equation `ω_L(X, ·) = dE` exactly when its image under the differential of the Legendre map obeys
Hamilton's equation `ω(dFL X, ·) = dH` at `FL(v)`. -/
lemma forall_eval₂_lagrangeForm_iff (v : TangentBundle I Q) (X : TangentSpace I.tangent v) :
    (∀ w, SmoothBundleForm.eval₂ L.lagrangeForm v X w = mvfderiv I.tangent L.energy v w) ↔
      ∀ w, SmoothBundleForm.eval₂ (SymplecticManifold.form _ (CotangentBundle I Q))
        (L.legendre v) (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v X) w =
        mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) hL.hamiltonian (L.legendre v) w := by
  -- `E = H ∘ FL`, so `dE(w) = dH(dFL w)`, and `ω_L(X, w) = ω(dFL X, dFL w)`.
  have hE : ∀ w, mvfderiv I.tangent L.energy v w =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) hL.hamiltonian (L.legendre v)
        (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v w) := fun w ↦ by
    rw [← hL.hamiltonian_comp_legendre]
    exact mvfderiv_comp_apply v ((hL.hamiltonian.contMDiff _).mdifferentiableAt (by simp))
      ((L.contMDiff_legendre v).mdifferentiableAt (by simp)) w
  simp only [CotangentBundle.form_eq_symplecticForm, L.eval₂_lagrangeForm, hE]
  refine ⟨fun h w ↦ ?_, fun h w ↦ h _⟩
  -- The differential of the Legendre map is onto, so every `w` at `FL(v)` is some `dFL w'`.
  obtain ⟨w', rfl⟩ :=
    (hL.isRegular.isLocalDiffeomorph_legendre.isInvertible_mfderiv (by simp) v).surjective w
  exact h w'

/-- Lagrange's and Hamilton's equations describe the same motions: a trajectory `γ` is a motion of
a hyperregular Lagrangian `L` exactly when its momenta `t ↦ FL(γ̇ t)` form a motion of the
Hamiltonian `H = E ∘ FL⁻¹`. -/
theorem isMotion_iff {γ : Time → Q} :
    L.IsMotion γ ↔ hL.hamiltonian.IsMotion (L.legendre ∘ velocity I γ) := by
  refine forall_congr' fun t ↦ ?_
  have hFL : MDifferentiableAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre (velocity I γ t) :=
    (L.contMDiff_legendre _).mdifferentiableAt (by simp)
  -- The states of motion are the momenta carried back by the inverse Legendre diffeomorphism.
  have hγ : velocity I γ = hL.legendreDiffeomorph.symm ∘ (L.legendre ∘ velocity I γ) :=
    funext fun s ↦ (hL.legendreDiffeomorph_symm_legendre _).symm
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (L.legendre ∘ velocity I γ) t →
      MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t := fun hp ↦ by
    rw [hγ]
    exact ((hL.legendreDiffeomorph.symm.contMDiff _).mdifferentiableAt (by simp)).comp t hp
  have hX : ∀ hc : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t,
      mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (L.legendre ∘ velocity I γ) t (1 : ℝ) =
        mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre (velocity I γ t)
          (mfderiv 𝓘(ℝ, ℝ) I.tangent (velocity I γ) t (1 : ℝ)) :=
    fun hc ↦ mfderiv_comp_apply t hFL hc _
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hFL.comp t hc, ?_⟩
    rw [hX hc]
    exact (hL.forall_eval₂_lagrangeForm_iff _ _).1 h
  · rintro ⟨hp, h⟩
    refine ⟨hd hp, (hL.forall_eval₂_lagrangeForm_iff _ _).2 ?_⟩
    rw [← hX (hd hp)]
    exact h

end IsHyperregular

end Lagrangian

end ClassicalMechanics.Geometric
