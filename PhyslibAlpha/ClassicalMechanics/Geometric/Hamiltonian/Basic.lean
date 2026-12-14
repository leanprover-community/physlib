/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import PhyslibAlpha.Mathematics.Geometry.Manifold.SymplecticForm.HamiltonianVectorField
public import PhyslibAlpha.SpaceAndTime.Time.ManifoldCurves

/-!

# Hamiltonian systems

A Hamiltonian system is a smooth function, the Hamiltonian, on a phase space with a symplectic
form.

## i. Overview

The phase space of a Hamiltonian system is a manifold `M` with a symplectic form `ω`, a closed
nondegenerate two-form. `SymplecticManifold I M` carries this form. A Hamiltonian is a smooth
function `H : M → ℝ`. Its Hamiltonian vector field `X_H` is the vector field with
`ω(X_H, ·) = dH`. A phase-space trajectory `c : Time → M` is a motion of `H` when its velocity
obeys Hamilton's equation `ω(ċ, ·) = dH` at every instant. On a cotangent bundle with
`ω = dq ∧ dp` these are Hamilton's equations `q̇ = ∂H/∂p` and `ṗ = -∂H/∂q`. On a
finite-dimensional phase space this says that `c` is an integral curve of `X_H`. The Hamiltonian
is conserved along every motion.

## ii. Key results

- `SymplecticManifold` : A manifold with a symplectic form, the phase space of a Hamiltonian
  system.
- `Hamiltonian` : The Hamiltonians on a phase space.
- `Hamiltonian.vectorField` : The Hamiltonian vector field `X_H`.
- `Hamiltonian.IsMotion` : A motion of a Hamiltonian system.
- `Hamiltonian.IsMotion.apply_eq` : The Hamiltonian is conserved along a motion.
- `Hamiltonian.isMotion_iff_hasMFDerivAt_vectorField` : On a finite-dimensional phase space the
  motions are the integral curves of `X_H`.

## iii. Table of contents

- A. Symplectic manifolds
- B. Hamiltonians
- C. Motions
- D. Conservation of the Hamiltonian

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, sections 3.2 and 3.3
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  sections 5.4 and 5.5 [ref: MarsdenRatiu1999].

-/

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-!

## A. Symplectic manifolds

-/

variable (I M) in
/-- A symplectic manifold, the phase space of a Hamiltonian system: a manifold with a closed
nondegenerate two-form, its symplectic form. -/
class SymplecticManifold where
  /-- The symplectic form of the phase space. -/
  symplecticForm : SmoothTwoForm I M
  /-- The symplectic form is closed and nondegenerate. -/
  isSymplectic : symplecticForm.IsSymplectic

namespace SymplecticManifold

variable (I M) in
/-- The symplectic form `ω` of a phase space `M`. -/
abbrev form [SymplecticManifold I M] : SmoothTwoForm I M := symplecticForm

end SymplecticManifold

open SymplecticManifold

/-!

## B. Hamiltonians

-/

variable (I M) in
/-- The Hamiltonians on a phase space `M`: the smooth real functions on `M`. -/
def Hamiltonian : Type _ := C^∞⟮I, M; ℝ⟯

namespace Hamiltonian

instance : FunLike (Hamiltonian I M) M ℝ :=
  inferInstanceAs (FunLike C^∞⟮I, M; ℝ⟯ _ _)

instance : AddCommGroup (Hamiltonian I M) :=
  inferInstanceAs (AddCommGroup C^∞⟮I, M; ℝ⟯)

instance : Module ℝ (Hamiltonian I M) :=
  inferInstanceAs (Module ℝ C^∞⟮I, M; ℝ⟯)

variable (Hm : Hamiltonian I M)

omit [IsManifold I ∞ M] in
/-- A Hamiltonian is a smooth function on the phase space. -/
lemma contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ Hm :=
  ContMDiffMap.contMDiff (show C^∞⟮I, M; ℝ⟯ from Hm)

/-- The Hamiltonian made from a smooth function on the phase space. -/
def ofContMDiff (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : Hamiltonian I M := ⟨f, hf⟩

omit [IsManifold I ∞ M] in
/-- The Hamiltonian made from a smooth function takes the values of that function. -/
@[simp]
lemma ofContMDiff_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ofContMDiff f hf x = f x := rfl

variable [SymplecticManifold I M]

/-- The Hamiltonian vector field `X_H` of a Hamiltonian `H`, with `ω(X_H, ·) = dH`. -/
def vectorField (x : M) : TangentSpace I x := (form I M).hamiltonianVectorField Hm x

/-- On a finite-dimensional phase space the Hamiltonian vector field obeys `ω(X_H, ·) = dH`. -/
lemma isHamiltonianVectorField_vectorField [FiniteDimensional ℝ E] :
    (form I M).IsHamiltonianVectorField Hm Hm.vectorField :=
  isSymplectic.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _

/-- On a finite-dimensional phase space a tangent vector `X` at `x` with `ω(X, ·) = dH` is the
value of the Hamiltonian vector field at `x`. -/
lemma eq_vectorField [FiniteDimensional ℝ E] {x : M} {X : TangentSpace I x}
    (hX : ∀ w, SmoothBundleForm.eval₂ (form I M) x X w = mvfderiv I Hm x w) :
    X = Hm.vectorField x := by
  refine ((isSymplectic (I := I) (M := M)).isNondegenerate.isInvertible_flat x).injective ?_
  ext w
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, hX]
  exact (SmoothTwoForm.isHamiltonianVectorField_iff.1
    Hm.isHamiltonianVectorField_vectorField x w).symm

/-!

## C. Motions

-/

/-- A phase-space trajectory `c` is a motion of the Hamiltonian `H` when it is differentiable and
its velocity `ċ` obeys Hamilton's equation `ω(ċ, ·) = dH` at every instant. -/
def IsMotion (c : Time → M) : Prop :=
  ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I c t ∧
    ∀ w, SmoothBundleForm.eval₂ (form I M) (c t) (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)) w =
      mvfderiv I Hm (c t) w

/-- On a finite-dimensional phase space the motions of a Hamiltonian are its integral curves:
at every instant the velocity of the trajectory is the Hamiltonian vector field. -/
lemma isMotion_iff_hasMFDerivAt_vectorField [FiniteDimensional ℝ E] {c : Time → M} :
    Hm.IsMotion c ↔
      ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I c t ((1 : ℝ →L[ℝ] ℝ).smulRight (Hm.vectorField (c t))) := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ⟨(h t).mdifferentiableAt, fun w ↦ ?_⟩⟩
  · have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)) :
        ℝ →L[ℝ] TangentSpace I (c t)) = mfderiv 𝓘(ℝ, ℝ) I c t :=
      ContinuousLinearMap.ext_ring (one_smul ℝ _)
    rw [← Hm.eq_vectorField (h t).2]
    exact (congrArg (HasMFDerivAt 𝓘(ℝ, ℝ) I c t) e).mpr (h t).1.hasMFDerivAt
  · have hc : mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ) = Hm.vectorField (c t) := by
      rw [(h t).mfderiv]
      exact one_smul ℝ _
    rw [hc]
    exact SmoothTwoForm.isHamiltonianVectorField_iff.1 Hm.isHamiltonianVectorField_vectorField _ w

/-!

## D. Conservation of the Hamiltonian

-/

variable {Hm}

/-- Conservation of the Hamiltonian: the Hamiltonian takes the same value at all times along a
motion. -/
theorem IsMotion.apply_eq {c : Time → M} (h : Hm.IsMotion c) (t₁ t₂ : Time) :
    Hm (c t₁) = Hm (c t₂) := by
  refine Time.eq_of_hasMFDerivAt_zero (f := Hm ∘ c) (fun t ↦ ?_) t₁ t₂
  have hH := ((Hm.contMDiff (c t)).mdifferentiableAt (by simp)).hasMFDerivAt
  convert hH.comp t (h t).1.hasMFDerivAt using 1
  refine ContinuousLinearMap.ext_ring ?_
  -- `dH(ċ) = ω(ċ, ċ)`, which vanishes because `ω` is alternating.
  change 0 = mvfderiv I Hm (c t) (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ))
  rw [← (h t).2, ← SmoothForm.bilinFormAt_apply]
  exact (SmoothForm.isAlt_bilinFormAt (form I M) _ _).symm

end Hamiltonian

end ClassicalMechanics.Geometric
