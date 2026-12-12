/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ClassicalMechanics.Geometric.Lagrangian.LagrangeForm
public import PhyslibAlpha.Mathematics.Geometry.Manifold.SymplecticForm.HamiltonianVectorField
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.LocalDiffeomorph
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Submersion
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField.Basic
import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.Invertible

/-!

# Regular Lagrangians

A Lagrangian is regular when its mass matrix is invertible at every state of motion.

## i. Overview

A Lagrangian `L` is regular when its fibre Hessian `∂²L/∂v∂v` is invertible at every state of
motion. Equivalently its Legendre map `FL : TQ → T*Q` is a local diffeomorphism, and then the
Lagrange two-form `ω_L = FL*ω` is symplectic. The Lagrangian vector field `X_E` on `TQ` is the
Hamiltonian vector field of the energy for `ω_L`, `ω_L(X_E, ·) = dE`. For a regular Lagrangian it
is second order: the position part of `X_E` at a state of motion `v` is the velocity `v` itself.

## ii. Key results

- `Lagrangian.IsRegular` : A Lagrangian whose fibre Hessian is everywhere invertible.
- `Lagrangian.isLocalDiffeomorph_legendre_iff` : The Legendre map is a local diffeomorphism
  exactly for regular Lagrangians.
- `Lagrangian.IsRegular.isSymplectic_lagrangeForm` : The Lagrange two-form of a regular Lagrangian
  is symplectic.
- `Lagrangian.IsLagrangianVectorField` : A vector field obeying Lagrange's equation
  `ω_L(X, ·) = dE`.
- `Lagrangian.vectorField` : The Lagrangian vector field `X_E`.
- `Lagrangian.IsRegular.mfderiv_proj_vectorField` : `X_E` is second order.

## iii. Table of contents

- A. The differential of the Legendre map
- B. Regular Lagrangians
- C. The Lagrangian vector field

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, sections 3.5 and 3.6
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  sections 7.2 and 7.3 [ref: MarsdenRatiu1999].
- The proofs are adapted from the Tau Ceti library, `TauCeti.Geometry.Symplectic.Cotangent.Bundle`.

-/

@[expose] public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

variable? {Q : Type*} [ConfigurationManifold I Q] =>
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

namespace Lagrangian

variable (L : Lagrangian I Q)

/-!

## A. The differential of the Legendre map

-/

/-- The Legendre map keeps the position, so in bundle charts its differential keeps the position
coordinate. -/
lemma fst_comp_mfderiv_legendre (v : TangentBundle I Q) :
    ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ) ∘L
        mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v =
      ContinuousLinearMap.fst ℝ E E := by
  have hcomp := mfderiv_comp v
    ((contMDiff_proj (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) _).mdifferentiableAt one_ne_zero)
    ((L.contMDiff_legendre v).mdifferentiableAt (by simp))
  have hπ : π (E →L[ℝ] ℝ) (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ) ∘ L.legendre =
      π E (TangentSpace I) :=
    funext L.proj_legendre
  rw [hπ, Bundle.mfderiv_proj, Bundle.mfderiv_proj] at hcomp
  exact hcomp.symm

/-- In bundle charts, the differential of the Legendre map at `v` sends the vertical vector with
fibre coordinate `w` to the vertical covector with fibre coordinate `∂²L/∂v∂v (w)`. It is stated
for the differential `T` read as a map between the model spaces of the charts. -/
lemma mfderiv_legendre_vertical (v : TangentBundle I Q) {T : E × E →L[ℝ] E × (E →L[ℝ] ℝ)}
    (hT : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v = T)
    (w : TangentSpace I v.proj) :
    T (0, (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj w) =
      (0, (trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) v.proj
        ).continuousLinearMapAt ℝ v.proj (L.fiberHessian v w)) := by
  -- The line through `v` among the velocities at `v.proj`, in the direction `w`.
  let γ : ℝ → TangentBundle I Q := fun r ↦ TotalSpace.mk' E v.proj (v.2 + r • w)
  have hγ : HasMFDerivAt 𝓘(ℝ) I.tangent γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight
      ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj w)) :=
    Manifold.hasMFDerivAt_totalSpaceMk_add_smul (F := E) (V := TangentSpace I) v.proj v.2 w
  have hγ0 : γ 0 = v := by simp [γ]
  -- The velocities at `v.proj` form `E` by definition: `a₀` and `b` are `v.2` and `w` read as
  -- vectors of `E`, so that `HasFDerivAt.hasLineDerivAt` on `E` applies to them.
  let a₀ : E := v.2
  let b : E := w
  -- Along the velocities at `v.proj` the Legendre map is the derivative `D` of the Lagrangian,
  -- whose own derivative at `v` is the fibre Hessian `Hs`, read on `E`.
  let D : E → E →L[ℝ] ℝ := fderiv ℝ (fun u : E ↦ L (TotalSpace.mk' E v.proj u))
  let Hs : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ D a₀
  have hD : HasFDerivAt D Hs a₀ :=
    (((contMDiff_iff_contDiff.1
      (L.contMDiff.comp (contMDiff_tangentBundle_mk_constBase contMDiff_id v.proj))
      ).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero _).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ ↦ D (a₀ + r • b)) (Hs b) 0 := hD.hasLineDerivAt b
  have hcurve : L.legendre ∘ γ =
      fun r : ℝ ↦ TotalSpace.mk' (E →L[ℝ] ℝ) v.proj (D (a₀ + r • b)) := rfl
  have hFLγ : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (L.legendre ∘ γ) 0
      ((ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (Hs b))) := by
    rw [hcurve]
    exact CotangentBundle.hasMFDerivAt_mk (I := I) v.proj hline.hasFDerivAt.hasMFDerivAt
  have hTγ : HasMFDerivAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre (γ 0) T := by
    rw [hγ0, ← hT]
    exact ((L.contMDiff_legendre v).mdifferentiableAt (by simp)).hasMFDerivAt
  -- Both `T` composed with the velocity of the line and the velocity of the curve of covectors
  -- are the derivative of `FL ∘ γ` at `0`.
  have hEq : T.comp ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj w)) =
      (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (Hs b)) :=
    (hTγ.comp 0 hγ).mfderiv.symm.trans hFLγ.mfderiv
  have h := DFunLike.congr_fun hEq 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.toSpanSingleton_apply] at h
  rw [CotangentBundle.continuousLinearMapAt_trivializationAt_self, fiberHessian_eq_fderiv_fderiv]
  exact h

/-- The derivative of the energy along the vertical vector at `v` with fibre direction `u` is
`∂²L/∂v∂v (u, v)`. -/
lemma mvfderiv_energy_vertical (v : TangentBundle I Q) (u : TangentSpace I v.proj) :
    mvfderiv I.tangent L.energy v
      ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj u) =
      L.fiberHessian v u v.2 := by
  obtain ⟨x, a⟩ := v
  -- Along the velocities at `x`, `E(w) = D(w)(w) - f(w)` for `f = L|_{T_x Q}` and `D = df`.
  have hγ := Manifold.hasMFDerivAt_totalSpaceMk_add_smul (F := E)
    (V := TangentSpace I) (IB := I) x a u
  let f : E → ℝ := fun w ↦ L (TotalSpace.mk' E x w)
  have hf : ContDiff ℝ ∞ f :=
    contMDiff_iff_contDiff.1
      (L.contMDiff.comp (contMDiff_tangentBundle_mk_constBase contMDiff_id x))
  let b : E := u
  let a₀ : E := a
  let D : E → E →L[ℝ] ℝ := fderiv ℝ f
  have hHess : L.fiberHessian ⟨x, a⟩ = fderiv ℝ D a₀ := L.fiberHessian_eq_fderiv_fderiv _
  have hD : HasFDerivAt D (fderiv ℝ D a₀) a₀ :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero _).hasFDerivAt
  have hc : HasDerivAt (fun r : ℝ ↦ a₀ + r • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (a₀ : E)
  have hD' : HasDerivAt (fun r : ℝ ↦ D (a₀ + r • b)) (fderiv ℝ D a₀ b) 0 :=
    hD.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hf' : HasDerivAt (fun r : ℝ ↦ f (a₀ + r • b)) (D a₀ b) 0 :=
    ((hf.differentiable (by simp)) a₀).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
  have hE : HasDerivAt (fun r : ℝ ↦ L.energy (TotalSpace.mk' E x (a + r • u)))
      (fderiv ℝ D a₀ b a₀) 0 := by
    have h := (hD'.clm_apply hc).sub hf'
    simp only [zero_smul, add_zero, add_sub_cancel_right] at h
    convert h using 1
    funext r
    rw [energy_apply, legendre_snd]
    simp only [f, D, a₀, b, Pi.sub_apply]
    -- The two sides differ only in reading the velocities at `x` as `E`.
    rfl
  have hEd := Manifold.hasDerivAt_comp_curve (g := L.energy)
    ((L.contMDiff_energy _).mdifferentiableAt (by simp)) hγ
  have h := hEd.unique hE
  have h0 : (TotalSpace.mk' E x (a + (0 : ℝ) • u) : TangentBundle I Q) = ⟨x, a⟩ := by simp
  rw [h0] at h
  rw [hHess]
  exact h

/-- A tangent vector `X` of `TQ` at a state of motion `v` with `ω_L(X, ·) = dE` moves the position
with the velocity `v`, `dπ X = v`, if the fibre Hessian at `v` is injective. -/
lemma mfderiv_proj_eq_snd_of_eval₂_lagrangeForm {v : TangentBundle I Q}
    (hv : Function.Injective (L.fiberHessian v)) {X : TangentSpace I.tangent v}
    (hX : ∀ w, SmoothBundleForm.eval₂ L.lagrangeForm v X w = mvfderiv I.tangent L.energy v w) :
    mfderiv I.tangent I (π E (TangentSpace I)) v X = v.2 := by
  -- Pair `X` with the vertical vector of direction `u`: both sides of `ω_L(X, ·) = dE` give the
  -- fibre Hessian applied to `u`, on `dπ X` and on `v` respectively.
  have key : ∀ u : TangentSpace I v.proj,
      L.fiberHessian v u (mfderiv I.tangent I (π E (TangentSpace I)) v X) =
        L.fiberHessian v u v.2 := by
    intro u
    let Y : TangentSpace I.tangent v :=
      ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj u)
    have hY : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v Y =
        ((0 : E), (trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) v.proj
          ).continuousLinearMapAt ℝ v.proj (L.fiberHessian v u)) :=
      L.mfderiv_legendre_vertical v rfl u
    have hX1 : (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v X).1 = X.1 :=
      DFunLike.congr_fun (L.fst_comp_mfderiv_legendre v) X
    have hω : ∀ a b : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (L.legendre v),
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) (L.legendre v) a b =
          b.2 a.1 - a.2 b.1 := fun a b ↦
      (CotangentBundle.eval₂_symplecticForm _ a b).trans
        (strongDualCotangentSymplecticForm_apply a b)
    have h := hX Y
    rw [L.mvfderiv_energy_vertical v u, ← L.mpullback_legendre_symplecticForm,
      SmoothForm.eval₂_mpullback L.legendre L.contMDiff_legendre, hω, hY,
      CotangentBundle.continuousLinearMapAt_trivializationAt_self, hX1] at h
    simp only [map_zero, sub_zero] at h
    rw [Bundle.mfderiv_proj]
    exact h
  -- The fibre Hessian is symmetric, so `Hess (dπ X) = Hess v`, and it is injective.
  refine hv (ContinuousLinearMap.ext fun u ↦ ?_)
  rw [L.fiberHessian_apply_comm, key, L.fiberHessian_apply_comm]

/-- In bundle charts the differential of the Legendre map keeps the position coordinate and acts
on velocity coordinates by the fibre Hessian. It is therefore invertible exactly where the fibre
Hessian is. -/
lemma isInvertible_mfderiv_legendre_iff (v : TangentBundle I Q) :
    (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v).IsInvertible ↔
      (L.fiberHessian v).IsInvertible := by
  obtain ⟨T, hT⟩ : ∃ T : E × E →L[ℝ] E × (E →L[ℝ] ℝ),
      mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) L.legendre v = T := ⟨_, rfl⟩
  set eT := trivializationAt E (TangentSpace I) v.proj
  set eC := trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) v.proj
  have hxT : v.proj ∈ eT.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hxC : v.proj ∈ eC.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let A : E ≃L[ℝ] E := eT.continuousLinearEquivAt ℝ v.proj hxT
  let B : (E →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) := eC.continuousLinearEquivAt ℝ v.proj hxC
  let Hs : E →L[ℝ] E →L[ℝ] ℝ := L.fiberHessian v
  have hfst : ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ) ∘L T = ContinuousLinearMap.fst ℝ E E :=
    hT ▸ L.fst_comp_mfderiv_legendre v
  -- The diagonal block of `T` is the fibre Hessian, read in the trivializations over `v.proj`.
  have hblock : ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ) ∘L T ∘L ContinuousLinearMap.inr ℝ E E =
      (B : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) ∘L Hs ∘L (A.symm : E →L[ℝ] E) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hA : A (A.symm w) = eT.continuousLinearMapAt ℝ v.proj (A.symm w) :=
      congrFun (eT.coe_continuousLinearEquivAt_eq hxT) _
    have hB : B (Hs (A.symm w)) = eC.continuousLinearMapAt ℝ v.proj (Hs (A.symm w)) :=
      congrFun (eC.coe_continuousLinearEquivAt_eq hxC) _
    have h := L.mfderiv_legendre_vertical v hT (A.symm w)
    rw [← hA, A.apply_symm_apply] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, h, hB]
    rfl
  rw [hT]
  refine (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq hfst).trans ?_
  rw [hblock, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]
  exact Iff.rfl

/-!

## B. Regular Lagrangians

-/

/-- A Lagrangian is regular when its fibre Hessian, the mass matrix, is invertible at every state
of motion. -/
def IsRegular : Prop := ∀ v : TangentBundle I Q, (L.fiberHessian v).IsInvertible

variable {L}

/-- A Lagrangian is regular exactly when its fibre Hessian is invertible at every state of
motion. -/
lemma isRegular_iff : L.IsRegular ↔ ∀ v : TangentBundle I Q, (L.fiberHessian v).IsInvertible :=
  Iff.rfl

variable (L) [CompleteSpace E] [BoundarylessManifold I.tangent (TangentBundle I Q)]

/-- The Legendre map is a local diffeomorphism exactly when the Lagrangian is regular. -/
lemma isLocalDiffeomorph_legendre_iff :
    IsLocalDiffeomorph I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ L.legendre ↔ L.IsRegular := by
  refine forall_congr' fun v ↦ ?_
  rw [← L.isInvertible_mfderiv_legendre_iff v]
  exact isLocalDiffeomorphAt_iff_exists_mfderiv_eq L.contMDiff_legendre.contMDiffOn
    isOpen_univ (mem_univ v) BoundarylessManifold.isInteriorPoint (by simp)

variable {L}

/-- The Legendre map of a regular Lagrangian is a local diffeomorphism. -/
lemma IsRegular.isLocalDiffeomorph_legendre (hL : L.IsRegular) :
    IsLocalDiffeomorph I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ L.legendre :=
  (L.isLocalDiffeomorph_legendre_iff).2 hL

/-- The Lagrange two-form of a regular Lagrangian is symplectic: the Legendre map is a local
diffeomorphism, so it pulls the canonical symplectic form of `T*Q` back to a symplectic form. -/
lemma IsRegular.isSymplectic_lagrangeForm (hL : L.IsRegular) : L.lagrangeForm.IsSymplectic := by
  have hω := CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)
  rw [← L.mpullback_legendre_symplecticForm]
  exact ⟨hω.isClosed.mpullback _ _,
    hω.isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph
      hL.isLocalDiffeomorph_legendre⟩

/-!

## C. The Lagrangian vector field

-/

variable (L) in
/-- The Lagrangian vector field `X_E` on the states of motion: the Hamiltonian vector field of the
energy for the Lagrange two-form, `ω_L(X_E, ·) = dE`. -/
def vectorField (v : TangentBundle I Q) : TangentSpace I.tangent v :=
  L.lagrangeForm.hamiltonianVectorField L.energy v

variable (L) in
/-- A vector field `X` on the states of motion is a Lagrangian vector field of `L` when it obeys
Lagrange's equation `ω_L(X, ·) = dE`. -/
def IsLagrangianVectorField (X : (v : TangentBundle I Q) → TangentSpace I.tangent v) : Prop :=
  L.lagrangeForm.IsHamiltonianVectorField L.energy X

/-- The Lagrangian vector field of a regular Lagrangian on a finite-dimensional configuration
manifold obeys Lagrange's equation `ω_L(X_E, ·) = dE`. -/
lemma IsRegular.isLagrangianVectorField_vectorField [FiniteDimensional ℝ E] (hL : L.IsRegular) :
    L.IsLagrangianVectorField L.vectorField :=
  hL.isSymplectic_lagrangeForm.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _

/-- For a regular Lagrangian on a finite-dimensional configuration manifold, a tangent vector `X`
at `v` with `ω_L(X, ·) = dE` is the value of the Lagrangian vector field at `v`. -/
lemma IsRegular.eq_vectorField [FiniteDimensional ℝ E] (hL : L.IsRegular) {v : TangentBundle I Q}
    {X : TangentSpace I.tangent v}
    (hX : ∀ w, SmoothBundleForm.eval₂ L.lagrangeForm v X w = mvfderiv I.tangent L.energy v w) :
    X = L.vectorField v := by
  refine (hL.isSymplectic_lagrangeForm.isNondegenerate.isInvertible_flat v).injective ?_
  ext w
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, hX]
  exact
    (SmoothTwoForm.isHamiltonianVectorField_iff.1 hL.isLagrangianVectorField_vectorField v w).symm

/-- The Lagrangian vector field of a regular Lagrangian is second order: at a state of motion `v`
it moves the position with the velocity `v`. -/
lemma IsRegular.mfderiv_proj_vectorField [FiniteDimensional ℝ E] (hL : L.IsRegular)
    (v : TangentBundle I Q) :
    mfderiv I.tangent I (π E (TangentSpace I)) v (L.vectorField v) = v.2 :=
  L.mfderiv_proj_eq_snd_of_eval₂_lagrangeForm (hL v).injective
    (SmoothTwoForm.isHamiltonianVectorField_iff.1 hL.isLagrangianVectorField_vectorField v)

end Lagrangian

end ClassicalMechanics.Geometric
