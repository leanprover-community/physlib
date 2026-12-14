/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import PhyslibAlpha.ClassicalMechanics.Geometric.ConfigurationManifold
public import PhyslibAlpha.Mathematics.Geometry.Manifold.CotangentBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Trivialization
import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField.Basic
import PhyslibAlpha.Mathematics.ForMathlib.Topology.FiberBundle.Trivialization

/-!

# Lagrangians on a configuration manifold

A Lagrangian of a mechanical system is a smooth function on its states of motion.

## i. Overview

A Lagrangian of a mechanical system with configuration manifold `Q` is a smooth function
`L : TQ → ℝ` on the tangent bundle, the space of states of motion. Its Legendre map
`FL : TQ → T*Q` sends a velocity `v` at `q` to the momentum `FL(v)`, the derivative at `v` of `L`
restricted to the velocities at `q`. The energy of a state of motion is `E(v) = FL(v) v - L(v)`.
The fibre Hessian, the second derivative of `L` along the velocities, is the mass matrix of the
system. For the Lagrangian `½ m |v|² - V(q)` of a particle it is `m` times the identity.

`Lagrangian I Q` is the type of smooth functions on `TQ` with their additive group and real
vector space structure. The product of two Lagrangians has no physical meaning, so the ring
structure of smooth functions is not carried over.

## ii. Key results

- `Lagrangian` : The Lagrangians of a mechanical system with configuration manifold `Q`.
- `Lagrangian.legendre` : The Legendre map from velocities to momenta.
- `Lagrangian.energy` : The energy of a state of motion.
- `Lagrangian.fiberHessian` : The second derivative of a Lagrangian along the velocities.
- `Lagrangian.contMDiff_legendre` : The Legendre map is smooth.
- `Lagrangian.contMDiff_energy` : The energy is smooth.

## iii. Table of contents

- A. Lagrangians
- B. The Legendre map
- C. The energy
- D. The fibre Hessian

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.5
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  section 7.2 [ref: MarsdenRatiu1999].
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

/-!

## A. Lagrangians

-/

variable (I Q) in
/-- The Lagrangians of a mechanical system with configuration manifold `Q`: the smooth real
functions on the tangent bundle `TQ`. -/
def Lagrangian : Type _ := C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯

namespace Lagrangian

instance : FunLike (Lagrangian I Q) (TangentBundle I Q) ℝ :=
  inferInstanceAs (FunLike C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯ _ _)

instance : AddCommGroup (Lagrangian I Q) :=
  inferInstanceAs (AddCommGroup C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯)

instance : Module ℝ (Lagrangian I Q) :=
  inferInstanceAs (Module ℝ C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯)

variable (L : Lagrangian I Q)

/-- A Lagrangian is a smooth function of the state of motion. -/
lemma contMDiff : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L :=
  ContMDiffMap.contMDiff (show C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯ from L)

/-- A Lagrangian read in a tangent-bundle chart is smooth on the chart's target. -/
lemma contDiffOn_comp_extChartAt_symm (w₀ : TangentBundle I Q) :
    ContDiffOn ℝ ∞ (L ∘ (extChartAt I.tangent w₀).symm) (extChartAt I.tangent w₀).target :=
  contMDiffOn_iff_contDiffOn.1 (L.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm w₀))

/-!

## B. The Legendre map

-/

/-- The Legendre map `FL : TQ → T*Q` of a Lagrangian `L`. It sends a velocity `v` at `q` to the
momentum `FL(v)` at `q`, the derivative at `v` of `L` restricted to the velocities at `q`. -/
def legendre (v : TangentBundle I Q) : CotangentBundle I Q :=
  TotalSpace.mk' (E →L[ℝ] ℝ) v.proj (fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2)

/-- The momentum of a velocity at `q` is a covector at `q`. -/
@[simp]
lemma proj_legendre (v : TangentBundle I Q) : (L.legendre v).proj = v.proj := rfl

/-- The momentum `FL(v)` is the derivative at `v` of `L` restricted to the velocities at the
position of `v`. -/
lemma legendre_snd (v : TangentBundle I Q) :
    (L.legendre v).2 = fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2 := rfl

/-- The momentum read in a trivialization `e` of the tangent bundle is the derivative of
`u ↦ L(e⁻¹(q, u))` at the fibre coordinate of `v`. -/
lemma legendre_snd_comp_symmL {q₀ : Q} {v : TangentBundle I Q}
    (hv : v.proj ∈ (trivializationAt E (TangentSpace I) q₀).baseSet) :
    ((L.legendre v).2 ∘L (trivializationAt E (TangentSpace I) q₀).symmL ℝ v.proj :
        E →L[ℝ] ℝ) =
      fderiv ℝ (fun u : E ↦ L (TotalSpace.mk' E v.proj
        ((trivializationAt E (TangentSpace I) q₀).symmL ℝ v.proj u)))
        (trivializationAt E (TangentSpace I) q₀ v).2 := by
  set e := trivializationAt E (TangentSpace I) q₀
  set A : E ≃L[ℝ] E := e.continuousLinearEquivAt ℝ v.proj hv
  have hA : ((A.symm : E →L[ℝ] E) : E → E) = e.symmL ℝ v.proj :=
    e.symm_continuousLinearEquivAt_eq hv
  have hfun : (fun u : E ↦ L (TotalSpace.mk' E v.proj (e.symmL ℝ v.proj u))) =
      (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) ∘ A.symm := by
    funext u
    simp [← hA]
  have hv2 : A.symm (e v).2 = v.2 := e.symm_proj_apply v hv
  rw [hfun, A.symm.comp_right_fderiv, hv2]
  ext u
  exact congrArg (fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2)
    (congrFun hA u).symm

/-- The Legendre map is smooth: in bundle coordinates it is the derivative of `L` along the
velocities. -/
lemma contMDiff_legendre : ContMDiff I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ L.legendre := by
  intro v₀
  set e := trivializationAt E (TangentSpace I) v₀.proj
  have hbase := TotalSpace.eventually_proj_mem_baseSet_trivializationAt v₀
  have hg := TotalSpace.contMDiffAt_trivializationAt_snd (IB := I) (n := ∞) v₀
  have hk : ContMDiffAt (I.tangent.prod 𝓘(ℝ, E)) I.tangent ∞
      (fun p : TangentBundle I Q × E ↦ TotalSpace.mk' E p.1.proj (e.symmL ℝ p.1.proj p.2))
      (v₀, (e v₀).2) := by
    have hproj : ContMDiffAt (I.tangent.prod 𝓘(ℝ, E)) I ∞
        (fun p : TangentBundle I Q × E ↦ p.1.proj) (v₀, (e v₀).2) :=
      (contMDiffAt_proj (TangentSpace I)).comp (v₀, (e v₀).2)
        (contMDiffAt_fst (I := I.tangent) (J := 𝓘(ℝ, E)))
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨hproj, contMDiffAt_snd.congr_of_eventuallyEq ?_⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds hbase] with p hp
    rw [Trivialization.symmL_apply _ hp, Trivialization.apply_mk_symm _ hp]
  have hd := ContMDiffAt.mfderiv (fun v u ↦ L (TotalSpace.mk' E v.proj (e.symmL ℝ v.proj u)))
    (fun v ↦ (e v).2) ((L.contMDiff _).comp _ hk) hg (by simp)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_proj (TangentSpace I), hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hbase] with v hv
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  simp +unfoldPartialApp only [inTangentCoordinates, mfderiv_eq_fderiv]
  -- Tangent coordinates on a model space are trivial. The coordinate lemma is stated for linear
  -- maps between model spaces, so it applies to these tangent-space maps only up to unfolding
  -- `TangentSpace`, which `trans` performs by unification.
  refine Eq.trans ?_
    (inCoordinates_tangent_bundle_core_model_space (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) ..).symm
  ext u
  exact DFunLike.congr_fun (L.legendre_snd_comp_symmL hv) u

/-!

## C. The energy

-/

/-- The energy `E(v) = FL(v) v - L(v)` of a state of motion `v`. -/
def energy (v : TangentBundle I Q) : ℝ := (L.legendre v).2 v.2 - L v

/-- The energy is the momentum paired with the velocity, minus the Lagrangian. -/
lemma energy_apply (v : TangentBundle I Q) : L.energy v = (L.legendre v).2 v.2 - L v := rfl

/-- The energy is a smooth function of the state of motion. -/
lemma contMDiff_energy : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L.energy := by
  -- Apply the covector `FL(v)` to `v` as sections of bundles over `TQ`, then read off the scalar.
  have h := ContMDiff.clm_bundle_apply (E₂ := Trivial Q ℝ) (v := fun v : TangentBundle I Q ↦ v.2)
    L.contMDiff_legendre contMDiff_id
  exact fun v ↦ (contMDiffAt_totalSpace_iff.1 (h v)).2.sub (L.contMDiff v)

/-!

## D. The fibre Hessian

-/

/-- The fibre Hessian of `L` at a velocity `v` at `q`, the mass matrix of the system: the second
derivative at `v` of `L` restricted to the velocities at `q`. It is a bilinear form on the tangent
space at `q`. -/
def fiberHessian (v : TangentBundle I Q) :
    TangentSpace I v.proj →L[ℝ] TangentSpace I v.proj →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w))) v.2

/-- The fibre Hessian is the second derivative of the Lagrangian along the velocities. -/
lemma fiberHessian_eq_fderiv_fderiv (v : TangentBundle I Q) :
    L.fiberHessian v = fderiv ℝ (fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w))) v.2 := rfl

/-- The fibre Hessian is the derivative of the momentum along the velocities. -/
lemma fiberHessian_eq_fderiv_legendre (v : TangentBundle I Q) :
    L.fiberHessian v =
      fderiv ℝ (fun w : E ↦ ((L.legendre (TotalSpace.mk' E v.proj w)).2 : E →L[ℝ] ℝ)) v.2 := rfl

/-- The fibre Hessian is symmetric, by symmetry of second derivatives. -/
lemma fiberHessian_apply_comm (v : TangentBundle I Q) (u w : TangentSpace I v.proj) :
    L.fiberHessian v u w = L.fiberHessian v w u :=
  (contMDiff_iff_contDiff.1
    (L.contMDiff.comp (contMDiff_tangentBundle_mk_constBase contMDiff_id v.proj))
    ).contDiffAt.isSymmSndFDerivAt (by simp) u w

end Lagrangian

end ClassicalMechanics.Geometric
