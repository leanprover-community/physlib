/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalBundle.Connection
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalBundle.GaugeTransform

/-!
# Gauge action of smooth gauge transformations on principal connections

The subgroup of smooth gauge transformations of a smooth principal `G`-bundle, its left action on
principal connections by inverse pullback, and the active gauge transformation law
`A ↦ Ad_U A - U^* θ_R` on local gauge potentials.

## i. Overview

A topological gauge transformation `f : GaugeTheory.GaugeTransform G P` of a smooth principal
`G`-bundle `P → B` acts on the charted total space `TauCeti.ManifoldTotalSpace G P` via
`PrincipalConnection.toManifoldMap f := homeomorph ∘ f ∘ homeomorph.symm`. It is smooth when this
map is `C^∞`. Because the division map of a smooth principal bundle is smooth
(`ContMDiff.division`), `f.toEquivariantMap` and `f⁻¹` are automatically `C^∞`, so smooth gauge
transformations form a subgroup `PrincipalConnection.smoothGaugeTransforms IB IG G P` of
`GaugeTheory.GaugeTransform G P` acting by diffeomorphisms on `ManifoldTotalSpace G P`.

Smooth gauge transformations act on the left on `PrincipalConnection IB IG G P` by inverse
pullback: `f • c = (f⁻¹)^* c`. Along any smooth section `σ : B → ManifoldTotalSpace G P`, writing
`U b := f.1.toEquivariantMap (homeomorph.symm (σ b))` for the group-valued representative of `f`
in the gauge `σ`, the local gauge potential transforms by `A ↦ Ad_U A - U^* θ_R`, where `θ_R` is
the right Maurer–Cartan form (`PrincipalConnection.pullbackPotential_smul_gauge`).

## ii. Key results

- `PrincipalConnection.smoothGaugeTransforms` : the subgroup of `C^∞` gauge transformations in
  `GaugeTheory.GaugeTransform G P`.
- `PrincipalConnection.toDiffeomorph` : every smooth gauge transformation is a diffeomorphism of
  `TauCeti.ManifoldTotalSpace G P`.
- `PrincipalConnection.instMulActionSmoothGaugeTransforms` : left action of smooth gauge
  transformations on principal connections by inverse pullback.
- `PrincipalConnection.pullbackPotential_smul_gauge` : active gauge transformation law
  `A ↦ Ad_U A - U^* θ_R` along any smooth section `σ`.

## iii. Table of contents

- A. The subgroup of smooth gauge transformations
- B. Gauge action on principal connections and local potentials

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle GaugeTheory GroupLieAlgebra MulOpposite TauCeti
open scoped ContDiff Manifold RightActions

namespace PrincipalConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [IsTopologicalGroup G]
  [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-!
## A. The subgroup of smooth gauge transformations
-/

/-- The action of a gauge transformation `f : GaugeTransform G P` on `ManifoldTotalSpace G P`. -/
def toManifoldMap (f : GaugeTransform G P) (x : ManifoldTotalSpace G P) :
    ManifoldTotalSpace G P :=
  ManifoldTotalSpace.homeomorph G P (f ((ManifoldTotalSpace.homeomorph G P).symm x))

omit [IsTopologicalGroup G] in
lemma toManifoldMap_op_smul (f : GaugeTransform G P) (x : ManifoldTotalSpace G P) (g : G) :
    toManifoldMap f (x <• g) = toManifoldMap f x <• g := by
  obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  change ManifoldTotalSpace.homeomorph G P
      (f ((ManifoldTotalSpace.homeomorph G P).symm (op g • ManifoldTotalSpace.homeomorph G P z))) =
    op g • ManifoldTotalSpace.homeomorph G P
      (f ((ManifoldTotalSpace.homeomorph G P).symm (ManifoldTotalSpace.homeomorph G P z)))
  rw [ManifoldTotalSpace.smul_homeomorph, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply, ManifoldTotalSpace.smul_homeomorph]
  exact congrArg (ManifoldTotalSpace.homeomorph G P) (f.map_op_smul z g)

lemma toManifoldMap_one : toManifoldMap (1 : GaugeTransform G P) = id := by
  funext x
  simp [toManifoldMap]

lemma toManifoldMap_mul (f₁ f₂ : GaugeTransform G P) :
    toManifoldMap (f₁ * f₂) = toManifoldMap f₁ ∘ toManifoldMap f₂ := by
  funext x
  simp [toManifoldMap]

omit [IsTopologicalGroup G] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The adjoint-equivariant map associated to a smooth gauge transformation is smooth on
`ManifoldTotalSpace G P`. -/
lemma contMDiff_toEquivariantMap {f : GaugeTransform G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ (toManifoldMap f)) :
    ContMDiff (IB.prod IG) IG ∞
      (fun x : ManifoldTotalSpace G P =>
        f.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm x)) := by
  refine ContMDiff.division
    (f := fun x : ManifoldTotalSpace G P => ((ManifoldTotalSpace.homeomorph G P).symm x).proj)
    (p := fun x => ((ManifoldTotalSpace.homeomorph G P).symm x).snd)
    (q := fun x => f.fiberMap ((ManifoldTotalSpace.homeomorph G P).symm x).proj
      ((ManifoldTotalSpace.homeomorph G P).symm x).snd)
    (contMDiff_id.congr fun x => by simp [TotalSpace.eta]) ?_
  refine hf.congr fun x => ?_
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  simp only [toManifoldMap]
  rw [Homeomorph.symm_apply_apply]
  exact congrArg (ManifoldTotalSpace.homeomorph G P) (f.mk_fiberMap b p)

variable (IB IG G P) in
/-- The subgroup of smooth gauge transformations of a smooth principal `G`-bundle `P → B`:
topological gauge transformations whose action on `ManifoldTotalSpace G P` is `C^∞`. -/
noncomputable def smoothGaugeTransforms : Subgroup (GaugeTransform G P) where
  carrier := {f | ContMDiff (IB.prod IG) (IB.prod IG) ∞ (toManifoldMap f)}
  one_mem' := by
    rw [Set.mem_ofPred_eq, toManifoldMap_one]
    exact contMDiff_id
  mul_mem' hf₁ hf₂ := by
    rw [Set.mem_ofPred_eq, toManifoldMap_mul]
    exact hf₁.comp hf₂
  inv_mem' {f} hf := by
    have hinv : toManifoldMap f⁻¹ =
        fun x => x <• (f.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm x))⁻¹ := by
      funext x
      obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
      change ManifoldTotalSpace.homeomorph G P
          (f⁻¹ ((ManifoldTotalSpace.homeomorph G P).symm (ManifoldTotalSpace.homeomorph G P z))) =
        op (f.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm
          (ManifoldTotalSpace.homeomorph G P z)))⁻¹ • ManifoldTotalSpace.homeomorph G P z
      rw [Homeomorph.symm_apply_apply, ManifoldTotalSpace.smul_homeomorph,
        GaugeTransform.inv_apply]
      rfl
    rw [Set.mem_ofPred_eq, hinv]
    exact (PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞) (P := P)).comp
      (contMDiff_id.prodMk (contMDiff_toEquivariantMap (IB := IB) (IG := IG) hf).inv)

/-- Every smooth gauge transformation is a diffeomorphism of `ManifoldTotalSpace G P`. -/
noncomputable def toDiffeomorph (f : smoothGaugeTransforms IB IG G P) :
    Diffeomorph (IB.prod IG) (IB.prod IG) (ManifoldTotalSpace G P) (ManifoldTotalSpace G P) ∞ where
  toFun := toManifoldMap f.1
  invFun := toManifoldMap f⁻¹.1
  left_inv x := by
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    simp only [toManifoldMap, Homeomorph.symm_apply_apply, Subgroup.coe_inv]
    exact congrArg (ManifoldTotalSpace.homeomorph G P) (f.1.inv_apply_self z)
  right_inv x := by
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    simp only [toManifoldMap, Homeomorph.symm_apply_apply, Subgroup.coe_inv]
    exact congrArg (ManifoldTotalSpace.homeomorph G P) (f.1.apply_inv_self z)
  contMDiff_toFun := f.2
  contMDiff_invFun := f⁻¹.2

/-!
## B. Gauge action on principal connections and local potentials
-/

/-- Smooth gauge transformations act on principal connections on the left by inverse pullback:
`f • c = (f⁻¹)^* c`. -/
noncomputable instance instSMulSmoothGaugeTransforms :
    SMul (smoothGaugeTransforms IB IG G P) (PrincipalConnection IB IG G P) where
  smul f c := c.pullback (toManifoldMap f⁻¹.1) f⁻¹.2 (toManifoldMap_op_smul f⁻¹.1)

@[simp]
lemma smul_form_apply (f : smoothGaugeTransforms IB IG G P)
    (c : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    (f • c).form p v =
      c.form (toManifoldMap f⁻¹.1 p)
        (mfderiv (IB.prod IG) (IB.prod IG) (toManifoldMap f⁻¹.1) p v) := rfl

/-- Evaluating the transformed connection `f • c` on the pushforward velocity `df_p(v)` recovers
`c_p(v)`. -/
lemma smul_form_mfderiv (f : smoothGaugeTransforms IB IG G P)
    (c : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    (f • c).form (toManifoldMap f.1 p)
        (mfderiv (IB.prod IG) (IB.prod IG) (toManifoldMap f.1) p v) =
      c.form p v := by
  rw [smul_form_apply]
  have hf := f.2.contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
  have hfinv := f⁻¹.2.contMDiffAt (x := toManifoldMap f.1 p) |>.mdifferentiableAt (by simp)
  have hcomp_eq : toManifoldMap f⁻¹.1 ∘ toManifoldMap f.1 = id := by
    funext x
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    simp [toManifoldMap, f.1.inv_apply_self]
  have huniq := ((hfinv.hasMFDerivAt.comp p hf.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans
    (hasMFDerivAt_id (I := IB.prod IG) p).mfderiv
  have huniqV := congrArg (fun L => L v) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe] at huniqV
  have hfp : toManifoldMap f⁻¹.1 (toManifoldMap f.1 p) = p := congrFun hcomp_eq p
  generalize mfderiv (IB.prod IG) (IB.prod IG) (toManifoldMap f⁻¹.1) (toManifoldMap f.1 p)
    (mfderiv (IB.prod IG) (IB.prod IG) (toManifoldMap f.1) p v) = w at huniqV ⊢
  revert w huniqV
  generalize toManifoldMap f⁻¹.1 (toManifoldMap f.1 p) = q at hfp ⊢
  subst hfp
  intro w huniqV
  exact congrArg (c.form q) huniqV

/-- The inverse-pullback action of smooth gauge transformations on principal connections is a
group action. -/
noncomputable instance instMulActionSmoothGaugeTransforms :
    MulAction (smoothGaugeTransforms IB IG G P) (PrincipalConnection IB IG G P) where
  one_smul c := by
    ext p v
    rw [smul_form_apply, inv_one, Subgroup.coe_one, toManifoldMap_one, id_eq, mfderiv_id,
      ContinuousLinearMap.id_apply]
  mul_smul f₁ f₂ c := by
    ext p v
    rw [smul_form_apply, smul_form_apply, smul_form_apply, mul_inv_rev, Subgroup.coe_mul,
      toManifoldMap_mul]
    have hf₁ := f₁⁻¹.2.contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
    have hf₂ := f₂⁻¹.2.contMDiffAt (x := toManifoldMap f₁⁻¹.1 p) |>.mdifferentiableAt (by simp)
    exact congrArg (c.form (toManifoldMap f₂⁻¹.1 (toManifoldMap f₁⁻¹.1 p)))
      (mfderiv_comp_apply p hf₂ hf₁ v)

/-- **Active gauge transformation law for local gauge potentials:** under the inverse-pullback
action of a smooth gauge transformation `f`, the pullback potential along a smooth section `σ`
transforms by `A ↦ Ad_U A - U^* θ_R`, where `U b = f.1.toEquivariantMap (homeomorph.symm (σ b))`
and `θ_R` is the right Maurer–Cartan form. -/
lemma pullbackPotential_smul_gauge (f : smoothGaugeTransforms IB IG G P)
    (c : PrincipalConnection IB IG G P) {σ : B → ManifoldTotalSpace G P}
    (hσ : ContMDiff IB (IB.prod IG) ∞ σ) (b : B) (v : TangentSpace IB b) :
    (f • c).pullbackPotential σ b v =
      adjoint IG (f.1.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm (σ b)))
          (c.pullbackPotential σ b v) -
        rightMaurerCartan IG
          (f.1.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm (σ b)))
          (mfderiv IB IG (fun x =>
            f.1.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm (σ x))) b v) := by
  let U : B → G := fun x => f.1.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm (σ x))
  have hU : ContMDiff IB IG ∞ U := (contMDiff_toEquivariantMap (IB := IB) (IG := IG) f.2).comp hσ
  have hfinv_σ : toManifoldMap f⁻¹.1 ∘ σ = fun x => σ x <• (U x)⁻¹ := by
    funext x
    obtain ⟨z, hz⟩ := (ManifoldTotalSpace.homeomorph G P).surjective (σ x)
    simp only [Function.comp_apply, U, ← hz, toManifoldMap, Homeomorph.symm_apply_apply,
      Subgroup.coe_inv, ManifoldTotalSpace.smul_homeomorph, GaugeTransform.inv_apply]
    rfl
  have hstep : (f • c).pullbackPotential σ b v =
      c.pullbackPotential (fun x => σ x <• (U x)⁻¹) b v := by
    rw [pullbackPotential_apply, smul_form_apply, pullbackPotential_apply]
    have hfinv_at := f⁻¹.2.contMDiffAt (x := σ b) |>.mdifferentiableAt (by simp)
    have hσ_at := hσ.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
    rw [← mfderiv_comp_apply b hfinv_at hσ_at v]
    exact congrArg (fun g : B → ManifoldTotalSpace G P =>
      c.form (g b) (mfderiv IB (IB.prod IG) g b v)) hfinv_σ
  rw [hstep, c.pullbackPotential_smul hσ hU.inv b v, inv_inv]
  have hinv_at := (contMDiff_inv (I := IG) (n := ∞)).contMDiffAt (x := U b)
    |>.mdifferentiableAt (by simp)
  have hU_at := hU.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
  rw [show (fun x => (U x)⁻¹) = Inv.inv ∘ U from rfl,
    mfderiv_comp_apply b hinv_at hU_at v,
    leftMaurerCartan_mfderiv_inv IG (n := ∞) (by simp), sub_eq_add_neg]

end PrincipalConnection
