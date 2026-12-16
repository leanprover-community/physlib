/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalBundle.GaugeTransform
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalConnection.Basic

/-!
# Smooth gauge transformations and their action on principal connections

The subgroup of smooth gauge transformations of a smooth principal `G`-bundle, its identification
with smooth maps `B → G` on the trivial bundle, its left action on principal connections by
inverse pullback, and the resulting active gauge transformation law `A ↦ Ad_U A - U^* θ_R` on
local gauge potentials.

## i. Overview

A topological gauge transformation `f : GaugeTheory.GaugeTransform G P` of a smooth principal
`G`-bundle `P → B` is smooth when its underlying map `TotalSpace G P → TotalSpace G P` is `C^∞`.
Because the division map of a smooth principal bundle is smooth
(`ContMDiffPrincipalBundle.contMDiff_division`), the associated adjoint-equivariant map
`f.toEquivariantMap : TotalSpace G P → G` is `C^∞`, so `f⁻¹` is automatically `C^∞`. Smooth gauge
transformations therefore form a subgroup `PrincipalConnection.smoothGaugeTransforms IB IG G P`
of `GaugeTheory.GaugeTransform G P`, acting by diffeomorphisms on the total space.

On the trivial bundle `Bundle.Trivial B G`, restricting `GaugeTheory.GaugeTransform.trivialEquiv`
gives a group isomorphism `PrincipalConnection.smoothTrivialEquiv` between
`smoothGaugeTransforms IB IG G (Bundle.Trivial B G)` and the subgroup
`PrincipalConnection.smoothLocalMaps IB IG B G` of smooth maps in `C(B, G)`.

Smooth gauge transformations act on the left on `PrincipalConnection IB IG G P` by inverse
pullback: `f • c = (f⁻¹)^* c`. Along any smooth section `σ : B → TotalSpace G P`, writing
`U b := f.1.toEquivariantMap (σ b)` for the group-valued representative of `f` in the gauge `σ`,
the pullback potential transforms by the active gauge transformation law

`A' = Ad_U A - U^* θ_R`,

where `θ_R` is the right Maurer–Cartan form (`PrincipalConnection.pullbackPotential_smul_gauge`).
On `Bundle.Trivial B G`, this induces the matching `MulAction` on
`PrincipalConnection.GaugePotential IB IG G B` intertwined with restriction to the identity
section (`PrincipalConnection.potential_smul`, `PrincipalConnection.GaugePotential.smul_form`),
generalizing `GlobalGaugeGroup.GaugePotential.smul_form` to arbitrary smooth base manifolds and
Lie groups.

## ii. Key results

- `PrincipalConnection.smoothGaugeTransforms` : the subgroup of `C^∞` gauge transformations in
  `GaugeTheory.GaugeTransform G P`.
- `PrincipalConnection.toDiffeomorph` : every smooth gauge transformation is a diffeomorphism of
  the total space.
- `PrincipalConnection.smoothLocalMaps` and `PrincipalConnection.smoothTrivialEquiv` :
  isomorphism between smooth gauge transformations of `Bundle.Trivial B G` and smooth maps
  `B → G`.
- `PrincipalConnection.instMulActionSmoothGaugeTransforms` : left action of smooth gauge
  transformations on principal connections by inverse pullback.
- `PrincipalConnection.pullbackPotential_smul_gauge` : active gauge transformation law
  `A ↦ Ad_U A - U^* θ_R` along any smooth section `σ`.
- `PrincipalConnection.potential_smul` and `PrincipalConnection.GaugePotential.smul_form` :
  equivariance of restriction to the identity section on `Bundle.Trivial B G`.

## iii. Table of contents

- A. The subgroup of smooth gauge transformations
- B. Specialization to the trivial bundle
- C. Gauge action on principal connections and local potentials
- D. Gauge action on trivial-bundle potentials

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle ContMDiffPrincipalBundle GaugeTheory GroupLieAlgebra MulOpposite TauCeti
open scoped ContDiff ContMDiffPrincipalBundle Manifold RightActions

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
  [ContMDiffPrincipalBundle IB IG ∞ G P]

/-!
## A. The subgroup of smooth gauge transformations
-/

omit [IsTopologicalGroup G] in
/-- The adjoint-equivariant map associated to a smooth gauge transformation is smooth. -/
lemma contMDiff_toEquivariantMap {f : GaugeTransform G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f) :
    ContMDiff (IB.prod IG) IG ∞ f.toEquivariantMap := by
  refine contMDiff_division (IM := IB.prod IG) (IB := IB) (IG := IG) (n := ∞)
    (f := TotalSpace.proj) (p := fun z => z.snd) (q := fun z => f.fiberMap z.proj z.snd)
    contMDiff_id ?_
  have hfun : (fun z : TotalSpace G P => TotalSpace.mk' G z.proj (f.fiberMap z.proj z.snd)) =
      f := by
    funext ⟨b, x⟩; exact f.mk_fiberMap b x
  rw [hfun]
  exact hf

variable (IB IG G P) in
/-- The subgroup of smooth gauge transformations of a smooth principal `G`-bundle `P → B`:
topological gauge transformations whose underlying map on `TotalSpace G P` is `C^∞`. -/
noncomputable def smoothGaugeTransforms : Subgroup (GaugeTransform G P) where
  carrier := {f | ContMDiff (IB.prod IG) (IB.prod IG) ∞ f}
  one_mem' := contMDiff_id
  mul_mem' hf₁ hf₂ := hf₁.comp hf₂
  inv_mem' {f} hf := by
    have hinv : (⇑f⁻¹ : TotalSpace G P → TotalSpace G P) =
        fun p => p <• (f.toEquivariantMap p)⁻¹ := by
      funext p; exact GaugeTransform.inv_apply f p
    rw [Set.mem_ofPred_eq, hinv]
    exact (contMDiff_rightAction (IB := IB) (IG := IG) (n := ∞) (P := P)).comp
      (contMDiff_id.prodMk (contMDiff_toEquivariantMap (IB := IB) (IG := IG) hf).inv)

/-- Every smooth gauge transformation is a diffeomorphism of the total space. -/
noncomputable def toDiffeomorph (f : smoothGaugeTransforms IB IG G P) :
    Diffeomorph (IB.prod IG) (IB.prod IG) (TotalSpace G P) (TotalSpace G P) ∞ where
  toFun := f.1
  invFun := ⇑f⁻¹.1
  left_inv p := f.1.inv_apply_self p
  right_inv p := f.1.apply_inv_self p
  contMDiff_toFun := f.2
  contMDiff_invFun := f⁻¹.2

/-!
## B. Specialization to the trivial bundle
-/

variable (IB IG G B) in
/-- The subgroup of smooth maps `B → G` inside `C(B, G)`, generalizing
`GlobalGaugeGroup.smoothLocalGaugeTransforms` to an arbitrary base manifold and Lie group. -/
def smoothLocalMaps : Subgroup C(B, G) where
  carrier := {U | ContMDiff IB IG ∞ U}
  one_mem' := contMDiff_const
  mul_mem' hU hV := hU.mul hV
  inv_mem' hU := hU.inv

/-- Smooth gauge transformations of `Bundle.Trivial B G` correspond isomorphically to smooth
maps `B → G` via restriction to the identity section. -/
noncomputable def smoothTrivialEquiv :
    smoothGaugeTransforms IB IG G (Bundle.Trivial B G) ≃* smoothLocalMaps IB IG G B where
  toFun f :=
    ⟨GaugeTransform.trivialEquiv f.1, by
      have hsec : ContMDiff IB (IB.prod IG) ∞
          (fun b : B => (TotalSpace.mk' G b (1 : G) : TotalSpace G (Bundle.Trivial B G))) :=
        (contMDiff_trivialOfProd (IB := IB) (IG := IG) (n := ∞)).comp
          (contMDiff_id.prodMk contMDiff_const)
      exact (contMDiff_trivialSnd IB IG G B).comp (f.2.comp hsec)⟩
  invFun U :=
    ⟨GaugeTransform.ofContinuousMap U.1, by
      have hmap : (⇑(GaugeTransform.ofContinuousMap U.1) :
          TotalSpace G (Bundle.Trivial B G) → TotalSpace G (Bundle.Trivial B G)) =
          (fun x : B × G => TotalSpace.mk' G x.1 x.2) ∘
            (fun p => (p.proj, U.1 p.proj * (TotalSpace.toProd B G p).2)) := rfl
      show ContMDiff (IB.prod IG) (IB.prod IG) ∞ (⇑(GaugeTransform.ofContinuousMap U.1))
      rw [hmap]
      have hproj := contMDiff_proj (IB := IB) (IG := IG) (n := ∞) (G := G) (P := Bundle.Trivial B G)
      exact (contMDiff_trivialOfProd (IB := IB) (IG := IG) (n := ∞)).comp
        (hproj.prodMk ((U.2.comp hproj).mul (contMDiff_trivialSnd IB IG G B)))⟩
  left_inv f := Subtype.ext (GaugeTransform.trivialEquiv.left_inv f.1)
  right_inv U := Subtype.ext (GaugeTransform.trivialEquiv.right_inv U.1)
  map_mul' f₁ f₂ := Subtype.ext (GaugeTransform.trivialEquiv.map_mul f₁.1 f₂.1)

@[simp]
lemma smoothTrivialEquiv_apply (f : smoothGaugeTransforms IB IG G (Bundle.Trivial B G)) (b : B) :
    (smoothTrivialEquiv f).1 b = (f.1 ⟨b, 1⟩).snd := rfl

@[simp]
lemma smoothTrivialEquiv_symm_apply (U : smoothLocalMaps IB IG G B) (b : B) (g : G) :
    (smoothTrivialEquiv.symm U).1 ⟨b, g⟩ = ⟨b, U.1 b * g⟩ := rfl

/-!
## C. Gauge action on principal connections and local potentials
-/

/-- Smooth gauge transformations act on principal connections on the left by inverse pullback:
`f • c = (f⁻¹)^* c`. -/
noncomputable instance instSMulSmoothGaugeTransforms :
    SMul (smoothGaugeTransforms IB IG G P) (PrincipalConnection IB IG G P) where
  smul f c := c.pullback (⇑f⁻¹.1) f⁻¹.2 f⁻¹.1.map_op_smul

@[simp]
lemma smul_form_apply (f : smoothGaugeTransforms IB IG G P)
    (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    (f • c).form p v =
      c.form (f⁻¹.1 p) (mfderiv (IB.prod IG) (IB.prod IG) (⇑f⁻¹.1) p v) := rfl

/-- Evaluating the transformed connection `f • c` on the pushforward velocity `df_p(v)` recovers
`c_p(v)`. -/
lemma smul_form_mfderiv (f : smoothGaugeTransforms IB IG G P)
    (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    (f • c).form (f.1 p) (mfderiv (IB.prod IG) (IB.prod IG) (⇑f.1) p v) = c.form p v := by
  rw [smul_form_apply]
  have hf : MDifferentiableAt (IB.prod IG) (IB.prod IG) (⇑f.1) p :=
    f.2.contMDiffAt.mdifferentiableAt (by simp)
  have hfinv : MDifferentiableAt (IB.prod IG) (IB.prod IG) (⇑f⁻¹.1) (f.1 p) :=
    f⁻¹.2.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp_eq : (⇑f⁻¹.1 : TotalSpace G P → TotalSpace G P) ∘ (⇑f.1) = id := by
    funext q; exact f.1.inv_apply_self q
  have hcomp := hfinv.hasMFDerivAt.comp p hf.hasMFDerivAt
  have huniq := (hcomp.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans
    (hasMFDerivAt_id (I := IB.prod IG) p).mfderiv
  have huniqV := congrArg (fun L => L v) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe] at huniqV
  have hfp : f⁻¹.1 (f.1 p) = p := f.1.inv_apply_self p
  generalize mfderiv (IB.prod IG) (IB.prod IG) (⇑f⁻¹.1) (f.1 p)
    (mfderiv (IB.prod IG) (IB.prod IG) (⇑f.1) p v) = w at huniqV ⊢
  revert w huniqV
  generalize f⁻¹.1 (f.1 p) = q at hfp ⊢
  subst hfp
  intro w huniqV
  exact congrArg (c.form q) huniqV

/-- The inverse-pullback action of smooth gauge transformations on principal connections is a
group action. -/
noncomputable instance instMulActionSmoothGaugeTransforms :
    MulAction (smoothGaugeTransforms IB IG G P) (PrincipalConnection IB IG G P) where
  one_smul c := by
    ext p v
    rw [smul_form_apply, inv_one]
    change c.form p (mfderiv (IB.prod IG) (IB.prod IG) id p v) = c.form p v
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
  mul_smul f₁ f₂ c := by
    ext p v
    rw [smul_form_apply, smul_form_apply, smul_form_apply]
    have hinv : ((f₁ * f₂)⁻¹ : smoothGaugeTransforms IB IG G P) = f₂⁻¹ * f₁⁻¹ :=
      mul_inv_rev f₁ f₂
    rw [hinv]
    have hf₁ : MDifferentiableAt (IB.prod IG) (IB.prod IG) (⇑f₁⁻¹.1) p :=
      f₁⁻¹.2.contMDiffAt.mdifferentiableAt (by simp)
    have hf₂ : MDifferentiableAt (IB.prod IG) (IB.prod IG) (⇑f₂⁻¹.1) (f₁⁻¹.1 p) :=
      f₂⁻¹.2.contMDiffAt.mdifferentiableAt (by simp)
    exact congrArg (c.form (f₂⁻¹.1 (f₁⁻¹.1 p))) (mfderiv_comp_apply p hf₂ hf₁ v)

/-- **Active gauge transformation law for local gauge potentials:** under the inverse-pullback
action of a smooth gauge transformation `f`, the pullback potential along a smooth section `σ`
transforms by `A ↦ Ad_U A - U^* θ_R`, where `U b = f.1.toEquivariantMap (σ b)` and `θ_R` is the
right Maurer–Cartan form. -/
lemma pullbackPotential_smul_gauge (f : smoothGaugeTransforms IB IG G P)
    (c : PrincipalConnection IB IG G P) {σ : B → TotalSpace G P}
    (hσ : ContMDiff IB (IB.prod IG) ∞ σ) (b : B) (v : TangentSpace IB b) :
    (f • c).pullbackPotential σ b v =
      adjoint IG (f.1.toEquivariantMap (σ b)) (c.pullbackPotential σ b v) -
        rightMaurerCartan IG (f.1.toEquivariantMap (σ b))
          (mfderiv IB IG (fun x => f.1.toEquivariantMap (σ x)) b v) := by
  let U : B → G := fun x => f.1.toEquivariantMap (σ x)
  have hU : ContMDiff IB IG ∞ U := (contMDiff_toEquivariantMap (IB := IB) (IG := IG) f.2).comp hσ
  have hfinv_σ : (⇑f⁻¹.1 : TotalSpace G P → TotalSpace G P) ∘ σ = fun x => σ x <• (U x)⁻¹ := by
    funext x; exact GaugeTransform.inv_apply f.1 (σ x)
  have hstep : (f • c).pullbackPotential σ b v =
      c.pullbackPotential (fun x => σ x <• (U x)⁻¹) b v := by
    rw [pullbackPotential_apply, smul_form_apply, pullbackPotential_apply, ← hfinv_σ]
    have hfinv_at : MDifferentiableAt (IB.prod IG) (IB.prod IG) (⇑f⁻¹.1) (σ b) :=
      f⁻¹.2.contMDiffAt.mdifferentiableAt (by simp)
    have hσ_at : MDifferentiableAt IB (IB.prod IG) σ b := hσ.contMDiffAt.mdifferentiableAt (by simp)
    rw [← mfderiv_comp_apply b hfinv_at hσ_at v]
    rfl
  rw [hstep, c.pullbackPotential_smul hσ hU.inv b v, inv_inv]
  have hinv_at : MDifferentiableAt IG IG (fun g : G => g⁻¹) (U b) :=
    (contMDiff_inv (I := IG) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hU_at : MDifferentiableAt IB IG U b := hU.contMDiffAt.mdifferentiableAt (by simp)
  rw [show (fun x => (U x)⁻¹) = Inv.inv ∘ U from rfl,
    mfderiv_comp_apply b hinv_at hU_at v,
    leftMaurerCartan_mfderiv_inv IG (n := ∞) (by simp), sub_eq_add_neg]

/-!
## D. Gauge action on trivial-bundle potentials
-/

/-- The induced left action of smooth gauge transformations on smooth gauge potentials on `B`,
defined via `PrincipalConnection.trivialPotentialEquiv`. -/
noncomputable instance GaugePotential.instSMulSmoothGaugeTransforms :
    SMul (smoothGaugeTransforms IB IG G (Bundle.Trivial B G)) (GaugePotential IB IG G B) where
  smul f A := (f • A.connection).potential

/-- Restriction to the identity section intertwines the gauge actions on trivial-bundle
connections and smooth gauge potentials. -/
@[simp]
lemma potential_smul (f : smoothGaugeTransforms IB IG G (Bundle.Trivial B G))
    (c : PrincipalConnection IB IG G (Bundle.Trivial B G)) :
    (f • c).potential = f • c.potential :=
  congrArg (fun c' => (f • c').potential) c.connection_potential.symm

/-- On the trivial bundle, a smooth gauge transformation with local map
`U = smoothTrivialEquiv f` acts on a gauge potential by `A ↦ Ad_U A - U^* θ_R`. -/
lemma GaugePotential.smul_form (f : smoothGaugeTransforms IB IG G (Bundle.Trivial B G))
    (A : GaugePotential IB IG G B) (b : B) (v : TangentSpace IB b) :
    (f • A).form b v =
      adjoint IG ((smoothTrivialEquiv f).1 b) (A.form b v) -
        rightMaurerCartan IG ((smoothTrivialEquiv f).1 b)
          (mfderiv IB IG (smoothTrivialEquiv f).1 b v) := by
  have hsec : ContMDiff IB (IB.prod IG) ∞
      (fun x : B => (TotalSpace.mk' G x (1 : G) : TotalSpace G (Bundle.Trivial B G))) :=
    (contMDiff_trivialOfProd (IB := IB) (IG := IG) (n := ∞)).comp
      (contMDiff_id.prodMk contMDiff_const)
  have hU_eq : (fun x : B => f.1.toEquivariantMap
      (⟨x, 1⟩ : TotalSpace G (Bundle.Trivial B G))) = (smoothTrivialEquiv f).1 := by
    funext x
    rw [GaugeTransform.toEquivariantMap_eq_iff, smoothTrivialEquiv_apply]
    refine (TotalSpace.toProd B G).injective
      (Prod.ext (f.1.proj_apply (⟨x, 1⟩ : TotalSpace G (Bundle.Trivial B G))).symm ?_)
    simp
  have hlaw := pullbackPotential_smul_gauge f A.connection hsec b v
  have hpot : A.connection.pullbackPotential
      (fun x : B => (TotalSpace.mk' G x (1 : G) : TotalSpace G (Bundle.Trivial B G))) b v =
      A.form b v := by
    change A.connection.potential.form b v = A.form b v
    rw [A.potential_connection]
  have hU_b : f.1.toEquivariantMap (⟨b, 1⟩ : TotalSpace G (Bundle.Trivial B G)) =
      (smoothTrivialEquiv f).1 b := congrFun hU_eq b
  change (f • A.connection).pullbackPotential
      (fun x : B => (TotalSpace.mk' G x (1 : G) : TotalSpace G (Bundle.Trivial B G))) b v = _
  rw [hlaw, hpot, hU_eq, hU_b]

/-- The induced action of smooth gauge transformations on smooth gauge potentials is a group
action. -/
noncomputable instance GaugePotential.instMulActionSmoothGaugeTransforms :
    MulAction (smoothGaugeTransforms IB IG G (Bundle.Trivial B G))
      (GaugePotential IB IG G B) where
  one_smul A := by
    change ((1 : smoothGaugeTransforms IB IG G (Bundle.Trivial B G)) • A.connection).potential = A
    rw [one_smul, A.potential_connection]
  mul_smul f₁ f₂ A := by
    change ((f₁ * f₂) • A.connection).potential =
      (f₁ • (f₂ • A.connection).potential.connection).potential
    rw [mul_smul, (f₂ • A.connection).connection_potential]

end PrincipalConnection
