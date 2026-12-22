/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalBundle.GaugeAction

/-!
# Trivial principal bundles: smooth gauge transformations and gauge potentials

Specializing smooth gauge transformations and principal connections to the trivial principal
bundle `Bundle.Trivial B G` over an arbitrary smooth real manifold `B` and smooth real Lie group
`G`.

## i. Overview

On the trivial principal `G`-bundle `Bundle.Trivial B G` over a smooth real manifold `B`, the
general geometric objects of `PrincipalBundle/Connection.lean` and
`PrincipalBundle/GaugeAction.lean` reduce to base-space fields:

- **Smooth gauge transformations:** `GaugeTheory.smoothGaugeTransforms.trivialEquiv` gives a group
  isomorphism `smoothGaugeTransforms IB IG G (Bundle.Trivial B G) ≃* C^∞⟮IB, B; IG, G⟯`, sending
  `U : C^∞⟮IB, B; IG, G⟯` to the bundle automorphism `(b, g) ↦ (b, U b * g)`.
- **Smooth gauge potentials and connections:** a smooth `GroupLieAlgebra IG G`-valued one-form
  `A : GaugeTheory.SmoothGaugePotential IB IG B G` on `B` corresponds bijectively to a principal
  connection `c : GaugeTheory.PrincipalConnection IB IG G (Bundle.Trivial B G)` via
  `GaugeTheory.PrincipalConnection.trivialPotentialEquiv`. In the forward direction, `A = σ₀^* c`
  is the pullback along the canonical identity section `σ₀(b) = (b, 1)`; in the reverse direction,
  `A` reconstructs `c` by `ω_{(b, g)}(v, w) = Ad_{g⁻¹}(A_b v) + θ_L(g)(w)`.
- **Commuting gauge actions:** smooth maps `U : C^∞⟮IB, B; IG, G⟯` act on
  `SmoothGaugePotential IB IG B G` by `A ↦ Ad_U A - U^* θ_R`
  (`GaugeTheory.SmoothGaugePotential.smul_form`), and restriction to the identity section
  intertwines the geometric gauge action on principal connections with the local action on
  potentials (`GaugeTheory.PrincipalConnection.trivialPotential_smul`).

## ii. Key results

- `GaugeTheory.smoothGaugeTransforms.trivialEquiv` : group isomorphism between smooth gauge
  transformations of `Bundle.Trivial B G` and smooth maps `C^∞⟮IB, B; IG, G⟯`.
- `GaugeTheory.SmoothGaugePotential` : a smooth `GroupLieAlgebra IG G`-valued one-form on `B`.
- `GaugeTheory.PrincipalConnection.trivialIdentitySection` : the canonical identity section
  `b ↦ (b, 1)` of `ManifoldTotalSpace G (Bundle.Trivial B G)`.
- `GaugeTheory.PrincipalConnection.trivialPotential` and
  `GaugeTheory.SmoothGaugePotential.toPrincipalConnection` : restriction and reconstruction
  between principal connections on `Bundle.Trivial B G` and smooth gauge potentials on `B`.
- `GaugeTheory.PrincipalConnection.trivialPotentialEquiv` : the resulting equivalence
  `PrincipalConnection IB IG G (Bundle.Trivial B G) ≃ SmoothGaugePotential IB IG B G`.
- `GaugeTheory.SmoothGaugePotential.instMulActionSmoothMap` and
  `GaugeTheory.SmoothGaugePotential.smul_form` : active gauge action `A ↦ Ad_U A - U^* θ_R` on
  smooth gauge potentials.
- `GaugeTheory.PrincipalConnection.trivialPotential_smul` : equivariance of `trivialPotential`
  under `smoothGaugeTransforms.trivialEquiv`.

## iii. Table of contents

- A. Smooth gauge transformations of the trivial bundle
- B. Smooth gauge potentials and trivial-bundle connections
- C. Active gauge action on potentials and the commuting square

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle GroupLieAlgebra MulOpposite TauCeti
open scoped ContDiff Manifold RightActions

namespace GaugeTheory

/-!
## A. Smooth gauge transformations of the trivial bundle
-/

section SmoothGaugeTransforms

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [IsTopologicalGroup G]
  [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

/-- The canonical identity section `b ↦ (b, 1)` of `ManifoldTotalSpace G (Bundle.Trivial B G)`. -/
def PrincipalConnection.trivialIdentitySection (B G : Type*)
    [TopologicalSpace B] [TopologicalSpace G] [One G] :
    B → ManifoldTotalSpace G (Bundle.Trivial B G) :=
  fun b => ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩

lemma PrincipalConnection.contMDiff_trivialIdentitySection (IB : ModelWithCorners ℝ EB HB)
    (IG : ModelWithCorners ℝ EG HG) (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
    (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [One G] :
    ContMDiff IB (IB.prod IG) ∞ (PrincipalConnection.trivialIdentitySection B G) :=
  ((ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).symm.contMDiff.comp
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : G))))).congr fun x =>
    (ManifoldTotalSpace.diffeomorphProd_symm_apply ∞ IB IG (x, 1)).symm

/-- A smooth gauge transformation of the trivial bundle induces a smooth map `B → G`. -/
lemma contMDiff_trivialEquiv_of_mem_smooth
    (f : smoothGaugeTransforms IB IG G (Bundle.Trivial B G)) :
    ContMDiff IB IG ∞ (fun b : B => (f.1 ⟨b, 1⟩).snd) := by
  have h := (PrincipalConnection.contMDiff_trivialSnd IB IG G B).comp
    (f.2.comp (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G))
  exact h.congr fun b => by
    simp only [Function.comp_apply, GaugeTransform.toManifoldMap,
      PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- A smooth map `U : C^∞⟮IB, B; IG, G⟯` induces a smooth bundle automorphism of
`Bundle.Trivial B G`. -/
lemma contMDiff_toManifoldMap_ofContinuousMap (U : C^∞⟮IB, B; IG, G⟯) :
    ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (GaugeTransform.ofContinuousMap (⟨U, U.contMDiff.continuous⟩ : C(B, G))).toManifoldMap := by
  let e := ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG
  have hprod : ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (fun p : B × G => (p.1, U p.1 * p.2)) :=
    contMDiff_fst.prodMk ((U.contMDiff.comp contMDiff_fst).mul contMDiff_snd)
  refine (e.symm.contMDiff.comp (hprod.comp e.contMDiff)).congr fun x => ?_
  obtain ⟨⟨b, g⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective x
  simp only [Function.comp_apply, e, GaugeTransform.toManifoldMap]
  rw [Homeomorph.symm_apply_apply, GaugeTransform.ofContinuousMap_apply,
    ManifoldTotalSpace.diffeomorphProd_apply, Homeomorph.symm_apply_apply]
  exact (ManifoldTotalSpace.diffeomorphProd_symm_apply ∞ IB IG (b, U b * g)).symm

/-- The group isomorphism between smooth gauge transformations of the trivial principal bundle
`Bundle.Trivial B G` and smooth maps `C^∞⟮IB, B; IG, G⟯` under pointwise multiplication. -/
noncomputable def smoothGaugeTransforms.trivialEquiv :
    smoothGaugeTransforms IB IG G (Bundle.Trivial B G) ≃* C^∞⟮IB, B; IG, G⟯ where
  toFun f := ⟨fun b => (f.1 ⟨b, 1⟩).snd, contMDiff_trivialEquiv_of_mem_smooth f⟩
  invFun U := ⟨GaugeTransform.ofContinuousMap ⟨U, U.contMDiff.continuous⟩,
    contMDiff_toManifoldMap_ofContinuousMap U⟩
  left_inv f := Subtype.ext <| by
    have h := GaugeTransform.trivialEquiv.left_inv f.1
    exact h
  right_inv U := ContMDiffMap.ext fun b => by simp
  map_mul' f₁ f₂ := ContMDiffMap.ext fun b => by
    exact congrArg (fun φ : C(B, G) => φ b) (GaugeTransform.trivialEquiv.map_mul f₁.1 f₂.1)

@[simp]
lemma smoothGaugeTransforms.trivialEquiv_apply
    (f : smoothGaugeTransforms IB IG G (Bundle.Trivial B G)) (b : B) :
    smoothGaugeTransforms.trivialEquiv f b = (f.1 ⟨b, 1⟩).snd := rfl

@[simp]
lemma smoothGaugeTransforms.trivialEquiv_symm_apply (U : C^∞⟮IB, B; IG, G⟯) (b : B) (g : G) :
    (smoothGaugeTransforms.trivialEquiv.symm U).1
      (⟨b, g⟩ : TotalSpace G (Bundle.Trivial B G)) = ⟨b, U b * g⟩ := rfl

@[simp]
lemma smoothGaugeTransforms.toEquivariantMap_one
    (f : smoothGaugeTransforms IB IG G (Bundle.Trivial B G)) (b : B) :
    f.1.toEquivariantMap (⟨b, 1⟩ : TotalSpace G (Bundle.Trivial B G)) =
      smoothGaugeTransforms.trivialEquiv f b := by
  rw [GaugeTransform.toEquivariantMap_eq_iff]
  refine (TotalSpace.toProd B G).injective (Prod.ext (f.1.proj_apply ⟨b, 1⟩).symm ?_)
  simp [smoothGaugeTransforms.trivialEquiv_apply]

end SmoothGaugeTransforms

/-!
## B. Smooth gauge potentials and trivial-bundle connections
-/

section PotentialDef

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (B : Type*) [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]

/-- A smooth `GroupLieAlgebra IG G`-valued one-form (gauge potential) on a manifold `B`. -/
@[ext] structure SmoothGaugePotential where
  /-- The Lie-algebra-valued continuous linear map on `T_b B` at each point `b : B`. -/
  form : ∀ b : B, TangentSpace IB b →L[ℝ] GroupLieAlgebra IG G
  /-- The potential is smooth on the tangent bundle of `B`. -/
  smooth : ContMDiff IB.tangent IG.tangent ∞
    (fun v : TangentBundle IB B => TotalSpace.mk' EG (1 : G) (form v.proj v.snd))

end PotentialDef

section TrivialCorrespondence

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- Restrict a principal connection on `Bundle.Trivial B G` to the canonical identity section
`b ↦ (b, 1)` to obtain a smooth gauge potential on `B`. -/
noncomputable def PrincipalConnection.trivialPotential
    (c : PrincipalConnection IB IG G (Bundle.Trivial B G)) :
    SmoothGaugePotential IB IG B G where
  form := c.pullbackPotential (PrincipalConnection.trivialIdentitySection B G)
  smooth := c.contMDiff_pullbackPotential
    (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G)

@[simp]
lemma PrincipalConnection.trivialPotential_form
    (c : PrincipalConnection IB IG G (Bundle.Trivial B G)) (b : B) (v : TangentSpace IB b) :
    c.trivialPotential.form b v =
      c.pullbackPotential (PrincipalConnection.trivialIdentitySection B G) b v := rfl

omit [IsManifold IB ∞ B] in
private lemma mfderiv_proj_comp_rightTranslation (p : ManifoldTotalSpace G (Bundle.Trivial B G))
    (g : G) (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) IB
        (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
          ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) (p <• g)
        (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) =
      tangentSpaceCast IB
        (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj)
        (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).proj)
        (mfderiv (IB.prod IG) IB
          (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
            ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) p v) := by
  have hcomp : (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) ∘ (· <• g) =
      (fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) := by
    funext q
    simp [ManifoldTotalSpace.homeomorph_symm_smul]
  have hR := (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).contMDiffAt (x := p)
    |>.mdifferentiableAt (by simp)
  have hproj_pg := (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG).contMDiffAt
    (x := p <• g) |>.mdifferentiableAt (by simp)
  have hproj_p := (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG).contMDiffAt
    (x := p) |>.mdifferentiableAt (by simp)
  have huniq := ((hproj_pg.hasMFDerivAt.comp p hR.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp.symm)).mfderiv.symm.trans hproj_p.hasMFDerivAt.mfderiv
  have hV := congrArg (fun L => L v) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hV
  have hcast := congrArg (tangentSpaceCast IB
    (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj)
    (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).proj)) hV
  have hproj_eq : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).proj =
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj := by
    simp [ManifoldTotalSpace.homeomorph_symm_smul]
  refine Eq.trans ?_ hcast
  clear huniq hV hcast
  generalize mfderiv (IB.prod IG) IB
    (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) (p <• g)
    (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) = w
  revert w
  generalize ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).proj = b'
    at hproj_eq ⊢
  subst hproj_eq
  intro w
  rfl

omit [LieGroup IG ∞ G] [IsManifold IB ∞ B] in
private lemma mfderiv_proj_comp_trivialIdentitySection (b : B) (v : TangentSpace IB b) :
    mfderiv (IB.prod IG) IB
        (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
          ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj)
        (PrincipalConnection.trivialIdentitySection B G b)
        (mfderiv IB (IB.prod IG) (PrincipalConnection.trivialIdentitySection B G) b v) =
      tangentSpaceCast IB b
        (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
          (PrincipalConnection.trivialIdentitySection B G b)).proj) v := by
  have hcomp : (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) ∘
      PrincipalConnection.trivialIdentitySection B G = id := by
    funext x
    simp [PrincipalConnection.trivialIdentitySection]
  have hsec := (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G).contMDiffAt (x := b)
    |>.mdifferentiableAt (by simp)
  have hproj := (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG).contMDiffAt
    (x := PrincipalConnection.trivialIdentitySection B G b) |>.mdifferentiableAt (by simp)
  have huniq := ((hproj.hasMFDerivAt.comp b hsec.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp.symm)).mfderiv.symm.trans
    (hasMFDerivAt_id (I := IB) b).mfderiv
  have hV := congrArg (fun L => L v) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe] at hV
  have hcast := congrArg (tangentSpaceCast IB b
    (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
      (PrincipalConnection.trivialIdentitySection B G b)).proj)) hV
  have hb : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
      (PrincipalConnection.trivialIdentitySection B G b)).proj = b := by
    simp [PrincipalConnection.trivialIdentitySection]
  refine Eq.trans ?_ hcast
  clear huniq hV hcast
  generalize mfderiv (IB.prod IG) IB
    (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj)
    (PrincipalConnection.trivialIdentitySection B G b)
    (mfderiv IB (IB.prod IG) (PrincipalConnection.trivialIdentitySection B G) b v) = w
  revert w
  generalize ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
    (PrincipalConnection.trivialIdentitySection B G b)).proj = b' at hb ⊢
  subst hb
  intro w
  rfl

/-- Reconstruct a principal connection on `Bundle.Trivial B G` from a smooth gauge potential `A` on
`B` via `ω_{(b, g)}(v, w) = Ad_{g⁻¹}(A_b v) + θ_L(g)(w)`. -/
noncomputable def SmoothGaugePotential.toPrincipalConnection (A : SmoothGaugePotential IB IG B G) :
    PrincipalConnection IB IG G (Bundle.Trivial B G) where
  form p :=
    ((adjoint IG ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2⁻¹).comp
      ((A.form ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj).comp
        (mfderiv (IB.prod IG) IB
          (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
            ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) p))) +
    (PrincipalConnection.trivial IB IG G B).form p
  vertical p X := by
    change adjoint IG ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2⁻¹
        (A.form ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj
          (mfderiv (IB.prod IG) IB
            (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
              ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) p
            (PrincipalConnection.fundamentalVectorField IB IG p X))) +
      (PrincipalConnection.trivial IB IG G B).form p
        (PrincipalConnection.fundamentalVectorField IB IG p X) = X
    rw [PrincipalConnection.mfderiv_proj_fundamentalVectorField, map_zero, map_zero, zero_add,
      PrincipalConnection.vertical]
  equivariant p g v := by
    change adjoint IG ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).2⁻¹
        (A.form ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).proj
          (mfderiv (IB.prod IG) IB
            (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
              ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) (p <• g)
            (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v))) +
      (PrincipalConnection.trivial IB IG G B).form (p <• g)
        (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) =
      adjoint IG g⁻¹
        (adjoint IG ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2⁻¹
          (A.form ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj
            (mfderiv (IB.prod IG) IB
              (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
                ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) p v)) +
        (PrincipalConnection.trivial IB IG G B).form p v)
    rw [map_add, (PrincipalConnection.trivial IB IG G B).equivariant p g v]
    congr 1
    rw [mfderiv_proj_comp_rightTranslation p g v]
    have hproj : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).proj =
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj := by
      simp [ManifoldTotalSpace.homeomorph_symm_smul]
    have hsnd : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).2 =
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2 * g := by
      rw [ManifoldTotalSpace.homeomorph_symm_smul]; rfl
    rw [hsnd, mul_inv_rev, adjoint_mul_apply IG (n := ∞) (by simp)]
    congr 1
    generalize mfderiv (IB.prod IG) IB
      (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) p v = u
    revert u
    generalize ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).proj = b'
      at hproj ⊢
    subst hproj
    intro u
    rfl
  smooth := by
    have hproj_tm := (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG)
      |>.contMDiff_tangentMap (m := ∞) le_rfl
    have hA_val := (contMDiff_mk_one_iff (I := IG) (G := G)
      (s := fun w : TangentBundle IB B => show EG from A.form w.proj w.snd)).1 A.smooth
    have hsnd_inv := (contMDiff_inv (I := IG) (n := ∞)).comp
      ((PrincipalConnection.contMDiff_trivialSnd IB IG G B).comp
        (contMDiff_proj (F := EB × EG) (IB := IB.prod IG) (TangentSpace (IB.prod IG))))
    have hfirst := (contMDiff_adjoint IG).comp (hsnd_inv.prodMk (hA_val.comp hproj_tm))
    have hsecond := (contMDiff_mk_one_iff (I := IG) (G := G)
      (s := fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) =>
        show EG from (PrincipalConnection.trivial IB IG G B).form v.proj v.snd)).1
      (PrincipalConnection.trivial IB IG G B).smooth
    exact (contMDiff_mk_one_iff (I := IG) (G := G)).2 (hfirst.add hsecond)

@[simp]
lemma SmoothGaugePotential.toPrincipalConnection_form_apply
    (A : SmoothGaugePotential IB IG B G) (p : ManifoldTotalSpace G (Bundle.Trivial B G))
    (v : TangentSpace (IB.prod IG) p) :
    A.toPrincipalConnection.form p v =
      adjoint IG ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2⁻¹
        (A.form ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj
          (mfderiv (IB.prod IG) IB
            (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
              ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) p v)) +
      (PrincipalConnection.trivial IB IG G B).form p v := rfl

@[simp]
lemma SmoothGaugePotential.trivialPotential_toPrincipalConnection
    (A : SmoothGaugePotential IB IG B G) :
    A.toPrincipalConnection.trivialPotential = A := by
  ext b v
  rw [PrincipalConnection.trivialPotential_form, PrincipalConnection.pullbackPotential_apply,
    SmoothGaugePotential.toPrincipalConnection_form_apply]
  have htriv : (PrincipalConnection.trivial IB IG G B).form
      (PrincipalConnection.trivialIdentitySection B G b)
      (mfderiv IB (IB.prod IG) (PrincipalConnection.trivialIdentitySection B G) b v) = 0 :=
    congrArg (fun L => L v) (PrincipalConnection.pullbackPotential_trivial_one IB IG G B b)
  rw [htriv, add_zero, mfderiv_proj_comp_trivialIdentitySection]
  have hsnd : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
      (PrincipalConnection.trivialIdentitySection B G b)).2 = 1 := by
    simp only [PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply]
  have hb : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
      (PrincipalConnection.trivialIdentitySection B G b)).proj = b := by
    simp only [PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply]
  rw [hsnd, inv_one, adjoint_one IG (n := ∞) (by simp), ContinuousLinearMap.id_apply]
  generalize ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
    (PrincipalConnection.trivialIdentitySection B G b)).proj = b' at hb ⊢
  subst hb
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold IB ∞ B] in
/-- Every tangent vector at `p` in `ManifoldTotalSpace G (Bundle.Trivial B G)` splits into the
right-translated tangent to the identity section plus the fundamental vertical vector of the left
Maurer–Cartan form. -/
private lemma trivial_tangent_split (p : ManifoldTotalSpace G (Bundle.Trivial B G))
    (v : TangentSpace (IB.prod IG) p) :
    let proj : ManifoldTotalSpace G (Bundle.Trivial B G) → B :=
      fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj
    let snd : ManifoldTotalSpace G (Bundle.Trivial B G) → G :=
      fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2
    let σ₀ := PrincipalConnection.trivialIdentitySection B G
    v =
      tangentSpaceCast (IB.prod IG) (σ₀ (proj p) <• snd p) p
        (mfderiv (IB.prod IG) (IB.prod IG) (· <• snd p) (σ₀ (proj p))
            (mfderiv IB (IB.prod IG) σ₀ (proj p) (mfderiv (IB.prod IG) IB proj p v)) +
          PrincipalConnection.fundamentalVectorField IB IG (σ₀ (proj p) <• snd p)
            (leftMaurerCartan IG (snd p) (mfderiv (IB.prod IG) IG snd p v))) := by
  intro proj snd σ₀
  have hid : (fun z : ManifoldTotalSpace G (Bundle.Trivial B G) × G => z.1 <• z.2) ∘
      (fun q => (σ₀ (proj q), snd q)) = id := by
    funext q
    obtain ⟨⟨b, g⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective q
    simp only [Function.comp_apply, id_eq, σ₀, proj, snd,
      PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply]
    change op g • ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩ = _
    rw [ManifoldTotalSpace.smul_homeomorph]
    exact congrArg (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G))
      (TotalSpace.ext rfl (by simp))
  have hact := (PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞)
      (P := Bundle.Trivial B G)).contMDiffAt (x := (σ₀ (proj p), snd p))
    |>.mdifferentiableAt (by simp)
  have hproj_at := (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG).contMDiffAt
    (x := p) |>.mdifferentiableAt (by simp)
  have hσ₀_at := (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G).contMDiffAt
    (x := proj p) |>.mdifferentiableAt (by simp)
  have hsnd_at := (PrincipalConnection.contMDiff_trivialSnd IB IG G B).contMDiffAt (x := p)
    |>.mdifferentiableAt (by simp)
  have hpair_at : MDifferentiableAt (IB.prod IG) ((IB.prod IG).prod IG)
      (fun q => (σ₀ (proj q), snd q)) p := (hσ₀_at.comp p hproj_at).prodMk hsnd_at
  have huniq := ((hact.hasMFDerivAt.comp p hpair_at.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hid.symm)).mfderiv.symm.trans
    (hasMFDerivAt_id (I := IB.prod IG) p).mfderiv
  have hV := congrArg (fun L => L v) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hV
  refine hV.symm.trans ?_
  change tangentSpaceCast (IB.prod IG) (σ₀ (proj p) <• snd p) p
    (mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
      (fun z : ManifoldTotalSpace G (Bundle.Trivial B G) × G => z.1 <• z.2)
      (σ₀ (proj p), snd p)
      (mfderiv (IB.prod IG) ((IB.prod IG).prod IG) (fun q => (σ₀ (proj q), snd q)) p v)) = _
  rw [PrincipalConnection.mfderiv_rightAction_apply IB IG]
  have hprod := mfderiv_prodMk (hσ₀_at.comp p hproj_at) hsnd_at
  have h1 : (mfderiv (IB.prod IG) ((IB.prod IG).prod IG) (fun q => (σ₀ (proj q), snd q)) p v).1 =
      mfderiv IB (IB.prod IG) σ₀ (proj p) (mfderiv (IB.prod IG) IB proj p v) :=
    (congrArg (fun L => (L v).1) hprod).trans (mfderiv_comp_apply p hσ₀_at hproj_at v)
  have h2 : (mfderiv (IB.prod IG) ((IB.prod IG).prod IG) (fun q => (σ₀ (proj q), snd q)) p v).2 =
      mfderiv (IB.prod IG) IG snd p v := congrArg (fun L => (L v).2) hprod
  rw [h1, h2]

@[simp]
lemma PrincipalConnection.toPrincipalConnection_trivialPotential
    (c : PrincipalConnection IB IG G (Bundle.Trivial B G)) :
    c.trivialPotential.toPrincipalConnection = c := by
  ext p v
  rw [SmoothGaugePotential.toPrincipalConnection_form_apply]
  let proj : ManifoldTotalSpace G (Bundle.Trivial B G) → B :=
    fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj
  let snd : ManifoldTotalSpace G (Bundle.Trivial B G) → G :=
    fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2
  let σ₀ := PrincipalConnection.trivialIdentitySection B G
  have hp_eq : σ₀ (proj p) <• snd p = p := by
    obtain ⟨⟨b, g⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective p
    simp only [σ₀, proj, snd, PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply]
    change op g • ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩ = _
    rw [ManifoldTotalSpace.smul_homeomorph]
    exact congrArg (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G))
      (TotalSpace.ext rfl (by simp))
  have hw : c.form (σ₀ (proj p) <• snd p)
      (mfderiv (IB.prod IG) (IB.prod IG) (· <• snd p) (σ₀ (proj p))
          (mfderiv IB (IB.prod IG) σ₀ (proj p) (mfderiv (IB.prod IG) IB proj p v)) +
        PrincipalConnection.fundamentalVectorField IB IG (σ₀ (proj p) <• snd p)
          (leftMaurerCartan IG (snd p) (mfderiv (IB.prod IG) IG snd p v))) =
      adjoint IG (snd p)⁻¹ (c.trivialPotential.form (proj p) (mfderiv (IB.prod IG) IB proj p v)) +
        (PrincipalConnection.trivial IB IG G B).form p v := by
    rw [map_add, c.equivariant, c.vertical]
    rfl
  conv_rhs => rw [trivial_tangent_split p v]
  generalize mfderiv (IB.prod IG) (IB.prod IG) (· <• snd p) (σ₀ (proj p))
      (mfderiv IB (IB.prod IG) σ₀ (proj p) (mfderiv (IB.prod IG) IB proj p v)) +
    PrincipalConnection.fundamentalVectorField IB IG (σ₀ (proj p) <• snd p)
      (leftMaurerCartan IG (snd p) (mfderiv (IB.prod IG) IG snd p v)) = w at hw ⊢
  revert w hw
  generalize σ₀ (proj p) <• snd p = q at hp_eq ⊢
  subst hp_eq
  intro w hw
  exact hw.symm

/-- Equivalence between smooth principal connections on `Bundle.Trivial B G` and smooth
`GroupLieAlgebra IG G`-valued one-forms on `B`. -/
noncomputable def PrincipalConnection.trivialPotentialEquiv :
    PrincipalConnection IB IG G (Bundle.Trivial B G) ≃ SmoothGaugePotential IB IG B G where
  toFun := PrincipalConnection.trivialPotential
  invFun := SmoothGaugePotential.toPrincipalConnection
  left_inv := PrincipalConnection.toPrincipalConnection_trivialPotential
  right_inv := SmoothGaugePotential.trivialPotential_toPrincipalConnection

end TrivialCorrespondence

/-!
## C. Active gauge action on potentials and the commuting square
-/

section GaugeAction

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [IsTopologicalGroup G]
  [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- Smooth maps `U : C^∞⟮IB, B; IG, G⟯` act on smooth gauge potentials on `B` by transferring the
inverse-pullback action on `PrincipalConnection IB IG G (Bundle.Trivial B G)`. -/
noncomputable instance SmoothGaugePotential.instSMulSmoothMap :
    SMul C^∞⟮IB, B; IG, G⟯ (SmoothGaugePotential IB IG B G) where
  smul U A := (smoothGaugeTransforms.trivialEquiv.symm U • A.toPrincipalConnection).trivialPotential

/-- The active gauge action of `C^∞⟮IB, B; IG, G⟯` on smooth gauge potentials is a group action. -/
noncomputable instance SmoothGaugePotential.instMulActionSmoothMap :
    MulAction C^∞⟮IB, B; IG, G⟯ (SmoothGaugePotential IB IG B G) where
  one_smul A := by
    change (smoothGaugeTransforms.trivialEquiv.symm 1 •
      A.toPrincipalConnection).trivialPotential = A
    simp
  mul_smul U V A := by
    change (smoothGaugeTransforms.trivialEquiv.symm (U * V) •
      A.toPrincipalConnection).trivialPotential =
      (smoothGaugeTransforms.trivialEquiv.symm U •
        (smoothGaugeTransforms.trivialEquiv.symm V •
          A.toPrincipalConnection).trivialPotential.toPrincipalConnection).trivialPotential
    simp [mul_smul]

/-- **Commuting gauge-action square:** restricting to the identity section intertwines the
geometric gauge action on principal connections with the local action of smooth maps on
potentials. -/
@[simp]
lemma PrincipalConnection.trivialPotential_smul
    (f : smoothGaugeTransforms IB IG G (Bundle.Trivial B G))
    (c : PrincipalConnection IB IG G (Bundle.Trivial B G)) :
    (f • c).trivialPotential = smoothGaugeTransforms.trivialEquiv f • c.trivialPotential := by
  change (f • c).trivialPotential =
    (smoothGaugeTransforms.trivialEquiv.symm (smoothGaugeTransforms.trivialEquiv f) •
      c.trivialPotential.toPrincipalConnection).trivialPotential
  simp

/-- Reconstructing a connection from a gauge-transformed potential equals transforming the
reconstructed connection by the corresponding smooth gauge transformation. -/
@[simp]
lemma SmoothGaugePotential.toPrincipalConnection_smul
    (U : C^∞⟮IB, B; IG, G⟯) (A : SmoothGaugePotential IB IG B G) :
    (U • A).toPrincipalConnection =
      smoothGaugeTransforms.trivialEquiv.symm U • A.toPrincipalConnection := by
  apply PrincipalConnection.trivialPotentialEquiv.injective
  change (U • A).toPrincipalConnection.trivialPotential =
    (smoothGaugeTransforms.trivialEquiv.symm U • A.toPrincipalConnection).trivialPotential
  rw [SmoothGaugePotential.trivialPotential_toPrincipalConnection]
  rfl

/-- **Explicit active gauge transformation law on potentials:**
`(U • A)_b(v) = Ad_{U b}(A_b v) - θ_R(U b)(dU_b v)`. -/
lemma SmoothGaugePotential.smul_form (U : C^∞⟮IB, B; IG, G⟯) (A : SmoothGaugePotential IB IG B G)
    (b : B) (v : TangentSpace IB b) :
    (U • A).form b v =
      adjoint IG (U b) (A.form b v) -
        rightMaurerCartan IG (U b) (mfderiv IB IG U b v) := by
  let f := smoothGaugeTransforms.trivialEquiv.symm U
  have hU : (fun x : B => f.1.toEquivariantMap
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
        (PrincipalConnection.trivialIdentitySection B G x))) = U := by
    funext x
    simp only [PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply, smoothGaugeTransforms.toEquivariantMap_one]
    exact congrArg (fun φ : C^∞⟮IB, B; IG, G⟯ => φ x) (MulEquiv.apply_symm_apply _ U)
  change (f • A.toPrincipalConnection).pullbackPotential
      (PrincipalConnection.trivialIdentitySection B G) b v = _
  rw [PrincipalConnection.pullbackPotential_smul_gauge f A.toPrincipalConnection
      (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G) b v, hU]
  have hUb : f.1.toEquivariantMap
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
        (PrincipalConnection.trivialIdentitySection B G b)) = U b := congrFun hU b
  rw [hUb]
  have hA : A.toPrincipalConnection.pullbackPotential
      (PrincipalConnection.trivialIdentitySection B G) b v = A.form b v := by
    rw [← PrincipalConnection.trivialPotential_form,
      SmoothGaugePotential.trivialPotential_toPrincipalConnection]
  rw [hA]

end GaugeAction

end GaugeTheory
