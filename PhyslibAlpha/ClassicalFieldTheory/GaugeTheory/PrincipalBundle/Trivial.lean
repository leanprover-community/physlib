/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalBundle.Curvature

/-!
# Gauge transformations, potentials and field strength on trivial principal bundles

Gauge potentials and field strength on the base describe connections and curvature on the bundle.

## i. Overview

On the trivial principal `G`-bundle `Bundle.Trivial B G` over a smooth real manifold `B`, the
general constructions of `PrincipalBundle/Connection.lean`, `PrincipalBundle/GaugeAction.lean`
and `PrincipalBundle/Curvature.lean` reduce to base-space fields:

- **Smooth gauge transformations:** `GaugeTheory.smoothGaugeTransforms.trivialEquiv` gives a group
  isomorphism `smoothGaugeTransforms IB IG G (Bundle.Trivial B G) ≃* C^∞⟮IB, B; IG, G⟯`, sending
  `U : C^∞⟮IB, B; IG, G⟯` to the bundle automorphism `(b, g) ↦ (b, U b * g)`.
- **Smooth gauge potentials and connections:** a smooth `GroupLieAlgebra IG G`-valued one-form
  `A : GaugeTheory.GaugePotential IB IG B G` on `B` corresponds bijectively to a principal
  connection `c : GaugeTheory.PrincipalConnection IB IG G (Bundle.Trivial B G)` via
  `GaugeTheory.PrincipalConnection.trivialPotentialEquiv`. In the forward direction, `A = σ₀^* c`
  is the pullback along the canonical identity section `σ₀(b) = (b, 1)`; in the reverse direction,
  `A` reconstructs `c` by `ω_{(b, g)}(v, w) = Ad_{g⁻¹}(A_b v) + θ_L(g)(w)`.
- **Commuting gauge actions:** smooth maps `U : C^∞⟮IB, B; IG, G⟯` act on
  `GaugePotential IB IG B G` by `A ↦ Ad_U A - U^* θ_R`
  (`GaugeTheory.GaugePotential.smul_form`), and restriction to the identity section
  intertwines the geometric gauge action on principal connections with the local action on
  potentials (`GaugeTheory.PrincipalConnection.trivialPotential_smul`).
- **Field strength:** `GaugeTheory.GaugePotential.fieldStrength` pulls back the curvature
  two-form `Ω` of `A.toPrincipalConnection` along the identity section `σ₀`, yielding
  non-abelian gauge covariance `F_{U • A} = Ad_U ∘ F_A`, flatness of zero and pure-gauge
  potentials, and the local Yang–Mills formula `F_A(v, w) = dA(v, w) + ⁅A(v), A(w)⁆`.

## ii. Key results

- `GaugeTheory.smoothGaugeTransforms.trivialEquiv` : group isomorphism between smooth gauge
  transformations of `Bundle.Trivial B G` and smooth maps `C^∞⟮IB, B; IG, G⟯`.
- `GaugeTheory.GaugePotential` : a smooth `GroupLieAlgebra IG G`-valued one-form on `B`.
- `GaugeTheory.PrincipalConnection.trivialPotential` and
  `GaugeTheory.GaugePotential.toPrincipalConnection` : restriction and reconstruction
  between principal connections on `Bundle.Trivial B G` and smooth gauge potentials on `B`.
- `GaugeTheory.PrincipalConnection.trivialPotentialEquiv` : the resulting equivalence
  `PrincipalConnection IB IG G (Bundle.Trivial B G) ≃ GaugePotential IB IG B G`.
- `GaugeTheory.GaugePotential.instMulActionSmoothMap` and
  `GaugeTheory.GaugePotential.smul_form` : active gauge action `A ↦ Ad_U A - U^* θ_R` on
  smooth gauge potentials.
- `GaugeTheory.PrincipalConnection.trivialPotential_smul` : equivariance of `trivialPotential`
  under `smoothGaugeTransforms.trivialEquiv`.
- `GaugeTheory.GaugePotential.fieldStrength` : Yang–Mills field strength two-form on `B`,
  bundled as `GaugeTheory.FieldStrength`, defined as `σ₀^* Ω_{toPrincipalConnection A}`.
- `GaugeTheory.GaugePotential.fieldStrength_smul` : gauge covariance
  `(U • A).fieldStrength = U • A.fieldStrength`.
- `GaugeTheory.GaugePotential.fieldStrength_eq_mextDeriv_add_bracket` : local Yang–Mills
  formula `F_A(v, w) = dA(v, w) + ⁅A(v), A(w)⁆`.

## iii. Table of contents

- A. Smooth gauge transformations of the trivial bundle
- B. Smooth gauge potentials and trivial-bundle connections
- C. Active gauge action on potentials and the commuting square
- D. Field strength on the trivial bundle

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle DifferentialForm GroupLieAlgebra MulOpposite TauCeti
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
@[ext] structure GaugePotential where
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

/-- The zero gauge potential on `B`, corresponding to the canonical trivial connection on
`Bundle.Trivial B G`. -/
noncomputable instance GaugePotential.instZero : Zero (GaugePotential IB IG B G) where
  zero :=
    { form := fun _ => 0
      smooth := (contMDiff_mk_one_iff (I := IG) (G := G)).2 contMDiff_const }

@[simp]
lemma GaugePotential.zero_form (b : B) :
    (0 : GaugePotential IB IG B G).form b = 0 := rfl

/-- A gauge potential is a differentiable `GroupLieAlgebra`-valued `1`-form at every point of the
base manifold. -/
lemma GaugePotential.mdiffFormAt_form (A : GaugePotential IB IG B G) (b : B) :
    MDiffFormAt IB (ofLinear IB A.form) b :=
  mdiffFormAt_ofLinear_of_contMDiff_tangentSpace (n := ∞) (by simp) A.smooth b

/-- Restrict a principal connection on `Bundle.Trivial B G` to the canonical identity section
`b ↦ (b, 1)` to obtain a smooth gauge potential on `B`. -/
noncomputable def PrincipalConnection.trivialPotential
    (c : PrincipalConnection IB IG G (Bundle.Trivial B G)) :
    GaugePotential IB IG B G where
  form := c.pullbackPotential (PrincipalConnection.trivialIdentitySection B G)
  smooth := c.contMDiff_pullbackPotential
    (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G)

@[simp]
lemma PrincipalConnection.trivialPotential_form
    (c : PrincipalConnection IB IG G (Bundle.Trivial B G)) (b : B) (v : TangentSpace IB b) :
    c.trivialPotential.form b v =
      c.pullbackPotential (PrincipalConnection.trivialIdentitySection B G) b v := rfl

private lemma GaugePotential.form_proj_rightTranslation (A : GaugePotential IB IG B G)
    (p : ManifoldTotalSpace G (Bundle.Trivial B G)) (g : G) (v : TangentSpace (IB.prod IG) p) :
    let proj : ManifoldTotalSpace G (Bundle.Trivial B G) → B :=
      fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj
    A.form (proj (p <• g)) (mfderiv (IB.prod IG) IB proj (p <• g)
      (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v)) =
      A.form (proj p) (mfderiv (IB.prod IG) IB proj p v) := by
  intro proj
  have heq : proj ∘ (· <• g) = proj := by
    funext q
    simp [proj, ManifoldTotalSpace.homeomorph_symm_smul]
  have hR := (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).mdifferentiable (by simp) p
  have hproj := (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG)
    |>.mdifferentiable (by simp) (p <• g)
  have h := congrArg (fun f => A.form (f p) (mfderiv (IB.prod IG) IB f p v)) heq
  rw [mfderiv_comp_apply p hproj hR] at h
  exact h

/-- Reconstruct a principal connection on `Bundle.Trivial B G` from a smooth gauge potential `A` on
`B` via `ω_{(b, g)}(v, w) = Ad_{g⁻¹}(A_b v) + θ_L(g)(w)`. -/
noncomputable def GaugePotential.toPrincipalConnection (A : GaugePotential IB IG B G) :
    PrincipalConnection IB IG G (Bundle.Trivial B G) where
  form p :=
    ((adjoint IG ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2⁻¹).comp
      ((A.form ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj).comp
        (mfderiv (IB.prod IG) IB
          (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
            ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) p))) +
    (PrincipalConnection.trivial IB IG G B).form p
  vertical p X := by
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      PrincipalConnection.mfderiv_proj_fundamentalVectorField, map_zero, zero_add,
      PrincipalConnection.vertical]
  equivariant p g v := by
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
    rw [(PrincipalConnection.trivial IB IG G B).equivariant p g v,
      A.form_proj_rightTranslation p g v, PrincipalConnection.trivialSnd_smul G B p g,
      mul_inv_rev, adjoint_mul_apply IG (n := ∞) (by simp)]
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
lemma GaugePotential.toPrincipalConnection_form_apply
    (A : GaugePotential IB IG B G) (p : ManifoldTotalSpace G (Bundle.Trivial B G))
    (v : TangentSpace (IB.prod IG) p) :
    A.toPrincipalConnection.form p v =
      adjoint IG ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2⁻¹
        (A.form ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).proj
          (mfderiv (IB.prod IG) IB
            (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
              ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj) p v)) +
      (PrincipalConnection.trivial IB IG G B).form p v := rfl

@[simp]
lemma GaugePotential.toPrincipalConnection_zero :
    (0 : GaugePotential IB IG B G).toPrincipalConnection =
      PrincipalConnection.trivial IB IG G B := by
  ext p v
  simp [GaugePotential.toPrincipalConnection_form_apply]

@[simp]
lemma GaugePotential.trivialPotential_toPrincipalConnection
    (A : GaugePotential IB IG B G) :
    A.toPrincipalConnection.trivialPotential = A := by
  ext b v
  rw [PrincipalConnection.trivialPotential_form, PrincipalConnection.pullbackPotential_apply,
    GaugePotential.toPrincipalConnection_form_apply]
  have htriv : (PrincipalConnection.trivial IB IG G B).form
      (PrincipalConnection.trivialIdentitySection B G b)
      (mfderiv IB (IB.prod IG) (PrincipalConnection.trivialIdentitySection B G) b v) = 0 :=
    congrArg (fun L => L v) (PrincipalConnection.pullbackPotential_trivial_one IB IG G B b)
  rw [htriv, add_zero]
  have hsnd : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
      (PrincipalConnection.trivialIdentitySection B G b)).2 = 1 := by
    simp only [PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply]
  rw [hsnd, inv_one, adjoint_one IG (n := ∞) (by simp), ContinuousLinearMap.id_apply]
  let proj : ManifoldTotalSpace G (Bundle.Trivial B G) → B :=
    fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj
  have heq : proj ∘ PrincipalConnection.trivialIdentitySection B G = id := by
    funext x
    simp [proj, PrincipalConnection.trivialIdentitySection]
  have hsec := (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G)
    |>.mdifferentiable (by simp) b
  have hproj := (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG)
    |>.mdifferentiable (by simp) (PrincipalConnection.trivialIdentitySection B G b)
  have h := congrArg (fun f => A.form (f b) (mfderiv IB IB f b v)) heq
  rw [mfderiv_comp_apply b hproj hsec, mfderiv_id] at h
  exact h

@[simp]
lemma PrincipalConnection.toPrincipalConnection_trivialPotential
    (c : PrincipalConnection IB IG G (Bundle.Trivial B G)) :
    c.trivialPotential.toPrincipalConnection = c := by
  ext p v
  rw [GaugePotential.toPrincipalConnection_form_apply]
  let proj : ManifoldTotalSpace G (Bundle.Trivial B G) → B :=
    fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).proj
  let snd : ManifoldTotalSpace G (Bundle.Trivial B G) → G :=
    fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2
  let σ₀ := PrincipalConnection.trivialIdentitySection B G
  have hid : (fun q => (σ₀ ∘ proj) q <• snd q) = id := by
    funext q
    obtain ⟨⟨b, g⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective q
    simp only [Function.comp_apply, id_eq, σ₀, proj, snd,
      PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply]
    change op g • ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩ = _
    rw [ManifoldTotalSpace.smul_homeomorph]
    exact congrArg (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G))
      (TotalSpace.ext rfl (by simp))
  have hproj : ContMDiff (IB.prod IG) IB ∞ proj :=
    ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG
  have hsec := PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G
  have h := c.pullbackPotential_smul (hsec.comp hproj)
    (PrincipalConnection.contMDiff_trivialSnd IB IG G B) p v
  rw [hid, pullbackPotential_apply, mfderiv_id, pullbackPotential_apply,
    mfderiv_comp_apply p (hsec.mdifferentiable (by simp) _)
      (hproj.mdifferentiable (by simp) p)] at h
  exact h.symm

/-- Equivalence between smooth principal connections on `Bundle.Trivial B G` and smooth
`GroupLieAlgebra IG G`-valued one-forms on `B`. -/
noncomputable def PrincipalConnection.trivialPotentialEquiv :
    PrincipalConnection IB IG G (Bundle.Trivial B G) ≃ GaugePotential IB IG B G where
  toFun := PrincipalConnection.trivialPotential
  invFun := GaugePotential.toPrincipalConnection
  left_inv := PrincipalConnection.toPrincipalConnection_trivialPotential
  right_inv := GaugePotential.trivialPotential_toPrincipalConnection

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
noncomputable instance GaugePotential.instSMulSmoothMap :
    SMul C^∞⟮IB, B; IG, G⟯ (GaugePotential IB IG B G) where
  smul U A := (smoothGaugeTransforms.trivialEquiv.symm U • A.toPrincipalConnection).trivialPotential

/-- The active gauge action of `C^∞⟮IB, B; IG, G⟯` on smooth gauge potentials is a group action. -/
noncomputable instance GaugePotential.instMulActionSmoothMap :
    MulAction C^∞⟮IB, B; IG, G⟯ (GaugePotential IB IG B G) where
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
lemma GaugePotential.toPrincipalConnection_smul
    (U : C^∞⟮IB, B; IG, G⟯) (A : GaugePotential IB IG B G) :
    (U • A).toPrincipalConnection =
      smoothGaugeTransforms.trivialEquiv.symm U • A.toPrincipalConnection := by
  apply PrincipalConnection.trivialPotentialEquiv.injective
  change (U • A).toPrincipalConnection.trivialPotential =
    (smoothGaugeTransforms.trivialEquiv.symm U • A.toPrincipalConnection).trivialPotential
  rw [GaugePotential.trivialPotential_toPrincipalConnection]
  rfl

/-- **Explicit active gauge transformation law on potentials:**
`(U • A)_b(v) = Ad_{U b}(A_b v) - θ_R(U b)(dU_b v)`. -/
lemma GaugePotential.smul_form (U : C^∞⟮IB, B; IG, G⟯) (A : GaugePotential IB IG B G)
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
      GaugePotential.trivialPotential_toPrincipalConnection]
  rw [hA]

end GaugeAction

/-!
## D. Field strength on the trivial bundle
-/

section FieldStrength

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- The Yang–Mills field strength of a smooth gauge potential, obtained by pulling the curvature of
the corresponding trivial-bundle connection back along the identity section. -/
noncomputable def GaugePotential.fieldStrength (A : GaugePotential IB IG B G) :
    FieldStrength IB IG B G :=
  A.toPrincipalConnection.pullbackCurvature (PrincipalConnection.trivialIdentitySection B G)

/-- The field strength of the zero gauge potential vanishes identically. -/
@[simp]
lemma GaugePotential.fieldStrength_zero :
    (0 : GaugePotential IB IG B G).fieldStrength = 0 := by
  ext b v
  rw [GaugePotential.fieldStrength, GaugePotential.toPrincipalConnection_zero,
    PrincipalConnection.pullbackCurvature_form_apply, PrincipalConnection.curvature_trivial]; rfl

/-- The field strength on a trivial bundle transforms covariantly under smooth gauge
transformations. -/
lemma GaugePotential.fieldStrength_smul [IsTopologicalGroup G]
    (U : C^∞⟮IB, B; IG, G⟯) (A : GaugePotential IB IG B G) :
    (U • A).fieldStrength = U • A.fieldStrength := by
  ext b v
  let f := smoothGaugeTransforms.trivialEquiv.symm U
  have hU : f.1.toEquivariantMap ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm
      (PrincipalConnection.trivialIdentitySection B G b)) = U b := by
    simp only [PrincipalConnection.trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply, smoothGaugeTransforms.toEquivariantMap_one]
    exact congrArg (fun φ : C^∞⟮IB, B; IG, G⟯ => φ b) (MulEquiv.apply_symm_apply _ U)
  rw [GaugePotential.fieldStrength, GaugePotential.toPrincipalConnection_smul,
    FieldStrength.smul_form]
  have h := A.toPrincipalConnection.pullbackCurvature_smul_gauge f
    (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G) b v
  rwa [hU] at h

/-- Any gauge transform of the zero potential has vanishing field strength. -/
@[simp]
lemma GaugePotential.fieldStrength_pureGauge [IsTopologicalGroup G] (U : C^∞⟮IB, B; IG, G⟯) :
    (U • (0 : GaugePotential IB IG B G)).fieldStrength = 0 := by
  rw [GaugePotential.fieldStrength_smul, GaugePotential.fieldStrength_zero]
  ext x v; simp

/-- The local Yang–Mills formula expresses the field strength as the exterior derivative of the
gauge potential plus the Lie bracket of its values. -/
lemma GaugePotential.fieldStrength_eq_mextDeriv_add_bracket
    (A : GaugePotential IB IG B G) (b : B) (v w : TangentSpace IB b) :
    A.fieldStrength.form b ![v, w] =
      mextDeriv IB (ofLinear IB A.form) b ![v, w] + ⁅A.form b v, A.form b w⁆ := by
  have h := A.toPrincipalConnection.pullbackCurvature_eq_mextDeriv_add_bracket
    (PrincipalConnection.contMDiff_trivialIdentitySection IB IG B G) b v w
  have hpot : A.toPrincipalConnection.pullbackPotential
      (PrincipalConnection.trivialIdentitySection B G) = A.form :=
    congrArg GaugePotential.form (GaugePotential.trivialPotential_toPrincipalConnection A)
  simpa [GaugePotential.fieldStrength, hpot] using h

end FieldStrength

end GaugeTheory
