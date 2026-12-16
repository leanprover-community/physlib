/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalConnection.Basic

/-!
# Smooth gauge transformations and their action on principal connections

Smooth gauge transformations of a smooth principal `G`-bundle, their group structure via the
smooth division map, and their left action on principal connections by inverse pullback.

## i. Overview

A smooth gauge transformation (`SmoothGaugeTransform IB IG G P`) of a smooth principal `G`-bundle
`P → B` is a `C^∞`, fibre-preserving map of `TotalSpace G P` that commutes with the right action
of `G`. Just as in the topological setting, each smooth gauge transformation `f` is uniquely
determined by the map `f.toEquivariantMap : TotalSpace G P → G` sending `p` to the unique group
element carrying `p` to `f p`. By `ContMDiffPrincipalBundle.contMDiff_division`, this map is
`C^∞` and adjoint-equivariant (`φ (p <• g) = g⁻¹ * φ p * g`), so `f⁻¹` is automatically `C^∞`
and `SmoothGaugeTransform IB IG G P` forms a group under composition.

Smooth gauge transformations act on the left on `PrincipalConnection IB IG G P` by inverse
pullback: `(f • c).form p = (c.form (f⁻¹ p)).comp (mfderiv (IB.prod IG) (IB.prod IG) f⁻¹ p)`.
This gives a `MulAction (SmoothGaugeTransform IB IG G P) (PrincipalConnection IB IG G P)`.

## ii. Key results

- `SmoothGaugeTransform` : smooth, fibre-preserving, `G`-equivariant maps of a smooth principal
  bundle.
- `SmoothGaugeTransform.toEquivariantMap` and `SmoothGaugeTransform.ofEquivariantMap` :
  correspondence with smooth adjoint-equivariant maps `TotalSpace G P → G`.
- `SmoothGaugeTransform.instGroup` : group structure on smooth gauge transformations.
- `SmoothGaugeTransform.instMulActionPrincipalConnection` : left action of smooth gauge
  transformations on principal connections by inverse pullback.

## iii. Table of contents

- A. Smooth gauge transformations
- B. Correspondence with smooth adjoint-equivariant maps and group structure
- C. Gauge action on principal connections

## iv. References

* None.
-/

@[expose] public section

open Bundle ContMDiffPrincipalBundle MulOpposite TauCeti
open scoped ContDiff ContMDiffPrincipalBundle Manifold RightActions

/-!
## A. Smooth gauge transformations
-/

section Def

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- A smooth gauge transformation of a smooth principal `G`-bundle `P → B`: a `C^∞`,
fibre-preserving map of `TotalSpace G P` that commutes with the right action of `G`. -/
structure SmoothGaugeTransform where
  /-- The underlying map on the total space. -/
  toFun : TotalSpace G P → TotalSpace G P
  /-- The map is smooth. -/
  contMDiff_toFun : ContMDiff (IB.prod IG) (IB.prod IG) ∞ toFun
  /-- The map preserves fibres. -/
  proj_toFun : ∀ p, (toFun p).proj = p.proj
  /-- The map commutes with the right action of `G`. -/
  map_op_smul' : ∀ p (g : G), toFun (p <• g) = toFun p <• g

end Def

namespace SmoothGaugeTransform

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]

instance instFunLike :
    FunLike (SmoothGaugeTransform IB IG G P) (TotalSpace G P) (TotalSpace G P) where
  coe := toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

@[ext]
lemma ext {f₁ f₂ : SmoothGaugeTransform IB IG G P} (h : ∀ p, f₁ p = f₂ p) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp]
lemma proj_apply (f : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) :
    (f p).proj = p.proj :=
  f.proj_toFun p

@[simp]
lemma map_op_smul (f : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) (g : G) :
    f (p <• g) = f p <• g :=
  f.map_op_smul' p g

/-- The fibrewise action of a smooth gauge transformation `f` on `P b`. -/
def fiberMap (f : SmoothGaugeTransform IB IG G P) (b : B) (p : P b) : P b :=
  cast (congrArg P (f.proj_toFun ⟨b, p⟩)) (f ⟨b, p⟩).snd

lemma mk_fiberMap (f : SmoothGaugeTransform IB IG G P) (b : B) (p : P b) :
    (⟨b, f.fiberMap b p⟩ : TotalSpace G P) = f ⟨b, p⟩ :=
  TotalSpace.ext (f.proj_toFun ⟨b, p⟩).symm (cast_heq _ _)

/-!
## B. Correspondence with smooth adjoint-equivariant maps and group structure
-/

section EquivariantMap

variable [PrincipalBundle G P]

/-- The adjoint-equivariant map `TotalSpace G P → G` associated to a smooth gauge transformation
`f`, sending `p` to the unique group element carrying `p` to `f p`. -/
noncomputable def toEquivariantMap (f : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) : G :=
  PrincipalBundle.division G p.snd (f.fiberMap p.proj p.snd)

@[simp]
lemma op_smul_toEquivariantMap (f : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) :
    p <• f.toEquivariantMap p = f p := by
  obtain ⟨b, x⟩ := p
  exact (congrArg (TotalSpace.mk b) (PrincipalBundle.smul_division x (f.fiberMap b x))).trans
    (f.mk_fiberMap b x)

lemma toEquivariantMap_eq_iff (f : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) (g : G) :
    f.toEquivariantMap p = g ↔ p <• g = f p := by
  refine ⟨fun h => h ▸ f.op_smul_toEquivariantMap p, fun h => ?_⟩
  obtain ⟨b, x⟩ := p
  exact PrincipalBundle.division_eq_iff.2 <|
    TotalSpace.mk_injective b (h.trans (f.mk_fiberMap b x).symm)

lemma toEquivariantMap_op_smul (f : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) (g : G) :
    f.toEquivariantMap (p <• g) = g⁻¹ * f.toEquivariantMap p * g := by
  rw [toEquivariantMap_eq_iff]
  calc (p <• g) <• (g⁻¹ * f.toEquivariantMap p * g)
      = p <• (g * (g⁻¹ * f.toEquivariantMap p * g)) := by
        rw [← mul_smul, ← MulOpposite.op_mul]
    _ = p <• (f.toEquivariantMap p * g) := by simp [mul_assoc]
    _ = (p <• f.toEquivariantMap p) <• g := by
        rw [← mul_smul, ← MulOpposite.op_mul]
    _ = f (p <• g) := by simp

end EquivariantMap

section GroupStructure

variable [LieGroup IG ∞ G] [IsManifold IB ∞ B] [PrincipalBundle G P]
  [ContMDiffPrincipalBundle IB IG ∞ G P]

/-- The adjoint-equivariant map associated to a smooth gauge transformation is smooth. -/
lemma contMDiff_toEquivariantMap (f : SmoothGaugeTransform IB IG G P) :
    ContMDiff (IB.prod IG) IG ∞ f.toEquivariantMap := by
  refine contMDiff_division (IM := IB.prod IG) (IB := IB) (IG := IG) (n := ∞)
    (f := TotalSpace.proj) (p := fun z => z.snd) (q := fun z => f.fiberMap z.proj z.snd)
    contMDiff_id ?_
  have hfun : (fun z : TotalSpace G P => TotalSpace.mk' G z.proj (f.fiberMap z.proj z.snd)) =
      f := by
    funext ⟨b, x⟩; exact f.mk_fiberMap b x
  rw [hfun]
  exact f.contMDiff_toFun

/-- A smooth adjoint-equivariant map `φ : TotalSpace G P → G` defines a smooth gauge
transformation `p ↦ p <• φ p`. -/
def ofEquivariantMap (φ : TotalSpace G P → G) (hφ : ContMDiff (IB.prod IG) IG ∞ φ)
    (hφ_conj : ∀ p (g : G), φ (p <• g) = g⁻¹ * φ p * g) : SmoothGaugeTransform IB IG G P where
  toFun p := p <• φ p
  contMDiff_toFun :=
    (contMDiff_rightAction (IB := IB) (IG := IG) (n := ∞) (P := P)).comp (contMDiff_id.prodMk hφ)
  proj_toFun _ := rfl
  map_op_smul' p g := by
    rw [hφ_conj, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul]
    simp [mul_assoc]

/-- Smooth gauge transformations of a smooth principal `G`-bundle form a group under
composition. -/
noncomputable instance instGroup : Group (SmoothGaugeTransform IB IG G P) where
  one :=
    { toFun := id
      contMDiff_toFun := contMDiff_id
      proj_toFun := fun _ => rfl
      map_op_smul' := fun _ _ => rfl }
  mul f₁ f₂ :=
    { toFun := f₁ ∘ f₂
      contMDiff_toFun := f₁.contMDiff_toFun.comp f₂.contMDiff_toFun
      proj_toFun := fun p => (f₁.proj_toFun (f₂ p)).trans (f₂.proj_toFun p)
      map_op_smul' := fun p g => by simp }
  inv f := ofEquivariantMap (fun p => (f.toEquivariantMap p)⁻¹)
    f.contMDiff_toEquivariantMap.inv fun p g => by
      rw [f.toEquivariantMap_op_smul]
      group
  mul_assoc _ _ _ := ext fun _ => rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  inv_mul_cancel f := ext fun p => by
    change f p <• (f.toEquivariantMap (f p))⁻¹ = p
    have h : f.toEquivariantMap (f p) = f.toEquivariantMap p := by
      conv_lhs => rw [← f.op_smul_toEquivariantMap p]
      rw [f.toEquivariantMap_op_smul]
      group
    rw [h, ← f.op_smul_toEquivariantMap p, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
      MulOpposite.op_one, one_smul]

@[simp]
lemma one_apply (p : TotalSpace G P) : (1 : SmoothGaugeTransform IB IG G P) p = p := rfl

@[simp]
lemma mul_apply (f₁ f₂ : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) :
    (f₁ * f₂) p = f₁ (f₂ p) := rfl

@[simp]
lemma inv_apply_self (f : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) :
    f⁻¹ (f p) = p :=
  congrArg (fun g : SmoothGaugeTransform IB IG G P => g p) (inv_mul_cancel f)

@[simp]
lemma apply_inv_self (f : SmoothGaugeTransform IB IG G P) (p : TotalSpace G P) :
    f (f⁻¹ p) = p :=
  congrArg (fun g : SmoothGaugeTransform IB IG G P => g p) (mul_inv_cancel f)

/-!
## C. Gauge action on principal connections
-/

/-- Smooth gauge transformations act on principal connections on the left by inverse pullback:
`f • c = (f⁻¹)^* c`. -/
noncomputable instance instSMulPrincipalConnection :
    SMul (SmoothGaugeTransform IB IG G P) (PrincipalConnection IB IG G P) where
  smul f c := c.pullback (⇑f⁻¹) f⁻¹.contMDiff_toFun f⁻¹.map_op_smul

@[simp]
lemma smul_form_apply (f : SmoothGaugeTransform IB IG G P)
    (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    (f • c).form p v =
      c.form (f⁻¹ p) (mfderiv (IB.prod IG) (IB.prod IG) (⇑f⁻¹) p v) := rfl

/-- Evaluating the transformed connection `f • c` on the pushforward velocity `df_p(v)` recovers
`c_p(v)`. -/
lemma smul_form_mfderiv (f : SmoothGaugeTransform IB IG G P)
    (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    (f • c).form (f p) (mfderiv (IB.prod IG) (IB.prod IG) f p v) = c.form p v := by
  rw [smul_form_apply]
  have hf : MDifferentiableAt (IB.prod IG) (IB.prod IG) f p :=
    f.contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp)
  have hfinv : MDifferentiableAt (IB.prod IG) (IB.prod IG) (⇑f⁻¹) (f p) :=
    f⁻¹.contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp_eq : (⇑f⁻¹ : TotalSpace G P → TotalSpace G P) ∘ f = id := by
    funext q; exact f.inv_apply_self q
  have hcomp := hfinv.hasMFDerivAt.comp p hf.hasMFDerivAt
  have huniq := (hcomp.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans
    (hasMFDerivAt_id (I := IB.prod IG) p).mfderiv
  have huniqV := congrArg (fun L => L v) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe] at huniqV
  have hfp : f⁻¹ (f p) = p := f.inv_apply_self p
  generalize mfderiv (IB.prod IG) (IB.prod IG) (⇑f⁻¹) (f p)
    (mfderiv (IB.prod IG) (IB.prod IG) f p v) = w at huniqV ⊢
  revert w huniqV
  generalize f⁻¹ (f p) = q at hfp ⊢
  subst hfp
  intro w huniqV
  exact congrArg (c.form q) huniqV

/-- The inverse-pullback action of smooth gauge transformations on principal connections is a
group action. -/
noncomputable instance instMulActionPrincipalConnection :
    MulAction (SmoothGaugeTransform IB IG G P) (PrincipalConnection IB IG G P) where
  one_smul c := by
    ext p v
    rw [smul_form_apply, inv_one]
    change c.form p (mfderiv (IB.prod IG) (IB.prod IG) id p v) = c.form p v
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
  mul_smul f₁ f₂ c := by
    ext p v
    rw [smul_form_apply, smul_form_apply, smul_form_apply]
    have hinv : ((f₁ * f₂)⁻¹ : SmoothGaugeTransform IB IG G P) = f₂⁻¹ * f₁⁻¹ :=
      mul_inv_rev f₁ f₂
    rw [hinv]
    have hf₁ : MDifferentiableAt (IB.prod IG) (IB.prod IG) (⇑f₁⁻¹) p :=
      f₁⁻¹.contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp)
    have hf₂ : MDifferentiableAt (IB.prod IG) (IB.prod IG) (⇑f₂⁻¹) (f₁⁻¹ p) :=
      f₂⁻¹.contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp)
    exact congrArg (c.form (f₂⁻¹ (f₁⁻¹ p))) (mfderiv_comp_apply p hf₂ hf₁ v)

end GroupStructure

end SmoothGaugeTransform
