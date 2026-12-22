/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import PhyslibAlpha.Mathematics.TauCeti.Topology.FiberBundle.Principal.Basic
public import Mathlib.Tactic.Linter.Style

/-!
# Gauge transformations of principal bundles

Gauge transformations of an arbitrary principal `G`-bundle for a topological group `G`, their
identification with adjoint-equivariant maps to `G`, their group structure, and their
specialization to the trivial bundle `B × G`.

## i. Overview

Geometrically, a gauge theory with structure group `G` over a base space `B` is described by a
principal `G`-bundle `P → B`, formalized using `TauCeti.PrincipalBundle G P`. A *gauge
transformation* of `P` is a continuous, fiber-preserving map of the total space that commutes
with the right action of `G` (`GaugeTheory.GaugeTransform`).

Because each fiber of a principal bundle is a `G`-torsor, any gauge transformation `f` is uniquely
determined by the continuous map `f.toEquivariantMap : TotalSpace G P → G` defined via
`TauCeti.PrincipalBundle.division`, sending `z` to the unique group element carrying `z` to `f z`.
This map is adjoint-equivariant, `φ (z <• g) = g⁻¹ * φ z * g`, and conversely every continuous
adjoint-equivariant map defines a gauge transformation. From this correspondence, every gauge
transformation automatically has a continuous inverse, so `GaugeTheory.GaugeTransform G P` forms a
group acting by homeomorphisms on the total space.

On the trivial bundle `Bundle.Trivial B G`, `GaugeTheory.GaugeTransform.trivialEquiv` identifies
gauge transformations with continuous maps `C(B, G)` under pointwise multiplication.

## ii. Key results

- `GaugeTheory.GaugeTransform` : continuous, fiber-preserving, `G`-equivariant maps of a
  principal `G`-bundle.
- `GaugeTheory.GaugeTransform.toEquivariantMap` : the continuous adjoint-equivariant map
  `TotalSpace G P → G` associated to a gauge transformation via `TauCeti.PrincipalBundle.division`.
- `GaugeTheory.GaugeTransform.ofEquivariantMap` : the gauge transformation determined by a
  continuous adjoint-equivariant map.
- `GaugeTheory.GaugeTransform.instGroup` : the group structure on gauge transformations.
- `GaugeTheory.GaugeTransform.toHomeomorph` : every gauge transformation is a homeomorphism of
  the total space.
- `GaugeTheory.GaugeTransform.ofContinuousMap` and `GaugeTheory.GaugeTransform.trivialEquiv` :
  the group isomorphism between gauge transformations of `Bundle.Trivial B G` and `C(B, G)`.

## iii. Table of contents

- A. Gauge transformations of a principal bundle
- B. Correspondence with adjoint-equivariant maps
- C. The gauge group structure
- D. Specialization to the trivial principal bundle

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle TauCeti
open scoped RightActions

namespace GaugeTheory

/-!
## A. Gauge transformations of a principal bundle
-/

/-- A gauge transformation of a principal `G`-bundle `P → B`: a continuous, fiber-preserving map
of the total space that commutes with the right action of `G`. -/
structure GaugeTransform (G : Type*) [Group G] [TopologicalSpace G]
    {B : Type*} [TopologicalSpace B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] where
  /-- The underlying map on the total space. -/
  toFun : TotalSpace G P → TotalSpace G P
  /-- The map is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The map preserves fibers. -/
  proj_toFun : ∀ z, (toFun z).proj = z.proj
  /-- The map commutes with the right action of `G`. -/
  map_op_smul' : ∀ z (g : G), toFun (z <• g) = toFun z <• g

namespace GaugeTransform

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B : Type*} [TopologicalSpace B] {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

instance instFunLike :
    FunLike (GaugeTransform G P) (TotalSpace G P) (TotalSpace G P) where
  coe := toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

@[ext]
lemma ext {f₁ f₂ : GaugeTransform G P} (h : ∀ z, f₁ z = f₂ z) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- A gauge transformation is continuous. -/
lemma continuous (f : GaugeTransform G P) : Continuous f :=
  f.continuous_toFun

@[simp]
lemma proj_apply (f : GaugeTransform G P) (z : TotalSpace G P) :
    (f z).proj = z.proj :=
  f.proj_toFun z

@[simp]
lemma map_op_smul (f : GaugeTransform G P) (z : TotalSpace G P) (g : G) :
    f (z <• g) = f z <• g :=
  f.map_op_smul' z g

/-- The fiberwise action of a gauge transformation `f` on the fiber `P b`. -/
def fiberMap (f : GaugeTransform G P) (b : B) (p : P b) : P b :=
  cast (congrArg P (f.proj_toFun ⟨b, p⟩)) (f ⟨b, p⟩).snd

lemma mk_fiberMap (f : GaugeTransform G P) (b : B) (p : P b) :
    (⟨b, f.fiberMap b p⟩ : TotalSpace G P) = f ⟨b, p⟩ :=
  TotalSpace.ext (f.proj_toFun ⟨b, p⟩).symm (cast_heq _ _)

/-!
## B. Correspondence with adjoint-equivariant maps
-/

/-- The map `TotalSpace G P → G` associated to a gauge transformation `f`, sending `z` to the
unique element of `G` carrying `z` to `f z`. -/
noncomputable def toEquivariantMap (f : GaugeTransform G P) (z : TotalSpace G P) : G :=
  PrincipalBundle.division G z.snd (f.fiberMap z.proj z.snd)

/-- Acting on `z` on the right by `f.toEquivariantMap z` recovers `f z`. -/
@[simp]
lemma op_smul_toEquivariantMap (f : GaugeTransform G P) (z : TotalSpace G P) :
    z <• f.toEquivariantMap z = f z := by
  obtain ⟨b, p⟩ := z
  exact (congrArg (TotalSpace.mk b) (PrincipalBundle.smul_division p (f.fiberMap b p))).trans
    (f.mk_fiberMap b p)

/-- Characterization of `f.toEquivariantMap z`: it is the unique `g` with `z <• g = f z`. -/
lemma toEquivariantMap_eq_iff (f : GaugeTransform G P) (z : TotalSpace G P) (g : G) :
    f.toEquivariantMap z = g ↔ z <• g = f z := by
  refine ⟨fun h => h ▸ f.op_smul_toEquivariantMap z, fun h => ?_⟩
  obtain ⟨b, p⟩ := z
  refine PrincipalBundle.division_eq_iff.2 ?_
  exact TotalSpace.mk_injective b (h.trans (f.mk_fiberMap b p).symm)

/-- The map `f.toEquivariantMap` is adjoint-equivariant: `φ (z <• g) = g⁻¹ * φ z * g`. -/
lemma toEquivariantMap_op_smul (f : GaugeTransform G P) (z : TotalSpace G P) (g : G) :
    f.toEquivariantMap (z <• g) = g⁻¹ * f.toEquivariantMap z * g := by
  rw [toEquivariantMap_eq_iff]
  calc (z <• g) <• (g⁻¹ * f.toEquivariantMap z * g)
      = z <• (g * (g⁻¹ * f.toEquivariantMap z * g)) := by
        rw [← mul_smul, ← MulOpposite.op_mul]
    _ = z <• (f.toEquivariantMap z * g) := by simp [mul_assoc]
    _ = (z <• f.toEquivariantMap z) <• g := by
        rw [← mul_smul, ← MulOpposite.op_mul]
    _ = f (z <• g) := by simp

section TopologicalGroup

variable [IsTopologicalGroup G]

/-- The adjoint-equivariant map associated to a gauge transformation is continuous. -/
lemma continuous_toEquivariantMap (f : GaugeTransform G P) :
    Continuous f.toEquivariantMap := by
  refine Continuous.division (f := TotalSpace.proj) (p := fun z => z.snd)
    (q := fun z => f.fiberMap z.proj z.snd) continuous_id ?_
  have hfun : (fun z : TotalSpace G P =>
      TotalSpace.mk' G z.proj (f.fiberMap z.proj z.snd)) = f := by
    funext ⟨b, p⟩
    exact f.mk_fiberMap b p
  rw [hfun]
  exact f.continuous_toFun

/-- A continuous adjoint-equivariant map `φ : TotalSpace G P → G` defines a gauge transformation
`z ↦ z <• φ z`. -/
def ofEquivariantMap (φ : TotalSpace G P → G) (hφ_cont : Continuous φ)
    (hφ_conj : ∀ z (g : G), φ (z <• g) = g⁻¹ * φ z * g) : GaugeTransform G P where
  toFun z := z <• φ z
  continuous_toFun := Continuous.totalSpaceMk_smul continuous_id hφ_cont
  proj_toFun _ := rfl
  map_op_smul' z g := by
    rw [hφ_conj, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul]
    simp [mul_assoc]

@[simp]
lemma ofEquivariantMap_apply (φ : TotalSpace G P → G) (hφ_cont : Continuous φ)
    (hφ_conj : ∀ z (g : G), φ (z <• g) = g⁻¹ * φ z * g) (z : TotalSpace G P) :
    ofEquivariantMap φ hφ_cont hφ_conj z = z <• φ z := rfl

@[simp]
lemma ofEquivariantMap_toEquivariantMap (f : GaugeTransform G P) :
    ofEquivariantMap f.toEquivariantMap f.continuous_toEquivariantMap f.toEquivariantMap_op_smul =
      f :=
  GaugeTransform.ext fun z => by simp

@[simp]
lemma toEquivariantMap_ofEquivariantMap (φ : TotalSpace G P → G) (hφ_cont : Continuous φ)
    (hφ_conj : ∀ z (g : G), φ (z <• g) = g⁻¹ * φ z * g) :
    (ofEquivariantMap φ hφ_cont hφ_conj).toEquivariantMap = φ := by
  funext z
  rw [toEquivariantMap_eq_iff, ofEquivariantMap_apply]

/-!
## C. The gauge group structure
-/

/-- Gauge transformations of a principal `G`-bundle form a group under composition, with inverses
constructed via the adjoint-equivariant map. -/
noncomputable instance instGroup : Group (GaugeTransform G P) where
  one :=
    { toFun := id
      continuous_toFun := continuous_id
      proj_toFun := fun _ => rfl
      map_op_smul' := fun _ _ => rfl }
  mul f₁ f₂ :=
    { toFun := f₁ ∘ f₂
      continuous_toFun := f₁.continuous_toFun.comp f₂.continuous_toFun
      proj_toFun := fun z => (f₁.proj_toFun (f₂ z)).trans (f₂.proj_toFun z)
      map_op_smul' := fun z g => by simp }
  inv f := ofEquivariantMap (fun z => (f.toEquivariantMap z)⁻¹)
    f.continuous_toEquivariantMap.inv fun z g => by
      rw [f.toEquivariantMap_op_smul]
      simp [mul_assoc]
  mul_assoc _ _ _ := GaugeTransform.ext fun _ => rfl
  one_mul _ := GaugeTransform.ext fun _ => rfl
  mul_one _ := GaugeTransform.ext fun _ => rfl
  inv_mul_cancel f := GaugeTransform.ext fun z => by
    change f z <• (f.toEquivariantMap (f z))⁻¹ = z
    have h : f.toEquivariantMap (f z) = f.toEquivariantMap z := by
      conv_lhs => rw [← f.op_smul_toEquivariantMap z]
      rw [f.toEquivariantMap_op_smul]
      simp
    rw [h, ← f.op_smul_toEquivariantMap z, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
      MulOpposite.op_one, one_smul]

@[simp]
lemma one_apply (z : TotalSpace G P) : (1 : GaugeTransform G P) z = z := rfl

@[simp]
lemma mul_apply (f₁ f₂ : GaugeTransform G P) (z : TotalSpace G P) :
    (f₁ * f₂) z = f₁ (f₂ z) := rfl

@[simp]
lemma inv_apply (f : GaugeTransform G P) (z : TotalSpace G P) :
    f⁻¹ z = z <• (f.toEquivariantMap z)⁻¹ := rfl

lemma inv_apply_self (f : GaugeTransform G P) (z : TotalSpace G P) :
    f⁻¹ (f z) = z :=
  congrArg (fun g : GaugeTransform G P => g z) (inv_mul_cancel f)

lemma apply_inv_self (f : GaugeTransform G P) (z : TotalSpace G P) :
    f (f⁻¹ z) = z :=
  congrArg (fun g : GaugeTransform G P => g z) (mul_inv_cancel f)

/-- The equivariant map of a composition of gauge transformations is the pointwise product. -/
lemma toEquivariantMap_mul (f₁ f₂ : GaugeTransform G P) (z : TotalSpace G P) :
    (f₁ * f₂).toEquivariantMap z = f₁.toEquivariantMap z * f₂.toEquivariantMap z := by
  rw [toEquivariantMap_eq_iff, mul_apply]
  calc z <• (f₁.toEquivariantMap z * f₂.toEquivariantMap z)
      = (z <• f₁.toEquivariantMap z) <• f₂.toEquivariantMap z := by
        rw [← mul_smul, ← MulOpposite.op_mul]
    _ = f₁ z <• f₂.toEquivariantMap z := by rw [f₁.op_smul_toEquivariantMap]
    _ = f₁ (z <• f₂.toEquivariantMap z) := (f₁.map_op_smul z _).symm
    _ = f₁ (f₂ z) := by rw [f₂.op_smul_toEquivariantMap]

/-- Every gauge transformation is a homeomorphism of the total space. -/
noncomputable def toHomeomorph (f : GaugeTransform G P) :
    TotalSpace G P ≃ₜ TotalSpace G P where
  toFun := f
  invFun := ⇑f⁻¹
  left_inv z := f.inv_apply_self z
  right_inv z := f.apply_inv_self z
  continuous_toFun := f.continuous
  continuous_invFun := f⁻¹.continuous

end TopologicalGroup

/-!
## D. Specialization to the trivial principal bundle
-/

section Trivial

variable [IsTopologicalGroup G]

/-- The gauge transformation of the trivial principal bundle `Bundle.Trivial B G` determined by a
continuous map `U : C(B, G)`, acting by left multiplication `(b, p) ↦ (b, U b * p)` in each
fiber. -/
def ofContinuousMap (U : C(B, G)) : GaugeTransform G (Bundle.Trivial B G) where
  toFun z := ⟨z.proj, U z.proj * z.snd⟩
  continuous_toFun := by
    let e := Trivial.homeomorphProd B G
    have h : Continuous fun z : TotalSpace G (Bundle.Trivial B G) =>
        ((e z).1, U (e z).1 * (e z).2) :=
      (continuous_fst.comp e.continuous).prodMk
        ((U.continuous.comp (continuous_fst.comp e.continuous)).mul
          (continuous_snd.comp e.continuous))
    exact e.symm.continuous.comp h
  proj_toFun _ := rfl
  map_op_smul' z g := by
    obtain ⟨b, p⟩ := z
    simp [mul_assoc]

@[simp]
lemma ofContinuousMap_apply (U : C(B, G)) (b : B) (p : G) :
    ofContinuousMap U (⟨b, p⟩ : TotalSpace G (Bundle.Trivial B G)) = ⟨b, U b * p⟩ := rfl

/-- The group isomorphism between gauge transformations of the trivial principal bundle
`Bundle.Trivial B G` and continuous maps `C(B, G)`. -/
noncomputable def trivialEquiv :
    GaugeTransform G (Bundle.Trivial B G) ≃* C(B, G) where
  toFun f :=
    { toFun := fun b => (f ⟨b, 1⟩).snd
      continuous_toFun := by
        let e := Trivial.homeomorphProd B G
        have hsec : Continuous fun b : B =>
            (⟨b, (1 : G)⟩ : TotalSpace G (Bundle.Trivial B G)) :=
          e.symm.continuous.comp (continuous_id.prodMk continuous_const)
        exact continuous_snd.comp (e.continuous.comp (f.continuous.comp hsec)) }
  invFun := ofContinuousMap
  left_inv f := GaugeTransform.ext fun ⟨b, p⟩ => by
    have h : (⟨b, p⟩ : TotalSpace G (Bundle.Trivial B G)) = ⟨b, 1⟩ <• p := by simp
    refine (TotalSpace.toProd B G).injective (Prod.ext (f.proj_apply ⟨b, p⟩).symm ?_)
    show (f ⟨b, 1⟩).snd * p = (f ⟨b, p⟩).snd
    rw [h, f.map_op_smul]
    simp
  right_inv U := ContinuousMap.ext fun b => by simp
  map_mul' f₁ f₂ := ContinuousMap.ext fun b => by
    change (f₁ (f₂ ⟨b, 1⟩)).snd = (f₁ ⟨b, 1⟩).snd * (f₂ ⟨b, 1⟩).snd
    have h : f₂ ⟨b, 1⟩ = (⟨b, 1⟩ : TotalSpace G (Bundle.Trivial B G)) <• (f₂ ⟨b, 1⟩).snd := by
      refine (TotalSpace.toProd B G).injective (Prod.ext (f₂.proj_apply ⟨b, 1⟩) ?_)
      simp
    rw [h, f₁.map_op_smul]
    simp

@[simp]
lemma trivialEquiv_apply (f : GaugeTransform G (Bundle.Trivial B G)) (b : B) :
    trivialEquiv f b = (f ⟨b, 1⟩).snd := rfl

@[simp]
lemma trivialEquiv_symm_apply (U : C(B, G)) :
    trivialEquiv.symm U = ofContinuousMap U := rfl

end Trivial

end GaugeTransform

end GaugeTheory
