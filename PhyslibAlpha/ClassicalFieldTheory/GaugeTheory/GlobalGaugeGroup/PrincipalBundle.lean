/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibAlpha.Mathematics.TauCeti.Topology.FiberBundle.Principal.Basic
/-!
# Principal bundles and gauge transformations

Gauge transformations of an arbitrary principal `G`-bundle for a global gauge group `G`, their
identification with adjoint-equivariant maps to `G`, and specialization to the trivial bundle over
Minkowski spacetime.

## i. Overview

Geometrically, a gauge theory with global gauge group `G` over a base space `B` is described by a
principal `G`-bundle `P → B`, formalized here using `TauCeti.PrincipalBundle G.toSubgroup P`.
A *gauge transformation* of `P` is a continuous, fiber-preserving map of the total space that
commutes with the right action of `G` (`GlobalGaugeGroup.GaugeTransform`).

Because each fiber of a principal bundle is a `G`-torsor, any gauge transformation `f` is uniquely
determined by the continuous map `f.toEquivariantMap : TotalSpace G.toSubgroup P → G.toSubgroup`
defined via `TauCeti.PrincipalBundle.division`, sending `z` to the unique group element carrying
`z` to `f z`. This map is adjoint-equivariant, `φ (z <• g) = g⁻¹ * φ z * g`, and conversely every
continuous adjoint-equivariant map defines a gauge transformation. From this correspondence, every
gauge transformation automatically has a continuous inverse, so `G.GaugeTransform P` forms a group
acting by homeomorphisms on the total space.

Minkowski spacetime `SpaceTime d` is contractible, so every principal `G`-bundle over it is
isomorphic to the canonical trivial bundle `G.TrivialBundle d := Bundle.Trivial (SpaceTime d)
G.toSubgroup` (which is principal by `TauCeti.PrincipalBundle.trivial`). On `G.TrivialBundle d`,
`GlobalGaugeGroup.GaugeTransform.trivialEquiv` identifies the group of gauge transformations with
the group `C(SpaceTime d, G.toSubgroup)` of continuous local gauge transformations.

## ii. Key results

- `GlobalGaugeGroup.GaugeTransform` : continuous, fiber-preserving, `G`-equivariant maps of a
  principal `G`-bundle.
- `GlobalGaugeGroup.GaugeTransform.toEquivariantMap` : the continuous adjoint-equivariant map
  `TotalSpace G.toSubgroup P → G.toSubgroup` associated to a gauge transformation via
  `TauCeti.PrincipalBundle.division`.
- `GlobalGaugeGroup.GaugeTransform.ofEquivariantMap` : the gauge transformation determined by a
  continuous adjoint-equivariant map.
- `GlobalGaugeGroup.GaugeTransform.instGroup` : the group structure on gauge transformations.
- `GlobalGaugeGroup.TrivialBundle` : the canonical trivial principal `G`-bundle over spacetime.
- `GlobalGaugeGroup.GaugeTransform.trivialEquiv` : the group isomorphism between gauge
  transformations of `G.TrivialBundle d` and continuous local gauge transformations
  `C(SpaceTime d, G.toSubgroup)`.

## iii. Table of contents

- A. Gauge transformations of a principal bundle
- B. Correspondence with adjoint-equivariant maps
- C. The gauge group structure
- D. The trivial principal bundle over spacetime

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 3, §3.2.
* M. J. D. Hamilton, *Mathematical Gauge Theory*, Universitext, Springer, 2017,
  Chapter 5, §5.1.
* M. Nakahara, *Geometry, Topology and Physics*, 2nd ed., Institute of Physics Publishing, 2003,
  Chapter 9 and Chapter 10, §10.5.

-/

@[expose] public section

open Bundle TauCeti
open scoped RightActions

namespace GlobalGaugeGroup

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-!

## A. Gauge transformations of a principal bundle

-/

/-- A gauge transformation of a principal `G`-bundle `P → B`: a continuous, fiber-preserving map
  of the total space that commutes with the right action of `G`. -/
structure GaugeTransform (G : GlobalGaugeGroup κ) {B : Type*} [TopologicalSpace B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G.toSubgroup P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G.toSubgroup P]
    [∀ b, MulAction G.toSubgroupᵐᵒᵖ (P b)] [PrincipalBundle G.toSubgroup P] where
  /-- The underlying map on the total space. -/
  toFun : TotalSpace G.toSubgroup P → TotalSpace G.toSubgroup P
  /-- The map is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The map preserves fibers. -/
  proj_toFun : ∀ z, (toFun z).proj = z.proj
  /-- The map commutes with the right action of `G`. -/
  map_op_smul' : ∀ z (g : G.toSubgroup), toFun (z <• g) = toFun z <• g

namespace GaugeTransform

variable {G : GlobalGaugeGroup κ} {B : Type*} [TopologicalSpace B] {P : B → Type*}
  [TopologicalSpace (TotalSpace G.toSubgroup P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G.toSubgroup P] [∀ b, MulAction G.toSubgroupᵐᵒᵖ (P b)]
  [PrincipalBundle G.toSubgroup P]

instance instFunLike :
    FunLike (G.GaugeTransform P) (TotalSpace G.toSubgroup P) (TotalSpace G.toSubgroup P) where
  coe := toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

@[ext]
lemma ext {f₁ f₂ : G.GaugeTransform P} (h : ∀ z, f₁ z = f₂ z) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- A gauge transformation is continuous. -/
lemma continuous (f : G.GaugeTransform P) : Continuous f :=
  f.continuous_toFun

@[simp]
lemma proj_apply (f : G.GaugeTransform P) (z : TotalSpace G.toSubgroup P) :
    (f z).proj = z.proj :=
  f.proj_toFun z

@[simp]
lemma map_op_smul (f : G.GaugeTransform P) (z : TotalSpace G.toSubgroup P) (g : G.toSubgroup) :
    f (z <• g) = f z <• g :=
  f.map_op_smul' z g

/-- The fiberwise action of a gauge transformation `f` on the fiber `P b`. -/
def fiberMap (f : G.GaugeTransform P) (b : B) (p : P b) : P b :=
  cast (congrArg P (f.proj_toFun ⟨b, p⟩)) (f ⟨b, p⟩).snd

lemma mk_fiberMap (f : G.GaugeTransform P) (b : B) (p : P b) :
    (⟨b, f.fiberMap b p⟩ : TotalSpace G.toSubgroup P) = f ⟨b, p⟩ :=
  TotalSpace.ext (f.proj_toFun ⟨b, p⟩).symm (cast_heq _ _)

/-!

## B. Correspondence with adjoint-equivariant maps

-/

/-- The map `TotalSpace G.toSubgroup P → G.toSubgroup` associated to a gauge transformation `f`,
  sending `z` to the unique element of `G` carrying `z` to `f z`. -/
noncomputable def toEquivariantMap (f : G.GaugeTransform P)
    (z : TotalSpace G.toSubgroup P) : G.toSubgroup :=
  PrincipalBundle.division G.toSubgroup z.snd (f.fiberMap z.proj z.snd)

/-- Acting on `z` on the right by `f.toEquivariantMap z` recovers `f z`. -/
@[simp]
lemma op_smul_toEquivariantMap (f : G.GaugeTransform P) (z : TotalSpace G.toSubgroup P) :
    z <• f.toEquivariantMap z = f z := by
  obtain ⟨b, p⟩ := z
  exact (congrArg (TotalSpace.mk b) (PrincipalBundle.smul_division p (f.fiberMap b p))).trans
    (f.mk_fiberMap b p)

/-- Characterization of `f.toEquivariantMap z`: it is the unique `g` with `z <• g = f z`. -/
lemma toEquivariantMap_eq_iff (f : G.GaugeTransform P) (z : TotalSpace G.toSubgroup P)
    (g : G.toSubgroup) :
    f.toEquivariantMap z = g ↔ z <• g = f z := by
  refine ⟨fun h => h ▸ f.op_smul_toEquivariantMap z, fun h => ?_⟩
  obtain ⟨b, p⟩ := z
  refine PrincipalBundle.division_eq_iff.2 ?_
  exact TotalSpace.mk_injective b (h.trans (f.mk_fiberMap b p).symm)

/-- The map `f.toEquivariantMap` is adjoint-equivariant: `φ (z <• g) = g⁻¹ * φ z * g`. -/
lemma toEquivariantMap_op_smul (f : G.GaugeTransform P) (z : TotalSpace G.toSubgroup P)
    (g : G.toSubgroup) :
    f.toEquivariantMap (z <• g) = g⁻¹ * f.toEquivariantMap z * g := by
  rw [toEquivariantMap_eq_iff]
  calc (z <• g) <• (g⁻¹ * f.toEquivariantMap z * g)
      = z <• (g * (g⁻¹ * f.toEquivariantMap z * g)) := by
        rw [← mul_smul, ← MulOpposite.op_mul]
    _ = z <• (f.toEquivariantMap z * g) := by simp [mul_assoc]
    _ = (z <• f.toEquivariantMap z) <• g := by
        rw [← mul_smul, ← MulOpposite.op_mul]
    _ = f (z <• g) := by simp

/-- The adjoint-equivariant map associated to a gauge transformation is continuous. -/
lemma continuous_toEquivariantMap (f : G.GaugeTransform P) :
    Continuous f.toEquivariantMap := by
  refine Continuous.division (f := TotalSpace.proj) (p := fun z => z.snd)
    (q := fun z => f.fiberMap z.proj z.snd) continuous_id ?_
  have hfun : (fun z : TotalSpace G.toSubgroup P =>
      TotalSpace.mk' G.toSubgroup z.proj (f.fiberMap z.proj z.snd)) = f := by
    funext ⟨b, p⟩
    exact f.mk_fiberMap b p
  rw [hfun]
  exact f.continuous_toFun

/-- A continuous adjoint-equivariant map `φ : TotalSpace G.toSubgroup P → G.toSubgroup` defines a
  gauge transformation `z ↦ z <• φ z`. -/
def ofEquivariantMap (φ : TotalSpace G.toSubgroup P → G.toSubgroup) (hφ_cont : Continuous φ)
    (hφ_conj : ∀ z (g : G.toSubgroup), φ (z <• g) = g⁻¹ * φ z * g) : G.GaugeTransform P where
  toFun z := z <• φ z
  continuous_toFun := Continuous.totalSpaceMk_smul continuous_id hφ_cont
  proj_toFun _ := rfl
  map_op_smul' z g := by
    rw [hφ_conj, ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul]
    simp [mul_assoc]

@[simp]
lemma ofEquivariantMap_apply (φ : TotalSpace G.toSubgroup P → G.toSubgroup)
    (hφ_cont : Continuous φ) (hφ_conj : ∀ z (g : G.toSubgroup), φ (z <• g) = g⁻¹ * φ z * g)
    (z : TotalSpace G.toSubgroup P) :
    ofEquivariantMap φ hφ_cont hφ_conj z = z <• φ z := rfl

@[simp]
lemma ofEquivariantMap_toEquivariantMap (f : G.GaugeTransform P) :
    ofEquivariantMap f.toEquivariantMap f.continuous_toEquivariantMap f.toEquivariantMap_op_smul =
      f :=
  GaugeTransform.ext fun z => by simp

@[simp]
lemma toEquivariantMap_ofEquivariantMap (φ : TotalSpace G.toSubgroup P → G.toSubgroup)
    (hφ_cont : Continuous φ) (hφ_conj : ∀ z (g : G.toSubgroup), φ (z <• g) = g⁻¹ * φ z * g) :
    (ofEquivariantMap φ hφ_cont hφ_conj).toEquivariantMap = φ := by
  funext z
  rw [toEquivariantMap_eq_iff, ofEquivariantMap_apply]

/-!

## C. The gauge group structure

-/

/-- Gauge transformations of a principal `G`-bundle form a group under composition, with inverses
  constructed via the adjoint-equivariant map. -/
noncomputable instance instGroup : Group (G.GaugeTransform P) where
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
      group
  mul_assoc _ _ _ := GaugeTransform.ext fun _ => rfl
  one_mul _ := GaugeTransform.ext fun _ => rfl
  mul_one _ := GaugeTransform.ext fun _ => rfl
  inv_mul_cancel f := GaugeTransform.ext fun z => by
    change f z <• (f.toEquivariantMap (f z))⁻¹ = z
    have h : f.toEquivariantMap (f z) = f.toEquivariantMap z := by
      conv_lhs => rw [← f.op_smul_toEquivariantMap z]
      rw [f.toEquivariantMap_op_smul]
      group
    rw [h, ← f.op_smul_toEquivariantMap z, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
      MulOpposite.op_one, one_smul]

@[simp]
lemma one_apply (z : TotalSpace G.toSubgroup P) :
    (1 : G.GaugeTransform P) z = z := rfl

@[simp]
lemma mul_apply (f₁ f₂ : G.GaugeTransform P) (z : TotalSpace G.toSubgroup P) :
    (f₁ * f₂) z = f₁ (f₂ z) := rfl

@[simp]
lemma inv_apply (f : G.GaugeTransform P) (z : TotalSpace G.toSubgroup P) :
    f⁻¹ z = z <• (f.toEquivariantMap z)⁻¹ := rfl

/-- The equivariant map of a composition of gauge transformations is the pointwise product. -/
lemma toEquivariantMap_mul (f₁ f₂ : G.GaugeTransform P) (z : TotalSpace G.toSubgroup P) :
    (f₁ * f₂).toEquivariantMap z = f₁.toEquivariantMap z * f₂.toEquivariantMap z := by
  rw [toEquivariantMap_eq_iff, mul_apply]
  calc z <• (f₁.toEquivariantMap z * f₂.toEquivariantMap z)
      = (z <• f₁.toEquivariantMap z) <• f₂.toEquivariantMap z := by
        rw [← mul_smul, ← MulOpposite.op_mul]
    _ = f₁ z <• f₂.toEquivariantMap z := by rw [f₁.op_smul_toEquivariantMap]
    _ = f₁ (z <• f₂.toEquivariantMap z) := (f₁.map_op_smul z _).symm
    _ = f₁ (f₂ z) := by rw [f₂.op_smul_toEquivariantMap]

/-- Every gauge transformation is a homeomorphism of the total space. -/
noncomputable def toHomeomorph (f : G.GaugeTransform P) :
    TotalSpace G.toSubgroup P ≃ₜ TotalSpace G.toSubgroup P where
  toFun := f
  invFun := ⇑f⁻¹
  left_inv z := by
    change (f⁻¹ * f) z = z
    simp
  right_inv z := by
    change (f * f⁻¹) z = z
    simp
  continuous_toFun := f.continuous
  continuous_invFun := f⁻¹.continuous

end GaugeTransform

/-!

## D. The trivial principal bundle over spacetime

-/

/-- The trivial principal `G`-bundle `SpaceTime d × G` over spacetime, whose fiber over each
  point is a copy of the global gauge group `G`. -/
abbrev TrivialBundle (G : GlobalGaugeGroup κ) (d : ℕ) : SpaceTime d → Type :=
  Bundle.Trivial (SpaceTime d) G.toSubgroup

namespace GaugeTransform

variable {G : GlobalGaugeGroup κ} {d : ℕ}

/-- The gauge transformation of the trivial principal bundle determined by a continuous local
  gauge transformation `U : C(SpaceTime d, G.toSubgroup)`, acting by left multiplication
  `(x, p) ↦ (x, U x * p)` in each fiber. -/
def ofContinuousMap (U : C(SpaceTime d, G.toSubgroup)) :
    G.GaugeTransform (G.TrivialBundle d) where
  toFun z := ⟨z.proj, U z.proj * z.snd⟩
  continuous_toFun := by
    let e := Trivial.homeomorphProd (SpaceTime d) G.toSubgroup
    have h : Continuous fun z : TotalSpace G.toSubgroup (G.TrivialBundle d) =>
        ((e z).1, U (e z).1 * (e z).2) :=
      (continuous_fst.comp e.continuous).prodMk
        ((U.continuous.comp (continuous_fst.comp e.continuous)).mul
          (continuous_snd.comp e.continuous))
    exact e.symm.continuous.comp h
  proj_toFun _ := rfl
  map_op_smul' z g := by
    obtain ⟨x, p⟩ := z
    simp [mul_assoc]

@[simp]
lemma ofContinuousMap_apply (U : C(SpaceTime d, G.toSubgroup)) (x : SpaceTime d)
    (p : G.toSubgroup) :
    ofContinuousMap U ⟨x, p⟩ = ⟨x, U x * p⟩ := rfl

/-- The group isomorphism between gauge transformations of the trivial principal bundle over
  spacetime and continuous local gauge transformations `C(SpaceTime d, G.toSubgroup)`. -/
noncomputable def trivialEquiv :
    G.GaugeTransform (G.TrivialBundle d) ≃* C(SpaceTime d, G.toSubgroup) where
  toFun f :=
    { toFun := fun x => (f ⟨x, 1⟩).snd
      continuous_toFun := by
        let e := Trivial.homeomorphProd (SpaceTime d) G.toSubgroup
        have hsec : Continuous fun x : SpaceTime d =>
            (⟨x, (1 : G.toSubgroup)⟩ : TotalSpace G.toSubgroup (G.TrivialBundle d)) :=
          e.symm.continuous.comp (continuous_id.prodMk continuous_const)
        exact continuous_snd.comp (e.continuous.comp (f.continuous.comp hsec)) }
  invFun := ofContinuousMap
  left_inv f := GaugeTransform.ext fun ⟨x, p⟩ => by
    have h : (⟨x, p⟩ : TotalSpace G.toSubgroup (G.TrivialBundle d)) = ⟨x, 1⟩ <• p := by simp
    refine (TotalSpace.toProd _ _).injective (Prod.ext (f.proj_apply ⟨x, p⟩).symm ?_)
    show (f ⟨x, 1⟩).snd * p = (f ⟨x, p⟩).snd
    rw [h, f.map_op_smul]
    simp
  right_inv U := ContinuousMap.ext fun x => by
    simp
  map_mul' f₁ f₂ := ContinuousMap.ext fun x => by
    change (f₁ (f₂ ⟨x, 1⟩)).snd = (f₁ ⟨x, 1⟩).snd * (f₂ ⟨x, 1⟩).snd
    have h : f₂ ⟨x, 1⟩ = (⟨x, 1⟩ : TotalSpace G.toSubgroup (G.TrivialBundle d)) <•
        (f₂ ⟨x, 1⟩).snd := by
      refine (TotalSpace.toProd _ _).injective (Prod.ext (f₂.proj_apply ⟨x, 1⟩) ?_)
      simp
    rw [h, f₁.map_op_smul]
    simp

@[simp]
lemma trivialEquiv_apply (f : G.GaugeTransform (G.TrivialBundle d)) (x : SpaceTime d) :
    trivialEquiv f x = (f ⟨x, 1⟩).snd := rfl

@[simp]
lemma trivialEquiv_symm_apply (U : C(SpaceTime d, G.toSubgroup)) :
    trivialEquiv.symm U = ofContinuousMap U := rfl

end GaugeTransform

end GlobalGaugeGroup
