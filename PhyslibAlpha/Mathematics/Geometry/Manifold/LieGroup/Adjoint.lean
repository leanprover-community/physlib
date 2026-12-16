/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Adjoint representation and Maurer–Cartan forms of a Lie group

The adjoint action of a Lie group on its Lie algebra `GroupLieAlgebra I G` and the left and right
Maurer–Cartan forms translating tangent vectors back to the identity.

## i. Overview

Given a `C^n` Lie group `G` modelled on `I : ModelWithCorners 𝕜 E H`, its Lie algebra is
`GroupLieAlgebra I G = TangentSpace I (1 : G)`. Conjugation `h ↦ g * h * g⁻¹` fixes the
identity, so its manifold derivative at `1` defines the adjoint representation
`GroupLieAlgebra.adjoint I g : GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G`. This defines
a group action by continuous linear automorphisms: `adjoint I 1 = id` and
`adjoint I (g * h) = (adjoint I g).comp (adjoint I h)`.

The left Maurer–Cartan form `GroupLieAlgebra.leftMaurerCartan I g : TangentSpace I g →L[𝕜]
GroupLieAlgebra I G` is the derivative at `g` of left translation `h ↦ g⁻¹ * h`. It is the
left inverse of `mfderiv I I (g * ·) 1`, transforms under right translation by `h` via
`adjoint I h⁻¹`, and satisfies the product rule
`θ_L (g * h) (d(mul) (v, w)) = adjoint I h⁻¹ (θ_L g v) + θ_L h w`.

The right Maurer–Cartan form `GroupLieAlgebra.rightMaurerCartan I g : TangentSpace I g →L[𝕜]
GroupLieAlgebra I G` is the derivative at `g` of right translation `h ↦ h * g⁻¹`, generalizing
the matrix right logarithmic derivative `(∂U) U⁻¹`. It satisfies
`θ_R g v = adjoint I g (θ_L g v)`, `θ_L g⁻¹ (d(inv) v) = - θ_R g v`, and the cocycle law
`θ_R (g * h) (d(mul) (v, w)) = θ_R g v + adjoint I g (θ_R h w)`.

## ii. Key results

- `GroupLieAlgebra.adjoint` : the adjoint representation of `G` on `GroupLieAlgebra I G`.
- `GroupLieAlgebra.adjoint_one` and `GroupLieAlgebra.adjoint_mul` : `adjoint` is a group
  homomorphism into continuous linear endomorphisms.
- `GroupLieAlgebra.leftMaurerCartan` : the left Maurer–Cartan form
  `T_g G →L[𝕜] GroupLieAlgebra I G`.
- `GroupLieAlgebra.leftMaurerCartan_mfderiv_mul_left` : `leftMaurerCartan` inverts left
  translation of tangent vectors from `1`.
- `GroupLieAlgebra.leftMaurerCartan_mfderiv_mul_right` : right translation acts on the left
  Maurer–Cartan form by `adjoint I h⁻¹`.
- `GroupLieAlgebra.leftMaurerCartan_mfderiv_mul` : the product rule for `leftMaurerCartan` on
  `G × G`.
- `GroupLieAlgebra.rightMaurerCartan` : the right Maurer–Cartan form
  `T_g G →L[𝕜] GroupLieAlgebra I G`.
- `GroupLieAlgebra.rightMaurerCartan_eq_adjoint_leftMaurerCartan` : `θ_R g = Ad_g ∘ θ_L g`.
- `GroupLieAlgebra.leftMaurerCartan_mfderiv_inv` : `θ_L(g⁻¹)(d(inv) v) = - θ_R(g)(v)`.
- `GroupLieAlgebra.rightMaurerCartan_mfderiv_mul` : the cocycle law for `rightMaurerCartan`.
- `GroupLieAlgebra.contMDiff_leftMaurerCartan` : smoothness of the left Maurer–Cartan form on
  `TangentBundle I G`.

## iii. Table of contents

- A. The adjoint representation
- B. The left Maurer–Cartan form
- C. The right Maurer–Cartan form
- D. Smoothness on the tangent bundle

## iv. References

* None.
-/

@[expose] public section

open Bundle Function
open scoped Manifold ContDiff

namespace GroupLieAlgebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-!
## A. The adjoint representation
-/

/-- The adjoint representation `Ad_g : 𝔤 →L[𝕜] 𝔤` of a Lie group `G` on its Lie algebra
`GroupLieAlgebra I G`, defined as the derivative at `1` of conjugation `h ↦ g * h * g⁻¹`. -/
noncomputable def adjoint (g : G) : GroupLieAlgebra I G →L[𝕜] GroupLieAlgebra I G :=
  (tangentSpaceCast I (g * 1 * g⁻¹) (1 : G) :
      TangentSpace I (g * 1 * g⁻¹) →L[𝕜] TangentSpace I (1 : G)).comp
    (mfderiv I I (fun h : G => g * h * g⁻¹) (1 : G))

lemma adjoint_apply (g : G) (X : GroupLieAlgebra I G) :
    adjoint I g X =
      tangentSpaceCast I (g * 1 * g⁻¹) (1 : G)
        (mfderiv I I (fun h : G => g * h * g⁻¹) (1 : G) X) := rfl

section Algebraic

variable {n : ℕ∞ω} [LieGroup I n G]

private lemma mdifferentiableAt_mul_left (hn : n ≠ 0) (g h : G) :
    MDifferentiableAt I I (g * ·) h :=
  (contMDiff_mul_left (I := I) (n := n) (a := g)).contMDiffAt.mdifferentiableAt hn

private lemma mdifferentiableAt_mul_right (hn : n ≠ 0) (g h : G) :
    MDifferentiableAt I I (· * g) h :=
  (contMDiff_mul_right (I := I) (n := n) (a := g)).contMDiffAt.mdifferentiableAt hn

private lemma mdifferentiableAt_conj (hn : n ≠ 0) (g h : G) :
    MDifferentiableAt I I (fun x : G => g * x * g⁻¹) h :=
  (mdifferentiableAt_mul_right I hn g⁻¹ (g * h)).comp h (mdifferentiableAt_mul_left I hn g h)

/-- The adjoint action of the identity element is the identity map. -/
lemma adjoint_one (hn : n ≠ 0) :
    adjoint I (1 : G) = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  have heq : (fun h : G => (1 : G) * h * (1 : G)⁻¹) = id := by
    ext h; simp
  have h1 : HasMFDerivAt I I id (1 : G) (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))) :=
    hasMFDerivAt_id (I := I) (1 : G)
  have h2 := (mdifferentiableAt_conj I hn (1 : G) (1 : G)).hasMFDerivAt.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq heq.symm)
  exact h2.mfderiv.symm.trans h1.mfderiv

/-- The adjoint action is a group homomorphism: `Ad_{g * h} = Ad_g ∘ Ad_h`. -/
lemma adjoint_mul (hn : n ≠ 0) (g h : G) :
    adjoint I (g * h) = (adjoint I g).comp (adjoint I h) := by
  have hcomp : (fun x : G => (g * h) * x * (g * h)⁻¹) =
      (fun y : G => g * y * g⁻¹) ∘ (fun x : G => h * x * h⁻¹) := by
    ext x; simp [mul_assoc]
  have hf := (mdifferentiableAt_conj I hn (g * h) (1 : G)).hasMFDerivAt
  have h1 : h * (1 : G) * h⁻¹ = 1 := by simp
  have hg := (mdifferentiableAt_conj I hn g (h * 1 * h⁻¹)).hasMFDerivAt
  have hcomp_deriv := hg.comp (1 : G) (mdifferentiableAt_conj I hn h (1 : G)).hasMFDerivAt
  have hcongr := hf.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hcomp.symm)
  have huniq := hcongr.mfderiv.symm.trans hcomp_deriv.mfderiv
  ext X
  have huniqX := congrArg (fun L => L X) huniq
  simp only [adjoint_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at huniqX ⊢
  change tangentSpaceCast I (((fun y : G => g * y * g⁻¹) ∘ fun x => h * x * h⁻¹) 1) 1
      (tangentSpaceCast I (g * h * 1 * (g * h)⁻¹)
        (((fun y : G => g * y * g⁻¹) ∘ fun x => h * x * h⁻¹) 1)
        (mfderiv I I (fun x : G => g * h * x * (g * h)⁻¹) 1 X)) = _
  rw [huniqX]
  clear huniqX
  revert X
  generalize h * (1 : G) * h⁻¹ = u at h1 ⊢
  subst h1
  intro X
  rfl

/-- Applying `Ad_{g * h}` is applying `Ad_h` followed by `Ad_g`. -/
lemma adjoint_mul_apply (hn : n ≠ 0) (g h : G) (X : GroupLieAlgebra I G) :
    adjoint I (g * h) X = adjoint I g (adjoint I h X) := by
  rw [adjoint_mul I hn g h, ContinuousLinearMap.comp_apply]

/-- `Ad_{g⁻¹} ∘ Ad_g = id`. -/
lemma adjoint_inv_comp_adjoint (hn : n ≠ 0) (g : G) :
    (adjoint I g⁻¹).comp (adjoint I g) = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  rw [← adjoint_mul I hn g⁻¹ g, inv_mul_cancel, adjoint_one I hn]

/-- `Ad_g ∘ Ad_{g⁻¹} = id`. -/
lemma adjoint_comp_adjoint_inv (hn : n ≠ 0) (g : G) :
    (adjoint I g).comp (adjoint I g⁻¹) = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  rw [← adjoint_mul I hn g g⁻¹, mul_inv_cancel, adjoint_one I hn]

lemma adjoint_inv_adjoint (hn : n ≠ 0) (g : G) (X : GroupLieAlgebra I G) :
    adjoint I g⁻¹ (adjoint I g X) = X := by
  rw [← adjoint_mul_apply I hn, inv_mul_cancel, adjoint_one I hn, ContinuousLinearMap.id_apply]

lemma adjoint_adjoint_inv (hn : n ≠ 0) (g : G) (X : GroupLieAlgebra I G) :
    adjoint I g (adjoint I g⁻¹ X) = X := by
  rw [← adjoint_mul_apply I hn, mul_inv_cancel, adjoint_one I hn, ContinuousLinearMap.id_apply]

/-!
## B. The left Maurer–Cartan form
-/

/-- The left Maurer–Cartan form `θ_L` at `g : G`: the derivative at `g` of left translation
`h ↦ g⁻¹ * h`, mapping `T_g G` continuously and linearly to `GroupLieAlgebra I G`. -/
noncomputable def leftMaurerCartan (g : G) : TangentSpace I g →L[𝕜] GroupLieAlgebra I G :=
  (tangentSpaceCast I (g⁻¹ * g) (1 : G) :
      TangentSpace I (g⁻¹ * g) →L[𝕜] TangentSpace I (1 : G)).comp
    (mfderiv I I (g⁻¹ * ·) g)

lemma leftMaurerCartan_apply (g : G) (v : TangentSpace I g) :
    leftMaurerCartan I g v =
      tangentSpaceCast I (g⁻¹ * g) (1 : G) (mfderiv I I (g⁻¹ * ·) g v) := rfl

/-- At the identity, the left Maurer–Cartan form is the identity map on `GroupLieAlgebra I G`. -/
lemma leftMaurerCartan_one (hn : n ≠ 0) :
    leftMaurerCartan I (1 : G) = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  have heq : ((1 : G)⁻¹ * ·) = id := by ext h; simp
  have h1 : HasMFDerivAt I I id (1 : G) (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))) :=
    hasMFDerivAt_id (I := I) (1 : G)
  have h2 := (mdifferentiableAt_mul_left I hn (1 : G)⁻¹ (1 : G)).hasMFDerivAt.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq heq.symm)
  exact h2.mfderiv.symm.trans h1.mfderiv

/-- Left-translating `X ∈ 𝔤` to `T_g G` and applying `θ_L` recovers `X`. -/
lemma leftMaurerCartan_mfderiv_mul_left (hn : n ≠ 0) (g : G) (X : GroupLieAlgebra I G) :
    leftMaurerCartan I (g * 1) (mfderiv I I (g * ·) (1 : G) X) = X := by
  have heq : ((g * 1)⁻¹ * ·) ∘ (g * ·) = id := by ext h; simp
  have hcomp := (mdifferentiableAt_mul_left I hn (g * 1)⁻¹ (g * 1)).hasMFDerivAt.comp (1 : G)
    (mdifferentiableAt_mul_left I hn g (1 : G)).hasMFDerivAt
  have hcongr := hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)
  have huniq := hcongr.mfderiv.symm.trans (hasMFDerivAt_id (I := I) (1 : G)).mfderiv
  exact congrArg (fun L => L X) huniq

/-- Left-translating `v ∈ T_g G` by `a` preserves the left Maurer–Cartan form. -/
lemma leftMaurerCartan_mfderiv_mul_left_apply (hn : n ≠ 0) (a g : G) (v : TangentSpace I g) :
    leftMaurerCartan I (a * g) (mfderiv I I (a * ·) g v) = leftMaurerCartan I g v := by
  have heq : ((a * g)⁻¹ * ·) ∘ (a * ·) = (g⁻¹ * ·) := by ext x; simp [mul_assoc]
  have hcomp := (mdifferentiableAt_mul_left I hn (a * g)⁻¹ (a * g)).hasMFDerivAt.comp g
    (mdifferentiableAt_mul_left I hn a g).hasMFDerivAt
  have hcongr := hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)
  have huniq := hcongr.mfderiv.symm.trans
    (mdifferentiableAt_mul_left I hn g⁻¹ g).hasMFDerivAt.mfderiv
  have huniqV := congrArg (fun L => L v) huniq
  dsimp only [leftMaurerCartan_apply, tangentSpaceCast, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at huniqV ⊢
  exact huniqV

/-- Right translation by `h` acts on the left Maurer–Cartan form by `Ad_{h⁻¹}`. -/
lemma leftMaurerCartan_mfderiv_mul_right (hn : n ≠ 0) (g h : G) (v : TangentSpace I g) :
    leftMaurerCartan I (g * h) (mfderiv I I (· * h) g v) =
      adjoint I h⁻¹ (leftMaurerCartan I g v) := by
  have heq : ((g * h)⁻¹ * ·) ∘ (· * h) = (fun y => h⁻¹ * y * (h⁻¹)⁻¹) ∘ (g⁻¹ * ·) := by
    ext x; simp [mul_assoc]
  have hL := (mdifferentiableAt_mul_left I hn (g * h)⁻¹ (g * h)).hasMFDerivAt.comp g
    (mdifferentiableAt_mul_right I hn h g).hasMFDerivAt
  have hR := (mdifferentiableAt_conj I hn h⁻¹ (g⁻¹ * g)).hasMFDerivAt.comp g
    (mdifferentiableAt_mul_left I hn g⁻¹ g).hasMFDerivAt
  have huniq := (hL.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)).mfderiv.symm.trans
    hR.mfderiv
  have huniqV := congrArg (fun L => L v) huniq
  have hgg : g⁻¹ * g = 1 := inv_mul_cancel g
  simp only [leftMaurerCartan_apply, adjoint_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at huniqV ⊢
  change tangentSpaceCast I (((fun y => h⁻¹ * y * (h⁻¹)⁻¹) ∘ (g⁻¹ * ·)) g) 1
      (tangentSpaceCast I ((((g * h)⁻¹ * ·) ∘ (· * h)) g)
        (((fun y => h⁻¹ * y * (h⁻¹)⁻¹) ∘ (g⁻¹ * ·)) g)
        (mfderiv I I ((g * h)⁻¹ * ·) (g * h) (mfderiv I I (· * h) g v))) = _
  rw [huniqV]
  generalize mfderiv I I (g⁻¹ * ·) g v = w
  generalize g⁻¹ * g = u at hgg w ⊢
  subst hgg
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Product rule for the left Maurer–Cartan form on `G × G`:
`θ_L(g * h)(d(mul)(v, w)) = Ad_{h⁻¹}(θ_L(g)(v)) + θ_L(h)(w)`. -/
lemma leftMaurerCartan_mfderiv_mul (hn : n ≠ 0) (g h : G)
    (vw : TangentSpace (I.prod I) (g, h)) :
    leftMaurerCartan I (g * h)
        (mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (g, h) vw) =
      adjoint I h⁻¹ (leftMaurerCartan I g vw.1) + leftMaurerCartan I h vw.2 := by
  have hmul : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2) (g, h) :=
    (contMDiff_mul I n).contMDiffAt.mdifferentiableAt hn
  rw [mfderiv_prod_eq_add_apply hmul (v := vw), map_add,
    leftMaurerCartan_mfderiv_mul_right I hn g h vw.1,
    leftMaurerCartan_mfderiv_mul_left_apply I hn g h vw.2]

end Algebraic

/-!
## C. The right Maurer–Cartan form
-/

/-- The right Maurer–Cartan form `θ_R` at `g : G`: the derivative at `g` of right translation
`h ↦ h * g⁻¹`, mapping `T_g G` continuously and linearly to `GroupLieAlgebra I G`. For a matrix
Lie group this is the right logarithmic derivative `(∂U) U⁻¹`. -/
noncomputable def rightMaurerCartan (g : G) : TangentSpace I g →L[𝕜] GroupLieAlgebra I G :=
  (tangentSpaceCast I (g * g⁻¹) (1 : G) :
      TangentSpace I (g * g⁻¹) →L[𝕜] TangentSpace I (1 : G)).comp
    (mfderiv I I (· * g⁻¹) g)

lemma rightMaurerCartan_apply (g : G) (v : TangentSpace I g) :
    rightMaurerCartan I g v =
      tangentSpaceCast I (g * g⁻¹) (1 : G) (mfderiv I I (· * g⁻¹) g v) := rfl

section RightMaurerCartan

variable {n : ℕ∞ω} [LieGroup I n G]

/-- At the identity, the right Maurer–Cartan form is the identity map on `GroupLieAlgebra I G`. -/
lemma rightMaurerCartan_one (hn : n ≠ 0) :
    rightMaurerCartan I (1 : G) = ContinuousLinearMap.id 𝕜 (GroupLieAlgebra I G) := by
  have heq : (· * (1 : G)⁻¹) = id := by ext h; simp
  have h1 : HasMFDerivAt I I id (1 : G) (ContinuousLinearMap.id 𝕜 (TangentSpace I (1 : G))) :=
    hasMFDerivAt_id (I := I) (1 : G)
  have h2 := (mdifferentiableAt_mul_right I hn (1 : G)⁻¹ (1 : G)).hasMFDerivAt.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq heq.symm)
  exact h2.mfderiv.symm.trans h1.mfderiv

/-- The right Maurer–Cartan form is the adjoint conjugate of the left Maurer–Cartan form:
`θ_R(g)(v) = Ad_g(θ_L(g)(v))`. -/
lemma rightMaurerCartan_eq_adjoint_leftMaurerCartan (hn : n ≠ 0) (g : G) (v : TangentSpace I g) :
    rightMaurerCartan I g v = adjoint I g (leftMaurerCartan I g v) := by
  have heq : (· * g⁻¹) = (fun y => g * y * g⁻¹) ∘ (g⁻¹ * ·) := by
    ext x; simp [mul_assoc]
  have hL := (mdifferentiableAt_mul_right I hn g⁻¹ g).hasMFDerivAt
  have hR := (mdifferentiableAt_conj I hn g (g⁻¹ * g)).hasMFDerivAt.comp g
    (mdifferentiableAt_mul_left I hn g⁻¹ g).hasMFDerivAt
  have huniq := (hL.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)).mfderiv.symm.trans
    hR.mfderiv
  have huniqV := congrArg (fun L => L v) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at huniqV
  have hcast := congrArg (tangentSpaceCast I (g * (g⁻¹ * g) * g⁻¹) 1) huniqV
  have hgg : g⁻¹ * g = 1 := inv_mul_cancel g
  rw [rightMaurerCartan_apply, adjoint_apply, leftMaurerCartan_apply]
  refine hcast.trans ?_
  clear huniq huniqV hcast
  generalize mfderiv I I (g⁻¹ * ·) g v = w
  revert w
  generalize g⁻¹ * g = u at hgg ⊢
  subst hgg
  intro w
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Inverting a group element relates the left and right Maurer–Cartan forms with a minus sign:
`θ_L(g⁻¹)(d(inv)_g v) = - θ_R(g)(v)`. -/
lemma leftMaurerCartan_mfderiv_inv (hn : n ≠ 0) (g : G) (v : TangentSpace I g) :
    leftMaurerCartan I g⁻¹ (mfderiv I I Inv.inv g v) = - rightMaurerCartan I g v := by
  have hinv : MDifferentiableAt I I (fun x : G => x⁻¹) g :=
    (contMDiff_inv (I := I) (n := n)).contMDiffAt.mdifferentiableAt hn
  have hpair : MDifferentiableAt I (I.prod I) (fun x : G => (x, x⁻¹)) g :=
    (mdifferentiableAt_id (I := I)).prodMk hinv
  have hmul : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2) (g, g⁻¹) :=
    (contMDiff_mul I n).contMDiffAt.mdifferentiableAt hn
  have hconst : ((fun p : G × G => p.1 * p.2) ∘ fun x : G => (x, x⁻¹)) = fun _ => (1 : G) := by
    ext x; simp
  have hcomp := hmul.hasMFDerivAt.comp g hpair.hasMFDerivAt
  have huniq := (hcomp.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq hconst.symm)).mfderiv.symm.trans
    (hasMFDerivAt_const (1 : G) g).mfderiv
  have hzero : mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (g, g⁻¹)
      (mfderiv I (I.prod I) (fun x : G => (x, x⁻¹)) g v) = 0 := by
    have h0 := congrArg (fun L => L v) huniq
    simp only [ContinuousLinearMap.comp_apply, zero_apply, ContinuousLinearEquiv.coe_coe] at h0
    exact (tangentSpaceCast I (g * g⁻¹) (1 : G)).injective (h0.trans (map_zero _).symm)
  have hmc : leftMaurerCartan I (g * g⁻¹)
      (mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (g, g⁻¹)
        (mfderiv I (I.prod I) (fun x : G => (x, x⁻¹)) g v)) = 0 := by
    rw [hzero, map_zero]
  rw [leftMaurerCartan_mfderiv_mul I hn g g⁻¹, inv_inv] at hmc
  have hprod := mfderiv_prodMk (mdifferentiableAt_id (I := I) (x := g)) hinv
  have h1 : (mfderiv I (I.prod I) (fun x : G => (x, x⁻¹)) g v).1 = v :=
    (congrArg (fun L => (L v).1) hprod).trans (by rw [mfderiv_id]; rfl)
  have h2 : (mfderiv I (I.prod I) (fun x : G => (x, x⁻¹)) g v).2 =
      mfderiv I I Inv.inv g v :=
    congrArg (fun L => (L v).2) hprod
  rw [h1, h2, ← rightMaurerCartan_eq_adjoint_leftMaurerCartan I hn g v] at hmc
  exact eq_neg_of_add_eq_zero_right hmc

set_option backward.isDefEq.respectTransparency false in
/-- **Cocycle law for the right Maurer–Cartan form:**
`θ_R(g * h)(d(mul)(v, w)) = θ_R(g)(v) + Ad_g(θ_R(h)(w))`. -/
lemma rightMaurerCartan_mfderiv_mul (hn : n ≠ 0) (g h : G)
    (vw : TangentSpace (I.prod I) (g, h)) :
    rightMaurerCartan I (g * h)
        (mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2) (g, h) vw) =
      rightMaurerCartan I g vw.1 + adjoint I g (rightMaurerCartan I h vw.2) := by
  rw [rightMaurerCartan_eq_adjoint_leftMaurerCartan I hn,
    leftMaurerCartan_mfderiv_mul I hn, map_add,
    ← adjoint_mul_apply I hn, mul_inv_cancel_right,
    ← rightMaurerCartan_eq_adjoint_leftMaurerCartan I hn,
    adjoint_mul_apply I hn, ← rightMaurerCartan_eq_adjoint_leftMaurerCartan I hn]

end RightMaurerCartan

/-!
## D. Smoothness on the tangent bundle
-/

set_option backward.isDefEq.respectTransparency false in
/-- For a smooth Lie group, the left Maurer–Cartan form is smooth as a map
`TangentBundle I G → TangentBundle I G` landing in the fiber over `1`. -/
lemma contMDiff_leftMaurerCartan [LieGroup I ∞ G] :
    ContMDiff I.tangent I.tangent ∞
      (fun v : TangentBundle I G =>
        TotalSpace.mk' E (1 : G) (leftMaurerCartan I v.proj v.snd)) := by
  have hinv_mul : ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1⁻¹ * p.2) :=
    ((contMDiff_inv (I := I) (n := ∞)).comp contMDiff_fst).mul contMDiff_snd
  let F₁ : TangentBundle I G → TangentBundle I G × TangentBundle I G :=
    fun v => (TotalSpace.mk' E v.proj 0, v)
  have hF₁ : ContMDiff I.tangent (I.tangent.prod I.tangent) ∞ F₁ :=
    ((contMDiff_zeroSection 𝕜 (TangentSpace I)).comp
      (contMDiff_proj (TangentSpace I))).prodMk contMDiff_id
  let F₂ : TangentBundle I G × TangentBundle I G → TangentBundle (I.prod I) (G × G) :=
    (equivTangentBundleProd I G I G).symm
  have hF₂ : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (I.prod I) (G × G) → TangentBundle I G :=
    tangentMap (I.prod I) I (fun p : G × G => p.1⁻¹ * p.2)
  have hF₃ : ContMDiff (I.prod I).tangent I.tangent ∞ F₃ :=
    hinv_mul.contMDiff_tangentMap le_rfl
  refine (hF₃.comp (hF₂.comp hF₁)).congr fun v => ?_
  have hmd : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1⁻¹ * p.2) (v.proj, v.proj) :=
    hinv_mul.contMDiffAt.mdifferentiableAt (by simp)
  refine TotalSpace.ext (inv_mul_cancel v.proj).symm ?_
  dsimp only [Function.comp_apply, F₃, F₂, F₁, tangentMap]
  change leftMaurerCartan I v.proj v.snd ≍
    mfderiv (I.prod I) I (fun p : G × G => p.1⁻¹ * p.2) (v.proj, v.proj)
      ((equivTangentBundleProd I G I G).symm (⟨v.proj, 0⟩, v)).snd
  rw [mfderiv_prod_eq_add_apply hmd]
  have hfst : ((equivTangentBundleProd I G I G).symm (⟨v.proj, 0⟩, v)).snd.1 = 0 := rfl
  have hsnd : ((equivTangentBundleProd I G I G).symm (⟨v.proj, 0⟩, v)).snd.2 = v.snd := rfl
  rw [hfst, hsnd, map_zero, zero_add]
  exact heq_of_eqRec_eq (by rw [inv_mul_cancel]) rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a smooth Lie group, applying `adjoint I g` to a smooth family of Lie algebra vectors
gives a smooth map into `TangentBundle I G` over `1`. -/
lemma contMDiff_adjoint_apply [LieGroup I ∞ G]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {g : M → G} {X : M → GroupLieAlgebra I G}
    (hg : ContMDiff IM I ∞ g)
    (hX : ContMDiff IM I.tangent ∞ (fun x => TotalSpace.mk' E (1 : G) (X x))) :
    ContMDiff IM I.tangent ∞ (fun x => TotalSpace.mk' E (1 : G) (adjoint I (g x) (X x))) := by
  have hconj : ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1 * p.2 * p.1⁻¹) :=
    (contMDiff_fst.mul contMDiff_snd).mul ((contMDiff_inv (I := I) (n := ∞)).comp contMDiff_fst)
  let F₁ : M → TangentBundle I G × TangentBundle I G :=
    fun x => (TotalSpace.mk' E (g x) 0, TotalSpace.mk' E (1 : G) (X x))
  have hF₁ : ContMDiff IM (I.tangent.prod I.tangent) ∞ F₁ :=
    ((contMDiff_zeroSection 𝕜 (TangentSpace I)).comp hg).prodMk hX
  let F₂ : TangentBundle I G × TangentBundle I G → TangentBundle (I.prod I) (G × G) :=
    (equivTangentBundleProd I G I G).symm
  have hF₂ : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (I.prod I) (G × G) → TangentBundle I G :=
    tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2 * p.1⁻¹)
  have hF₃ : ContMDiff (I.prod I).tangent I.tangent ∞ F₃ :=
    hconj.contMDiff_tangentMap le_rfl
  refine (hF₃.comp (hF₂.comp hF₁)).congr fun x => ?_
  have hmd : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2 * p.1⁻¹) (g x, 1) :=
    hconj.contMDiffAt.mdifferentiableAt (by simp)
  have hg1 : g x * 1 * (g x)⁻¹ = 1 := by simp
  refine TotalSpace.ext hg1.symm ?_
  dsimp only [Function.comp_apply, F₃, F₂, F₁, tangentMap]
  change adjoint I (g x) (X x) ≍
    mfderiv (I.prod I) I (fun p : G × G => p.1 * p.2 * p.1⁻¹) (g x, 1)
      ((equivTangentBundleProd I G I G).symm (⟨g x, 0⟩, ⟨(1 : G), X x⟩)).snd
  rw [mfderiv_prod_eq_add_apply hmd]
  have hfst : ((equivTangentBundleProd I G I G).symm
      (⟨g x, 0⟩, ⟨(1 : G), X x⟩)).snd.1 = 0 := rfl
  have hsnd : ((equivTangentBundleProd I G I G).symm
      (⟨g x, 0⟩, ⟨(1 : G), X x⟩)).snd.2 = X x := rfl
  rw [hfst, hsnd, map_zero, zero_add]
  exact heq_of_eqRec_eq (by rw [hg1]) rfl

/-- The pointwise sum of two smooth families of vectors in `GroupLieAlgebra I G` is smooth as a
map into `TangentBundle I G` over `1`. -/
lemma contMDiff_mk_one_add [LieGroup I ∞ G]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {X Y : M → GroupLieAlgebra I G}
    (hX : ContMDiff IM I.tangent ∞ (fun x => TotalSpace.mk' E (1 : G) (X x)))
    (hY : ContMDiff IM I.tangent ∞ (fun x => TotalSpace.mk' E (1 : G) (Y x))) :
    ContMDiff IM I.tangent ∞ (fun x => TotalSpace.mk' E (1 : G) (X x + Y x)) := by
  intro x₀
  have h1 := mem_baseSet_trivializationAt E (TangentSpace I) (1 : G)
  have hX' := (contMDiffAt_totalSpace_iff (IM := IM) (IB := I)).1 (hX x₀)
  have hY' := (contMDiffAt_totalSpace_iff (IM := IM) (IB := I)).1 (hY x₀)
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_const, (hX'.2.add hY'.2).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun x => ?_)⟩
  exact ((trivializationAt E (TangentSpace I) (1 : G)).linear 𝕜 h1).map_add (X x) (Y x)

end GroupLieAlgebra
