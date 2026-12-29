/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm

/-!
# Adjoint representation and Maurer–Cartan forms of a Lie group

The adjoint action of a Lie group on its Lie algebra `GroupLieAlgebra I G`, the left and right
Maurer–Cartan forms translating tangent vectors back to the identity, the Maurer–Cartan structure
equation, and the infinitesimal adjoint representation `d(Ad)₁ = ad`.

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

The Maurer–Cartan equation at the identity follows from Cartan's formula on left-invariant
vector fields. Left translation gives the equation at every point. Applying it to the product
rule on `G × G` in the directions `(Y, 0)` and `(0, v)` gives the derivative of `g ↦ Ad_{g⁻¹} Y`.
Composing with inversion then gives `d(Ad)₁ X Y = ⁅X, Y⁆`.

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
- `GroupLieAlgebra.contMDiff_mk_one_iff` : smoothness of a map into the fiber `GroupLieAlgebra I G`
  of `TangentBundle I G`.
- `GroupLieAlgebra.contMDiff_leftMaurerCartan` : smoothness of the left Maurer–Cartan form on
  `TangentBundle I G`.
- `GroupLieAlgebra.contMDiff_adjoint` : joint smoothness of `(g, X) ↦ adjoint I g X`.
- `GroupLieAlgebra.mextDeriv_leftMaurerCartan` : the Maurer–Cartan equation
  `dθ_L(v, w) = -⁅θ_L v, θ_L w⁆`.
- `GroupLieAlgebra.mfderiv_inv_one` : the differential of inversion at the identity is `-id`.
- `GroupLieAlgebra.mextDeriv_adjoint_one` and `GroupLieAlgebra.mextDeriv_adjoint_inv` : the
  differential of the adjoint action is the Lie bracket (`d(Ad)₁ X Y = ⁅X, Y⁆`).

## iii. Table of contents

- A. The adjoint representation
- B. The left Maurer–Cartan form
- C. The right Maurer–Cartan form
- D. Smoothness on the tangent bundle
- E. The Maurer–Cartan equation
- F. Differential of the adjoint action (`d(Ad) = ad`)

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

omit [LieGroup I n G] in
@[simp]
lemma leftMaurerCartan_one_apply (X : GroupLieAlgebra I G) :
    leftMaurerCartan I (1 : G) X = X := by
  rw [leftMaurerCartan_apply]
  have hid : ((1 : G)⁻¹ * ·) = id := by ext x; simp
  rw [hid, mfderiv_id]; rfl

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
    ← rightMaurerCartan_eq_adjoint_leftMaurerCartan I hn g vw.1,
    adjoint_mul_apply I hn, ← rightMaurerCartan_eq_adjoint_leftMaurerCartan I hn h vw.2]

end RightMaurerCartan

/-!
## D. Smoothness on the tangent bundle
-/

/-- A map landing in the fiber `TangentSpace I (1 : G) = E` of `TangentBundle I G` is `C^n` into
the tangent bundle if and only if it is `C^n` into the model space `E`. -/
lemma contMDiff_mk_one_iff [IsManifold I 1 G] {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace 𝕜 EM] [TopologicalSpace HM] [TopologicalSpace M] [ChartedSpace HM M]
    {IM : ModelWithCorners 𝕜 EM HM} {n : ℕ∞ω} {s : M → E} :
    ContMDiff IM I.tangent n (fun x => (TotalSpace.mk' E (1 : G) (s x) : TangentBundle I G)) ↔
      ContMDiff IM 𝓘(𝕜, E) n s := by
  refine forall_congr' fun x₀ => ?_
  rw [contMDiffAt_totalSpace_iff, and_iff_right contMDiffAt_const]
  have heq : (fun x => (trivializationAt E (TangentSpace I) (1 : G)
      (TotalSpace.mk' E (1 : G) (s x) : TangentBundle I G)).2) = s := by
    funext x
    exact (tangentBundleCore I G).coordChange_self (achart H (1 : G)) (1 : G)
      (mem_achart_source H (1 : G)) (s x)
  rw [heq]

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
  rw [mfderiv_prod_eq_add_apply (p := (v.proj, v.proj))
    (v := ((equivTangentBundleProd I G I G).symm (⟨v.proj, 0⟩, v)).snd) hmd]
  have hfst : ((equivTangentBundleProd I G I G).symm (⟨v.proj, 0⟩, v)).snd.1 =
    (0 : TangentSpace I v.proj) := rfl
  have hsnd : ((equivTangentBundleProd I G I G).symm (⟨v.proj, 0⟩, v)).snd.2 = v.snd := rfl
  rw [hfst, hsnd, map_zero, zero_add]
  exact heq_of_eqRec_eq (by rw [inv_mul_cancel]) rfl

/-- For a smooth Lie group, the adjoint action `(g, X) ↦ adjoint I g X` is jointly smooth on
`G × E` (identifying `GroupLieAlgebra I G` with its model space `E`). -/
lemma contMDiff_adjoint [LieGroup I ∞ G] :
    ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜, E) ∞
      (fun p : G × E => show E from adjoint I p.1 p.2) := by
  rw [← contMDiff_mk_one_iff (I := I) (G := G)]
  have hconj : ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1 * p.2 * p.1⁻¹) :=
    (contMDiff_fst.mul contMDiff_snd).mul ((contMDiff_inv (I := I) (n := ∞)).comp contMDiff_fst)
  let F₁ : G × E → TangentBundle I G × TangentBundle I G :=
    fun p => (TotalSpace.mk' E p.1 0, TotalSpace.mk' E (1 : G) p.2)
  have hF₁ : ContMDiff (I.prod 𝓘(𝕜, E)) (I.tangent.prod I.tangent) ∞ F₁ :=
    ((contMDiff_zeroSection 𝕜 (TangentSpace I)).comp contMDiff_fst).prodMk
      ((contMDiff_mk_one_iff (I := I) (G := G) (s := Prod.snd)).2 contMDiff_snd)
  let F₂ : TangentBundle I G × TangentBundle I G → TangentBundle (I.prod I) (G × G) :=
    (equivTangentBundleProd I G I G).symm
  have hF₂ : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞ F₂ :=
    contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (I.prod I) (G × G) → TangentBundle I G :=
    tangentMap (I.prod I) I (fun p : G × G => p.1 * p.2 * p.1⁻¹)
  have hF₃ : ContMDiff (I.prod I).tangent I.tangent ∞ F₃ :=
    hconj.contMDiff_tangentMap le_rfl
  refine (hF₃.comp (hF₂.comp hF₁)).congr fun p => ?_
  have hmd : MDifferentiableAt (I.prod I) I (fun q : G × G => q.1 * q.2 * q.1⁻¹) (p.1, 1) :=
    hconj.contMDiffAt.mdifferentiableAt (by simp)
  have hp1 : p.1 * 1 * p.1⁻¹ = 1 := by simp
  refine TotalSpace.ext hp1.symm ?_
  dsimp only [Function.comp_apply, F₃, F₂, F₁, tangentMap]
  change adjoint I p.1 p.2 ≍
    mfderiv (I.prod I) I (fun q : G × G => q.1 * q.2 * q.1⁻¹) (p.1, 1)
      ((equivTangentBundleProd I G I G).symm (⟨p.1, 0⟩, ⟨1, p.2⟩)).snd
  rw [mfderiv_prod_eq_add_apply (p := (p.1, 1))
    (v := ((equivTangentBundleProd I G I G).symm (⟨p.1, 0⟩, ⟨1, p.2⟩)).snd) hmd]
  have hfst : ((equivTangentBundleProd I G I G).symm (⟨p.1, 0⟩, ⟨1, p.2⟩)).snd.1 =
    (0 : TangentSpace I p.1) := rfl
  have hsnd : ((equivTangentBundleProd I G I G).symm (⟨p.1, 0⟩, ⟨1, p.2⟩)).snd.2 = p.2 := rfl
  rw [hfst, hsnd, map_zero, zero_add]
  exact heq_of_eqRec_eq (by rw [hp1]) rfl

/-!
## E. The Maurer–Cartan equation
-/

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField

section MaurerCartanEquation

open DifferentialForm

/-- The left Maurer–Cartan form recovers the generator of a left-invariant vector field. -/
@[simp]
lemma leftMaurerCartan_mulInvariantVectorField [LieGroup I ∞ G] (g : G) (X : GroupLieAlgebra I G) :
    leftMaurerCartan I g (mulInvariantVectorField X g) = X := by
  have h := leftMaurerCartan_mfderiv_mul_left I (n := ∞) (by simp) g X
  rwa [mul_one] at h

private lemma mulInvariantVectorField_leftMaurerCartan [LieGroup I ∞ G]
    (g : G) (v : TangentSpace I g) : mulInvariantVectorField (leftMaurerCartan I g v) g = v := by
  have h1 := (mdifferentiableAt_mul_left I (n := ∞) (by simp) g (g⁻¹ * g)).hasMFDerivAt
  have h2 := (mdifferentiableAt_mul_left I (n := ∞) (by simp) g⁻¹ g).hasMFDerivAt
  have hcomp := (h1.comp g h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (by ext h; simp : id = (g * ·) ∘ (g⁻¹ * ·)))
  have hv := congrArg (· v) (hcomp.mfderiv.symm.trans (hasMFDerivAt_id (I := I) g).mfderiv)
  exact (congrArg (fun u => (mfderiv I I (g * ·) u (mfderiv I I (g⁻¹ * ·) g v) : E))
    (inv_mul_cancel g)).symm.trans hv

/-- The left Maurer–Cartan form determines a tangent vector uniquely. -/
lemma leftMaurerCartan_injective [LieGroup I ∞ G] (g : G) :
    Function.Injective (leftMaurerCartan I g) := fun v w h => by
  rw [← mulInvariantVectorField_leftMaurerCartan I g v, h, mulInvariantVectorField_leftMaurerCartan]

/-- The left Maurer–Cartan form is a differentiable `GroupLieAlgebra`-valued `1`-form. -/
lemma mdiffFormAt_leftMaurerCartan [LieGroup I ∞ G] (g : G) :
    MDiffFormAt I (ofLinear I (leftMaurerCartan I (G := G))) g :=
  mdiffFormAt_ofLinear_of_contMDiff_tangentSpace (n := ∞) (by simp)
    (contMDiff_leftMaurerCartan I) g

/-- At the identity, the Maurer–Cartan equation follows from the definition of the bracket. -/
lemma mextDeriv_leftMaurerCartan_one [IsRCLikeNormedField 𝕜] [LieGroup I ∞ G]
    (X Y : GroupLieAlgebra I G) :
    mextDeriv I (ofLinear I (leftMaurerCartan I (G := G))) 1 ![X, Y] = -⁅X, Y⁆ := by
  have : LieGroup I (minSmoothness 𝕜 3) G := LieGroup.of_le (n := ∞) (by simp)
  have hid (V : GroupLieAlgebra I G) : mulInvariantVectorField V 1 = V :=
    (leftMaurerCartan_one_apply I _).symm.trans (leftMaurerCartan_mulInvariantVectorField I 1 V)
  have h := mextDeriv_ofLinear_apply_vectorField_of_const
    (mdiffFormAt_leftMaurerCartan I (1 : G))
    (mdifferentiableAt_mulInvariantVectorField X) (mdifferentiableAt_mulInvariantVectorField Y)
    (fun x => leftMaurerCartan_mulInvariantVectorField I x X)
    (fun x => leftMaurerCartan_mulInvariantVectorField I x Y)
  rw [hid, hid] at h; exact h.trans (congrArg Neg.neg (leftMaurerCartan_one_apply I _))

/-- The Maurer–Cartan structure equation `dθ_L(v, w) = -⁅θ_L v, θ_L w⁆`. -/
lemma mextDeriv_leftMaurerCartan [IsRCLikeNormedField 𝕜] [LieGroup I ∞ G]
    (g : G) (v w : TangentSpace I g) :
    mextDeriv I (ofLinear I (leftMaurerCartan I (G := G))) g ![v, w] =
      -⁅leftMaurerCartan I g v, leftMaurerCartan I g w⁆ := by
  let θ := ofLinear I (leftMaurerCartan I (G := G))
  have hinv : mpullback I I (g⁻¹ * ·) θ = θ := by
    ext x ξ; exact leftMaurerCartan_mfderiv_mul_left_apply I (n := ∞) (by simp) g⁻¹ x (ξ 0)
  have hnat := mextDeriv_mpullback (mdiffFormAt_leftMaurerCartan I (g⁻¹ * g))
    (contMDiff_mul_left (I := I) (n := ∞) (a := g⁻¹) |>.contMDiffAt (x := g)) (by simp)
  rw [hinv] at hnat; rw [hnat, mpullback_apply,
    show (fun i : Fin 2 => mfderiv I I (g⁻¹ * ·) g (![v, w] i)) =
      (![leftMaurerCartan I g v, leftMaurerCartan I g w] : Fin 2 → TangentSpace I (g⁻¹ * g)) by
      funext i; fin_cases i <;> rfl]
  exact (congrArg (fun a => mextDeriv I θ a ![_, _]) (inv_mul_cancel g)).trans
    (mextDeriv_leftMaurerCartan_one I _ _)

end MaurerCartanEquation

/-!
## F. Differential of the adjoint action (`d(Ad) = ad`)
-/

open DifferentialForm Filter

section AdjointDeriv

/-- The Lie bracket on `GroupLieAlgebra I G` is antisymmetric. -/
lemma lie_swap (X Y : GroupLieAlgebra I G) : ⁅X, Y⁆ = -⁅Y, X⁆ := by
  rw [GroupLieAlgebra.bracket_def, GroupLieAlgebra.bracket_def]
  exact VectorField.mlieBracket_swap_apply

/-- The Lie bracket on `GroupLieAlgebra I G` vanishes when its first argument is `0`. -/
@[simp] lemma zero_lie_eq_zero (Y : GroupLieAlgebra I G) : ⁅(0 : GroupLieAlgebra I G), Y⁆ = 0 := by
  have h0 : mulInvariantVectorField (0 : GroupLieAlgebra I G) = 0 := funext fun _ => map_zero _
  rw [GroupLieAlgebra.bracket_def, h0, VectorField.mlieBracket_zero_left]; rfl

/-- The differential of group inversion at the identity is `-id`. -/
lemma mfderiv_inv_one [LieGroup I ∞ G] :
    mfderiv I I (Inv.inv : G → G) (1 : G) = -ContinuousLinearMap.id 𝕜 _ := by
  ext X
  have hmc := leftMaurerCartan_mfderiv_inv I (n := ∞) (by simp) (1 : G) X
  rw [rightMaurerCartan_eq_adjoint_leftMaurerCartan I (n := ∞) (by simp),
    adjoint_one I (n := ∞) (by simp), ContinuousLinearMap.id_apply,
    leftMaurerCartan_one_apply] at hmc
  exact (leftMaurerCartan_one_apply I _).symm.trans ((congrArg (fun u : G =>
    leftMaurerCartan I u (mfderiv I I (Inv.inv : G → G) (1 : G) X)) inv_one).symm.trans hmc)

/-- For fixed `Y ∈ 𝔤`, `g ↦ Ad_g Y` is a differentiable `GroupLieAlgebra`-valued `0`-form. -/
lemma mdiffFormAt_ofFun_adjoint [LieGroup I ∞ G] (g : G) (Y : GroupLieAlgebra I G) :
    MDiffFormAt I (ofFun I fun h : G => adjoint I h Y) g :=
  (mdiffFormAt_ofFun_of_mdifferentiableAt (((contMDiff_adjoint I).comp
    (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.mdifferentiableAt (by simp))).comp_clm
    (tangentSpaceCastModel I (1 : G)).symm.toContinuousLinearMap

/-- For fixed `Y ∈ 𝔤`, `g ↦ Ad_{g⁻¹} Y` is a differentiable `GroupLieAlgebra`-valued `0`-form. -/
lemma mdiffFormAt_ofFun_adjoint_inv [LieGroup I ∞ G] (g : G) (Y : GroupLieAlgebra I G) :
    MDiffFormAt I (ofFun I fun h : G => adjoint I h⁻¹ Y) g :=
  (mdiffFormAt_ofFun_of_mdifferentiableAt (((contMDiff_adjoint I).comp
    ((contMDiff_inv (I := I) (n := ∞)).prodMk contMDiff_const)).contMDiffAt.mdifferentiableAt
      (by simp))).comp_clm (tangentSpaceCastModel I (1 : G)).symm.toContinuousLinearMap

/-- Differentiating `h ↦ Ad_{h⁻¹} Y` at any `g : G` in direction `v` yields
`-⁅θ_L(g)(v), Ad_{g⁻¹} Y⁆`. -/
lemma mextDeriv_adjoint_inv [IsRCLikeNormedField 𝕜] [LieGroup I ∞ G]
    (g : G) (v : TangentSpace I g) (Y : GroupLieAlgebra I G) :
    mextDeriv I (ofFun I fun h : G => adjoint I h⁻¹ Y) g ![v] =
      -⁅leftMaurerCartan I g v, adjoint I g⁻¹ Y⁆ := by
  let θ := ofLinear I (leftMaurerCartan I (G := G))
  let μ := fun z : G × G => z.1 * z.2
  let α : ∀ z : G × G, TangentSpace (I.prod I) z →L[𝕜] GroupLieAlgebra I G :=
    fun z => (leftMaurerCartan I (μ z)).comp (mfderiv (I.prod I) I μ z)
  have hμ : ContMDiffAt (I.prod I) I ∞ μ (1, g) := (contMDiff_mul I ∞).contMDiffAt
  have hθ := mdiffFormAt_leftMaurerCartan I (μ (1, g))
  have hα : MDiffFormAt (I.prod I) (ofLinear (I.prod I) α) (1, g) := hθ.mpullback hμ (by simp)
  have hnat := congrArg (· ![(Y, 0), (0, v)]) (mextDeriv_mpullback hθ hμ (by simp))
  have hvert (x y : G) (u : TangentSpace I y) : α (x, y) (0, u) = leftMaurerCartan I y u :=
    (leftMaurerCartan_mfderiv_mul I (n := ∞) (by simp) x y (0, u)).trans
      ((congrArg (· + _) ((congrArg _ (map_zero (leftMaurerCartan I x))).trans (map_zero _))).trans
        (zero_add _))
  have hbase (y : G) : α (1, y) (Y, 0) = adjoint I y⁻¹ Y :=
    (leftMaurerCartan_mfderiv_mul I (n := ∞) (by simp) 1 y (Y, 0)).trans
      ((congrArg₂ (· + ·) (congrArg _ (leftMaurerCartan_one_apply I Y)) (map_zero _)).trans
        (add_zero _))
  have h := (mextDeriv_ofLinear_prod_base_vertical (α := α) Y v (β₂ := leftMaurerCartan I)
    hvert hbase (mdiffFormAt_ofFun_adjoint_inv I g Y) hα).symm.trans hnat
  rw [mpullback_apply] at h
  let dμ := mfderiv (I.prod I) I μ (1, g)
  have hpair : (fun i => dμ (![((Y, 0) : TangentSpace (I.prod I) ((1 : G), g)), (0, v)] i)) =
      ![dμ (Y, 0), dμ (0, v)] := (FinVec.map_eq dμ ![(Y, 0), (0, v)]).symm
  have h' := (h.trans (congrArg (mextDeriv I θ (μ (1, g))) hpair)).trans
      (mextDeriv_leftMaurerCartan I (μ (1, g)) (dμ (Y, 0)) (dμ (0, v)))
  exact (neg_injective (h'.trans (congrArg₂ (fun a b => -⁅a, b⁆) (hbase g) (hvert 1 g v)))).trans
    (lie_swap I _ _)

/-- Differentiating the adjoint action at the identity in direction `X` yields the Lie bracket
`⁅X, Y⁆`. -/
lemma mextDeriv_adjoint_one [IsRCLikeNormedField 𝕜] [LieGroup I ∞ G]
    (X Y : GroupLieAlgebra I G) :
    mextDeriv I (ofFun I fun g : G => adjoint I g Y) (1 : G) ![X] = ⁅X, Y⁆ := by
  have heq : ofFun I (fun h : G => adjoint I h Y) =
      mpullback I I Inv.inv (ofFun I fun h : G => adjoint I h⁻¹ Y) := by ext h v; simp
  have hnat := congrArg (· ![X]) (mextDeriv_mpullback (r := ∞)
    (by rw [inv_one]; exact mdiffFormAt_ofFun_adjoint_inv I 1 Y)
    ((contMDiff_inv (I := I) (n := ∞)).contMDiffAt (x := (1 : G))) (by simp))
  have h := mextDeriv_adjoint_inv I 1 X Y
  rw [leftMaurerCartan_one_apply, inv_one, adjoint_one I (n := ∞) (by simp),
    ContinuousLinearMap.id_apply] at h
  rw [heq, hnat, mpullback_apply]
  refine (congrArg (fun u : G => mextDeriv I (ofFun I fun h : G => adjoint I h⁻¹ Y) u
      (fun i => mfderiv I I (Inv.inv : G → G) (1 : G) (![X] i))) inv_one).trans ?_
  have hneg : (fun i : Fin 1 => mfderiv I I (Inv.inv : G → G) (1 : G) (![X] i)) =
      Function.update (![X] : Fin 1 → TangentSpace I (1 : G)) 0 ((-1 : 𝕜) • X) := by
    funext i; fin_cases i
    exact (DFunLike.congr_fun (mfderiv_inv_one I (G := G)) X).trans (neg_one_smul 𝕜 X).symm
  rw [hneg, ContinuousAlternatingMap.map_update_smul, neg_one_smul,
    show Function.update (![X] : Fin 1 → TangentSpace I (1 : G)) 0 X = ![X] by
      funext i; fin_cases i; rfl, h, neg_neg]

end AdjointDeriv

end GroupLieAlgebra
