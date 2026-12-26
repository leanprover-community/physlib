/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.LieAlgebra.Adjoint
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalBundle.Trivial
public import PhyslibAlpha.Mathematics.Geometry.Manifold.LieGroup.MatrixClosedSubgroup

/-!
# Matrix connections and gauge transformations on the trivial gauge bundle

The trivial principal bundle over Minkowski spacetime for a global gauge group `G`, together with
matrix-valued formulas for smooth local gauge transformations, principal connections, gauge
potentials, the active gauge transformation law, and the Hermitian physics convention `a = −i A`.

## i. Overview

Minkowski spacetime `SpaceTime d` is contractible, so every principal `G`-bundle over it is
isomorphic to the canonical trivial bundle `G.TrivialBundle d := Bundle.Trivial (SpaceTime d)
G.toSubgroup`. By the Matrix Closed Subgroup Theorem (`Matrix.ClosedSubgroup.instLieGroup`), every
global gauge group `G` is a real analytic Lie group modelled on `Matrix.ClosedSubgroupLieAlgebra G`.
Smooth gauge transformations of `G.TrivialBundle d` therefore correspond to smooth maps
`U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯`
(`GaugeTheory.smoothGaugeTransforms.trivialEquiv`), and smooth principal connections
`GaugeTheory.PrincipalConnection` on `G.TrivialBundle d` correspond to smooth spacetime gauge
potentials `GaugeTheory.GaugePotential` (`GaugeTheory.PrincipalConnection.trivialPotentialEquiv`).

This file specializes the general geometric theory to matrix gauge groups:
- `GlobalGaugeGroup.contDiff_val`, `GlobalGaugeGroup.contDiff_inv_val`,
  `GlobalGaugeGroup.rightMaurerCartan_val`, and `GlobalGaugeGroup.contDiff_rightMaurerCartan_val`
  identify `U^* θ_R` with the smooth matrix right logarithmic derivative `(∂_v U)(x) U(x)⁻¹`.
- `GlobalGaugeGroup.groupLieAlgebra_adjoint_val` identifies `GroupLieAlgebra.adjoint` with matrix
  conjugation `X ↦ g X g⁻¹`, and `GlobalGaugeGroup.contDiff_gaugePotential_val` gives joint matrix
  smoothness of any geometric gauge potential.
- `GlobalGaugeGroup.gaugePotential_smul_form_val` and
  `GlobalGaugeGroup.principalConnection_smul_trivialPotential_val` express the geometric gauge
  action `A ↦ Ad_U A − U^* θ_R` as the matrix formula `A ↦ U A U⁻¹ − (∂U) U⁻¹`.
- For a unitary gauge group, `A` is anti-Hermitian and the physics potential `a = −i A` is
  Hermitian (`GlobalGaugeGroup.isHermitian_neg_I_smul_gaugePotential_val`), transforming as
  `a ↦ U a U⁻¹ + i (∂U) U⁻¹` (`GlobalGaugeGroup.neg_I_smul_gaugePotential_smul_form_val`).

## ii. Key results

- `GlobalGaugeGroup.TrivialBundle` : the canonical trivial principal `G`-bundle over spacetime.
- `GlobalGaugeGroup.contDiff_val` : a smooth local gauge transformation is smooth as a
  matrix-valued map on spacetime.
- `GlobalGaugeGroup.rightMaurerCartan_val` : the pullback right Maurer–Cartan form `U^* θ_R`
  equals the matrix right logarithmic derivative `(∂_v U)(x) U(x)⁻¹`.
- `GlobalGaugeGroup.groupLieAlgebra_adjoint_val` : compatibility of `GroupLieAlgebra.adjoint` with
  matrix conjugation `G.adjoint`.
- `GlobalGaugeGroup.contDiff_gaugePotential_val` : matrix smoothness of a geometric
  `GaugeTheory.GaugePotential` on spacetime.
- `GlobalGaugeGroup.gaugePotential_smul_form_val` : the matrix gauge transformation law
  `A ↦ U A U⁻¹ − (∂U) U⁻¹`.
- `GlobalGaugeGroup.neg_I_smul_gaugePotential_smul_form_val` : the same law for the physics
  potential `a = −i A`, with shift `+i (∂U) U⁻¹`.
- `GlobalGaugeGroup.isHermitian_neg_I_smul_gaugePotential_val` : for a unitary gauge group the
  physics potential `a = −i A` is Hermitian.
- `GlobalGaugeGroup.principalConnection_smul_trivialPotential_val` : matrix gauge transformation
  law for the identity-section potential of a principal connection on `G.TrivialBundle d`.

## iii. Table of contents

- A. The trivial principal bundle and smooth local gauge transformations
- B. Adjoint action and matrix smoothness of gauge potentials
- C. Matrix gauge transformation law and Hermitian physics convention

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle GaugeTheory GroupLieAlgebra Matrix Matrix.ClosedSubgroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace GlobalGaugeGroup

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-!
## A. The trivial principal bundle and smooth local gauge transformations
-/

/-- The trivial principal `G`-bundle `SpaceTime d × G` over spacetime, whose fiber over each
  point is a copy of the global gauge group `G`. -/
abbrev TrivialBundle (G : GlobalGaugeGroup κ) (d : ℕ) : SpaceTime d → Type :=
  Bundle.Trivial (SpaceTime d) G.toSubgroup

attribute [local instance] Matrix.ClosedSubgroup.matrixChartedSpace

section LocalGaugeTransform

variable {G : GlobalGaugeGroup κ} {d : ℕ}

/-- A smooth local gauge transformation `U : SpaceTime d → G.toSubgroup` is smooth as a
  matrix-valued map into `Matrix κ κ ℂ`. -/
lemma contDiff_val
    (U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯) :
    ContDiff ℝ ∞ fun x => ((U x).1 : Matrix κ κ ℂ) :=
  contMDiff_iff_contDiff.1 ((Matrix.ClosedSubgroup.contMDiff_val G).comp U.contMDiff)

/-- The pointwise inverse of a smooth local gauge transformation is smooth as a matrix-valued
  map into `Matrix κ κ ℂ`. -/
lemma contDiff_inv_val
    (U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯) :
    ContDiff ℝ ∞ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) :=
  contDiff_val U⁻¹

/-- The pullback right Maurer–Cartan form `U^* θ_R` of a smooth local gauge transformation
  `U : SpaceTime d → G.toSubgroup` equals the matrix right logarithmic derivative
  `(∂_v U)(x) U(x)⁻¹`. -/
lemma rightMaurerCartan_val
    (U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (x v : SpaceTime d) :
    (show ClosedSubgroupLieAlgebra G from GroupLieAlgebra.rightMaurerCartan
        𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
        (mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x v)).val =
      fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x v * (↑(U x).1⁻¹ : Matrix κ κ ℂ) := by
  let R := (ContinuousLinearMap.mul ℝ (Matrix κ κ ℂ)).flip (↑(U x).1⁻¹ : Matrix κ κ ℂ)
  have hval := (Matrix.ClosedSubgroup.contMDiff_val G (r := ∞)).mdifferentiable (by simp) 1
  have hU := U.contMDiff.mdifferentiable (by simp) x
  have hR := (contMDiff_mul_right (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra G)) (n := ∞)
    (a := (U x)⁻¹)).mdifferentiable (by simp) (U x)
  have h := mfderiv_comp_apply_of_eq x hval (hR.comp x hU) (mul_inv_cancel (U x)) v
  have hcomp := congrArg (fun w => (show ClosedSubgroupLieAlgebra G from w).val)
    (mfderiv_comp_apply x hR hU v)
  have hmat := (contDiff_val U).differentiable (by simp) x
  refine ((h.trans (mfderiv_val_one G _)).trans hcomp).symm.trans ?_
  exact congrArg (fun L => L v)
    (R.hasFDerivAt.hasMFDerivAt.comp x hmat.hasFDerivAt.hasMFDerivAt).mfderiv

/-- For a smooth local gauge transformation `U`, the matrix `(U^* θ_R)(x, v) = (∂_v U)(x) U(x)⁻¹`
  depends smoothly on `(x, v)`. -/
lemma contDiff_rightMaurerCartan_val
    (U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯) :
    ContDiff ℝ ∞ fun p : SpaceTime d × SpaceTime d =>
      (show ClosedSubgroupLieAlgebra G from GroupLieAlgebra.rightMaurerCartan
          𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U p.1)
          (mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U p.1 p.2)).val := by
  have heq : (fun p : SpaceTime d × SpaceTime d =>
      (show ClosedSubgroupLieAlgebra G from GroupLieAlgebra.rightMaurerCartan
          𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U p.1)
          (mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U p.1 p.2)).val) =
      fun p => fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) p.1 p.2 *
        (↑(U p.1).1⁻¹ : Matrix κ κ ℂ) :=
    funext fun p => rightMaurerCartan_val U p.1 p.2
  rw [heq]
  exact ((((contDiff_val U).fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
    contDiff_snd).mul ((contDiff_inv_val U).comp contDiff_fst)

end LocalGaugeTransform

/-!
## B. Adjoint action and matrix smoothness of gauge potentials
-/

/-- The Lie-group adjoint action `GroupLieAlgebra.adjoint` on `G.toSubgroup` agrees with matrix
  conjugation `G.adjoint`. -/
lemma groupLieAlgebra_adjoint_val {G : GlobalGaugeGroup κ} (g : G.toSubgroup)
    (X : GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra G) G.toSubgroup) :
    (show ClosedSubgroupLieAlgebra G from
        GroupLieAlgebra.adjoint 𝓘(ℝ, ClosedSubgroupLieAlgebra G) g X).val =
      (G.adjoint g (show ClosedSubgroupLieAlgebra G from X).toLinearLieAlgebra : Matrix κ κ ℂ) := by
  let C := ContinuousLinearMap.mulLeftRight ℝ (Matrix κ κ ℂ) g.1 (↑g.1⁻¹ : Matrix κ κ ℂ)
  have hval := (Matrix.ClosedSubgroup.contMDiff_val G (r := ∞)).mdifferentiable (by simp) 1
  have hconj := ((contMDiff_mul_right (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra G)) (n := ∞)
      (a := g⁻¹)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra G)) (n := ∞) (a := g))).contMDiffAt
    (x := (1 : G.toSubgroup)) |>.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (1 : G.toSubgroup) hval hconj (by simp) X
  have hmat := C.hasFDerivAt.hasMFDerivAt.comp (1 : G.toSubgroup) hval.hasMFDerivAt
  refine (h.trans (mfderiv_val_one G _)).symm.trans ?_
  exact (congrArg (fun L => L X) hmat.mfderiv).trans (congrArg C (mfderiv_val_one G X))

/-- A smooth geometric gauge potential on `SpaceTime d` valued in the Lie algebra of `G` is
  jointly smooth in `(x, v)` as a map into `Matrix κ κ ℂ`. -/
lemma contDiff_gaugePotential_val {G : GlobalGaugeGroup κ} {d : ℕ}
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) :
    ContDiff ℝ ∞ fun p : SpaceTime d × SpaceTime d =>
      (show ClosedSubgroupLieAlgebra G from A.form p.1 p.2).val := by
  let s : SpaceTime d → SpaceTime d → ClosedSubgroupLieAlgebra G := fun x v => A.form x v
  have hA : ContDiff ℝ ∞ (fun z : SpaceTime d × SpaceTime d => s z.1 z.2) :=
    contMDiff_tangentBundle_self_iff_contDiff.1
      ((contMDiff_mk_one_iff (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra G)) (G := G.toSubgroup)
        (s := fun v : TangentBundle 𝓘(ℝ, SpaceTime d) (SpaceTime d) => s v.proj v.snd)).1 A.smooth)
  exact contDiff_matrix_iff_entries.2 fun i j =>
    (ClosedSubgroupLieAlgebra.entryCLM G i j).contDiff.comp hA

/-!
## C. Matrix gauge transformation law and Hermitian physics convention
-/

variable {G : GlobalGaugeGroup κ} {d : ℕ}

/-- Matrix form of the active gauge transformation law `A ↦ Ad_U A − U^* θ_R`:
  `((U • A).form x v) = U(x) A(x, v) U(x)⁻¹ − (∂_v U)(x) U(x)⁻¹`. -/
lemma gaugePotential_smul_form_val
    (U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) (x v : SpaceTime d) :
    (show ClosedSubgroupLieAlgebra G from (U • A).form x v).val =
      ((U x).1 : Matrix κ κ ℂ) * (show ClosedSubgroupLieAlgebra G from A.form x v).val *
        (↑(U x).1⁻¹ : Matrix κ κ ℂ) -
      fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x v * (↑(U x).1⁻¹ : Matrix κ κ ℂ) := by
  have hsmul : (U • A).form x (show TangentSpace 𝓘(ℝ, SpaceTime d) x from v) =
      GroupLieAlgebra.adjoint 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x) (A.form x v) -
        GroupLieAlgebra.rightMaurerCartan 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
          (mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x v) :=
    GaugeTheory.GaugePotential.smul_form U A x v
  rw [hsmul]
  change (show ClosedSubgroupLieAlgebra G from
        GroupLieAlgebra.adjoint 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x) (A.form x v)).val -
      (show ClosedSubgroupLieAlgebra G from
        GroupLieAlgebra.rightMaurerCartan 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
          (mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x v)).val = _
  rw [groupLieAlgebra_adjoint_val, rightMaurerCartan_val]
  exact congrArg (· - _)
    (GlobalGaugeGroup.adjoint_val (U x)
      (show ClosedSubgroupLieAlgebra G from A.form x v).toLinearLieAlgebra)

/-- In the physics convention `a = −i A`, the additive shift is `+i (∂U) U⁻¹`. The identity
  holds in the ambient matrices; `a` is Hermitian when the gauge group is unitary
  (`isHermitian_neg_I_smul_gaugePotential_val`). -/
lemma neg_I_smul_gaugePotential_smul_form_val
    (U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) (x v : SpaceTime d) :
    (-Complex.I) • (show ClosedSubgroupLieAlgebra G from (U • A).form x v).val =
      ((U x).1 : Matrix κ κ ℂ) *
          ((-Complex.I) • (show ClosedSubgroupLieAlgebra G from A.form x v).val) *
          (↑(U x).1⁻¹ : Matrix κ κ ℂ) +
        Complex.I • (fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x v *
          (↑(U x).1⁻¹ : Matrix κ κ ℂ)) := by
  rw [gaugePotential_smul_form_val, smul_sub, mul_smul_comm, smul_mul_assoc, neg_smul, neg_smul,
    sub_neg_eq_add]

/-- For a unitary gauge group the physics potential `a = −i A` is Hermitian, since `A` takes
  values in the anti-Hermitian generators. -/
lemma isHermitian_neg_I_smul_gaugePotential_val
    (hG : ∀ g ∈ G.toSubgroup, star (g : Matrix κ κ ℂ) * g = 1)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) (x v : SpaceTime d) :
    ((-Complex.I) • (show ClosedSubgroupLieAlgebra G from A.form x v).val).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
    star_eq_neg_of_mem_lieAlgebra G hG (show ClosedSubgroupLieAlgebra G from A.form x v).mem]
  simp

/-- Matrix form of the active gauge transformation law for the identity-section potential of a
  principal connection on `G.TrivialBundle d`. -/
lemma principalConnection_smul_trivialPotential_val
    (f : GaugeTheory.smoothGaugeTransforms 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      G.toSubgroup (G.TrivialBundle d))
    (c : GaugeTheory.PrincipalConnection 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      G.toSubgroup (G.TrivialBundle d)) (x v : SpaceTime d) :
    (show ClosedSubgroupLieAlgebra G from (f • c).trivialPotential.form x v).val =
      ((GaugeTheory.smoothGaugeTransforms.trivialEquiv f x).1 : Matrix κ κ ℂ) *
          (show ClosedSubgroupLieAlgebra G from c.trivialPotential.form x v).val *
          (↑(GaugeTheory.smoothGaugeTransforms.trivialEquiv f x).1⁻¹ : Matrix κ κ ℂ) -
        fderiv ℝ (fun y =>
          ((GaugeTheory.smoothGaugeTransforms.trivialEquiv f y).1 : Matrix κ κ ℂ)) x v *
          (↑(GaugeTheory.smoothGaugeTransforms.trivialEquiv f x).1⁻¹ : Matrix κ κ ℂ) := by
  rw [GaugeTheory.PrincipalConnection.trivialPotential_smul, gaugePotential_smul_form_val]

end GlobalGaugeGroup
