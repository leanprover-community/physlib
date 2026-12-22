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

section LocalGaugeTransform

variable {G : GlobalGaugeGroup κ} {d : ℕ}

/-- A smooth local gauge transformation `U : SpaceTime d → G.toSubgroup` is smooth as a
  matrix-valued map into `Matrix κ κ ℂ`. -/
lemma contDiff_val
    (U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯) :
    ContDiff ℝ ∞ fun x => ((U x).1 : Matrix κ κ ℂ) :=
  contDiff_matrix_iff_entries.2 fun i j =>
    contMDiff_iff_contDiff.1 ((contMDiff_iff_entries.1 U.contMDiff) i j)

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
  ext i j
  rw [← mfderiv_entry_one G i j]
  let φU : SpaceTime d → (κ → κ → ℂ) := fun y a b => ((U y).1 : Matrix κ κ ℂ) a b
  have hφU : ContMDiff 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, κ → κ → ℂ) ∞ φU :=
    contMDiff_pi_module_iff.2 fun a => contMDiff_pi_module_iff.2 fun b =>
      (contMDiff_iff_entries.1 U.contMDiff) a b
  let Rij : (κ → κ → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A => ∑ k : κ, A i k * (↑(U x).1⁻¹ : Matrix κ κ ℂ) k j
      map_add' := fun A B => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A => by
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
        congr 1; funext k; ring }
  have hcomp : (fun h : G.toSubgroup => (h.1 : Matrix κ κ ℂ) i j) ∘
      (· * (U x)⁻¹) ∘ (U : SpaceTime d → G.toSubgroup) = Rij ∘ φU := by
    funext y
    simp only [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
      Matrix.mul_apply, Rij, φU, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]
  have hU_at := U.contMDiff.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)
  have hR_at := (contMDiff_mul_right (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra G)) (n := ∞)
    (a := (U x)⁻¹)).contMDiffAt (x := U x) |>.mdifferentiableAt (by simp)
  have hent := (contMDiff_entry G i j (r := ∞)).contMDiffAt (x := U x * (U x)⁻¹)
    |>.mdifferentiableAt (by simp)
  have hφU_at := hφU.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)
  have huniq := ((hent.hasMFDerivAt.comp x
      (hR_at.hasMFDerivAt.comp x hU_at.hasMFDerivAt)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp.symm)).mfderiv.symm.trans
    (Rij.hasFDerivAt.hasMFDerivAt.comp x hφU_at.hasMFDerivAt).mfderiv
  have hV := congrArg (fun M => M v) huniq
  have hux : U x * (U x)⁻¹ = 1 := mul_inv_cancel (U x)
  have hLHS : mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, ℂ)
      (fun h : G.toSubgroup => (h.1 : Matrix κ κ ℂ) i j) 1
      (GroupLieAlgebra.rightMaurerCartan 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
        (mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x v)) =
      mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, ℂ)
        (fun h : G.toSubgroup => (h.1 : Matrix κ κ ℂ) i j) (U x * (U x)⁻¹)
        (mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
          (· * (U x)⁻¹) (U x)
          (mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x v)) := by
    rw [GroupLieAlgebra.rightMaurerCartan_apply]
    generalize mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (· * (U x)⁻¹) (U x)
      (mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x v) = w
    revert w
    generalize U x * (U x)⁻¹ = q at hux ⊢
    subst hux
    intro w
    rfl
  rw [hLHS]
  refine hV.trans ?_
  let e : (κ → κ → ℂ) ≃L[ℝ] Matrix κ κ ℂ :=
    LinearEquiv.toContinuousLinearEquiv (Matrix.ofLinearEquiv ℝ)
  have hφ_fderiv : ∀ a b, mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, κ → κ → ℂ) φU x v a b =
      fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x v a b := fun a b => by
    have hdiff : DifferentiableAt ℝ φU x :=
      (contMDiff_iff_contDiff.1 hφU).differentiable (by simp) x
    have hf : fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x =
        e.toContinuousLinearMap.comp (fderiv ℝ φU x) :=
      (e.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    rw [mfderiv_eq_fderiv, hf]
    rfl
  change ∑ k : κ, mfderiv 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, κ → κ → ℂ) φU x v i k *
      (↑(U x).1⁻¹ : Matrix κ κ ℂ) k j =
    (fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x v * (↑(U x).1⁻¹ : Matrix κ κ ℂ)) i j
  simp only [hφ_fderiv, Matrix.mul_apply]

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
      (G.adjoint g (show ClosedSubgroupLieAlgebra G from X).toSubmodule : Matrix κ κ ℂ) := by
  ext i j
  rw [← mfderiv_entry_one G i j]
  let φ : G.toSubgroup → (κ → κ → ℂ) := fun h a b => (h.1 : Matrix κ κ ℂ) a b
  have hφ : ContMDiff 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, κ → κ → ℂ) ∞ φ :=
    contMDiff_pi_module_iff.2 fun a => contMDiff_pi_module_iff.2 fun b => contMDiff_entry G a b
  let Cij : (κ → κ → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A => ∑ k : κ, ∑ l : κ,
        (g.1 : Matrix κ κ ℂ) i k * A k l * (↑g.1⁻¹ : Matrix κ κ ℂ) l j
      map_add' := fun A B => by simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A => by
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
        congr 1; funext k; congr 1; funext l; ring }
  have hcomp : (fun h : G.toSubgroup => (h.1 : Matrix κ κ ℂ) i j) ∘
      (fun y : G.toSubgroup => g * y * g⁻¹) = Cij ∘ φ := by
    funext y
    simp only [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
      Matrix.mul_apply, Cij, φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hconj := ((contMDiff_mul_right (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra G)) (n := ∞)
      (a := g⁻¹)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra G)) (n := ∞) (a := g))).contMDiffAt
    (x := (1 : G.toSubgroup)) |>.mdifferentiableAt (by simp)
  have hent := (contMDiff_entry G i j (r := ∞)).contMDiffAt (x := g * 1 * g⁻¹)
    |>.mdifferentiableAt (by simp)
  have hφ1 := hφ.contMDiffAt (x := (1 : G.toSubgroup)) |>.mdifferentiableAt (by simp)
  have huniq := ((hent.hasMFDerivAt.comp (1 : G.toSubgroup)
      hconj.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp.symm)).mfderiv.symm.trans
    (Cij.hasFDerivAt.hasMFDerivAt.comp (1 : G.toSubgroup) hφ1.hasMFDerivAt).mfderiv
  have hX := congrArg (fun M => M X) huniq
  have h1 : g * (1 : G.toSubgroup) * g⁻¹ = 1 := by simp
  have hLHS : mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, ℂ)
      (fun h : G.toSubgroup => (h.1 : Matrix κ κ ℂ) i j) 1
      (GroupLieAlgebra.adjoint 𝓘(ℝ, ClosedSubgroupLieAlgebra G) g X) =
      mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, ℂ)
        (fun h : G.toSubgroup => (h.1 : Matrix κ κ ℂ) i j) (g * 1 * g⁻¹)
        (mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
          (fun y => g * y * g⁻¹) 1 X) := by
    rw [GroupLieAlgebra.adjoint_apply]
    generalize mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (fun y => g * y * g⁻¹) 1 X = w
    revert w
    generalize g * (1 : G.toSubgroup) * g⁻¹ = q at h1 ⊢
    subst h1
    intro w
    rfl
  rw [hLHS]
  refine hX.trans ?_
  change ∑ k : κ, ∑ l : κ,
      (g.1 : Matrix κ κ ℂ) i k *
        mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra G) 𝓘(ℝ, κ → κ → ℂ) φ (1 : G.toSubgroup) X k l *
        (↑g.1⁻¹ : Matrix κ κ ℂ) l j =
    (G.adjoint g (show ClosedSubgroupLieAlgebra G from X).toSubmodule : Matrix κ κ ℂ) i j
  have hadj : (G.adjoint g (show ClosedSubgroupLieAlgebra G from X).toSubmodule : Matrix κ κ ℂ) =
      (g.1 : Matrix κ κ ℂ) * (show ClosedSubgroupLieAlgebra G from X).val *
        (↑g.1⁻¹ : Matrix κ κ ℂ) :=
    GlobalGaugeGroup.adjoint_val g (show ClosedSubgroupLieAlgebra G from X).toSubmodule
  rw [hadj, Matrix.mul_apply]
  simp only [φ, mfderiv_entries_one G X, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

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
      (show ClosedSubgroupLieAlgebra G from A.form x v).toSubmodule)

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
