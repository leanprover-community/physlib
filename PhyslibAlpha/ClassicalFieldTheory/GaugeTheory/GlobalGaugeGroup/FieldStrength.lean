/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Connection

/-!
# Matrix field strength on spacetime

The Yang–Mills field strength of a matrix gauge potential and its gauge covariance on spacetime.

## i. Overview

For a global gauge group `G`, a smooth gauge potential `A` on Minkowski spacetime has geometric
field strength `A.fieldStrength`, the pullback of the curvature of the corresponding principal
connection along the identity section. Through `Matrix.ClosedSubgroup.lieMatrix G`, which takes
the Lie bracket to the matrix commutator (`Matrix.ClosedSubgroup.lieMatrix_bracket`), the local
Yang–Mills formula `F_A(v, w) = dA(v, w) + ⁅A v, A w⁆` becomes the familiar matrix formula
`F_A(x; v, w) = ∂_v A(x, w) − ∂_w A(x, v) + [A(x, v), A(x, w)]`
(`GlobalGaugeGroup.gaugePotential_fieldStrength_val`). Since `lieMatrix G` takes the adjoint
action to matrix conjugation (`Matrix.ClosedSubgroup.lieMatrix_adjoint`), the field strength
transforms covariantly, `F_{U • A} = U F_A U⁻¹`
(`GlobalGaugeGroup.gaugePotential_fieldStrength_smul_val`).

For a unitary gauge group, the physics field strength `(-i) • F_A` is Hermitian
(`GlobalGaugeGroup.isHermitian_neg_I_smul_gaugePotential_fieldStrength_val`) and, in terms of the
Hermitian potential `a = −i A`, reads `∂_v a(w) − ∂_w a(v) + i [a(v), a(w)]`
(`GlobalGaugeGroup.neg_I_smul_gaugePotential_fieldStrength_val`).

## ii. Key results

- `GlobalGaugeGroup.gaugePotential_fieldStrength_val` : the matrix Yang–Mills field strength
  formula `∂_v A(w) − ∂_w A(v) + [A(v), A(w)]`.
- `GlobalGaugeGroup.contDiff_gaugePotential_fieldStrength_val` : matrix smoothness of the field
  strength on spacetime.
- `GlobalGaugeGroup.gaugePotential_fieldStrength_smul_val` : matrix gauge covariance
  `F_{U • A} = U F_A U⁻¹`.
- `GlobalGaugeGroup.neg_I_smul_gaugePotential_fieldStrength_val` and
  `GlobalGaugeGroup.isHermitian_neg_I_smul_gaugePotential_fieldStrength_val` : Hermitian physics
  convention `(-i) • F_A = ∂_v a(w) − ∂_w a(v) + i [a(v), a(w)]`.

## iii. Table of contents

- A. Matrix field strength and its gauge covariance
- B. Hermitian physics convention

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open DifferentialForm GaugeTheory GroupLieAlgebra Matrix Matrix.ClosedSubgroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace GlobalGaugeGroup

variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : GlobalGaugeGroup κ} {d : ℕ}

/-!
## A. Matrix field strength and its gauge covariance
-/

/-- The matrix Yang–Mills field strength on Minkowski spacetime equals the antisymmetrized
  directional derivative of the gauge potential plus its matrix commutator. -/
lemma gaugePotential_fieldStrength_val
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) (x v w : SpaceTime d) :
    lieMatrix G (A.fieldStrength.form x ![v, w]) =
      fderiv ℝ (fun y => lieMatrix G (A.form y w)) x v -
        fderiv ℝ (fun y => lieMatrix G (A.form y v)) x w +
        (lieMatrix G (A.form x v) * lieMatrix G (A.form x w) -
          lieMatrix G (A.form x w) * lieMatrix G (A.form x v)) := by
  have : IsNormableSpace ℝ (Matrix κ κ ℂ) := isNormableSpace_of_finiteDimensional
  let ωM : SpaceTime d → SpaceTime d [⋀^Fin 1]→L[ℝ] Matrix κ κ ℂ :=
    fun y => (lieMatrix G).compContinuousAlternatingMap (ofLinear 𝓘(ℝ, SpaceTime d) A.form y)
  have hcomp := mextDeriv_comp_clm (lieMatrix G) (A.mdiffFormAt_form x)
  have hdiff : DifferentiableAt ℝ ωM x :=
    mdiffFormAt_normedSpace_iff.1 ((A.mdiffFormAt_form x).comp_clm (lieMatrix G))
  rw [A.fieldStrength_eq_mextDeriv_add_bracket x v w, map_add,
    Matrix.ClosedSubgroup.lieMatrix_bracket G]
  congr 1
  have hv := congrArg (· ![v, w]) (hcomp.symm.trans (mextDeriv_eq_extDeriv ωM x))
  exact hv.trans ((extDeriv_apply hdiff ![v, w]).trans (by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
    rfl))

/-- For fixed directions `v` and `w`, the matrix field strength `x ↦ F_A(x; v, w)` is smooth
  on spacetime. -/
lemma contDiff_gaugePotential_fieldStrength_val
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) (v w : SpaceTime d) :
    ContDiff ℝ ∞ fun x : SpaceTime d => lieMatrix G (A.fieldStrength.form x ![v, w]) := by
  have hA (u : SpaceTime d) : ContDiff ℝ ∞ fun y : SpaceTime d => lieMatrix G (A.form y u) :=
    (contDiff_gaugePotential_val A).comp (contDiff_id.prodMk contDiff_const)
  rw [show (fun x => lieMatrix G (A.fieldStrength.form x ![v, w])) = _ from
    funext fun x => gaugePotential_fieldStrength_val A x v w]
  exact (((((hA w).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
    (((hA v).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).add
    (((hA v).mul (hA w)).sub ((hA w).mul (hA v))))

/-- The matrix field strength on Minkowski spacetime transforms by pointwise conjugation under a
  smooth gauge transformation. -/
lemma gaugePotential_fieldStrength_smul_val
    (U : C^∞⟮𝓘(ℝ, SpaceTime d), SpaceTime d; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) (x v w : SpaceTime d) :
    lieMatrix G ((U • A).fieldStrength.form x ![v, w]) =
      ((U x).1 : Matrix κ κ ℂ) * lieMatrix G (A.fieldStrength.form x ![v, w]) *
        (↑(U x).1⁻¹ : Matrix κ κ ℂ) := by
  rw [GaugeTheory.GaugePotential.fieldStrength_smul U A, FieldStrength.smul_form,
    lieMatrix_adjoint]

/-!
## B. Hermitian physics convention
-/

/-- In the Hermitian physics convention `a = −i A`, the field strength `(-i) • F_A` satisfies
  `∂_v a(w) − ∂_w a(v) + i [a(v), a(w)]`. -/
lemma neg_I_smul_gaugePotential_fieldStrength_val
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) (x v w : SpaceTime d) :
    (-Complex.I) • lieMatrix G (A.fieldStrength.form x ![v, w]) =
      fderiv ℝ (fun y => (-Complex.I) • lieMatrix G (A.form y w)) x v -
        fderiv ℝ (fun y => (-Complex.I) • lieMatrix G (A.form y v)) x w +
        Complex.I • (((-Complex.I) • lieMatrix G (A.form x v)) *
            ((-Complex.I) • lieMatrix G (A.form x w)) -
          ((-Complex.I) • lieMatrix G (A.form x w)) *
            ((-Complex.I) • lieMatrix G (A.form x v))) := by
  have hsmul (u z : SpaceTime d) :
      fderiv ℝ (fun y => (-Complex.I) • lieMatrix G (A.form y u)) x z =
        (-Complex.I) • fderiv ℝ (fun y => lieMatrix G (A.form y u)) x z :=
    congrArg (· z) (((((-Complex.I) • ContinuousLinearMap.id ℂ (Matrix κ κ ℂ)).restrictScalars
      ℝ).hasFDerivAt.comp x (((contDiff_gaugePotential_val A).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasFDerivAt).fderiv)
  rw [gaugePotential_fieldStrength_val, hsmul w v, hsmul v w, smul_add, smul_sub]
  congr 1
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, neg_mul, mul_neg, neg_neg,
    Complex.I_mul_I, mul_one]

/-- For a unitary gauge group, the physics field strength `(-i) • F_A` is Hermitian. -/
lemma isHermitian_neg_I_smul_gaugePotential_fieldStrength_val
    (hG : ∀ g ∈ G.toSubgroup, star (g : Matrix κ κ ℂ) * g = 1)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime d) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      (SpaceTime d) G.toSubgroup) (x v w : SpaceTime d) :
    ((-Complex.I) • lieMatrix G (A.fieldStrength.form x ![v, w])).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose,
    star_eq_neg_of_mem_lieAlgebra G hG (lieMatrix_mem G (A.fieldStrength.form x ![v, w]))]
  simp

end GlobalGaugeGroup
