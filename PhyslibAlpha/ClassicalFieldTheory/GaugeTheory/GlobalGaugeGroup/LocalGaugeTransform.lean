/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.LieAlgebra.Adjoint
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalBundle.GaugeTransform
/-!
# Local gauge transformations for global gauge groups

The trivial principal bundle over Minkowski spacetime for a global gauge group `G`, together with
differentiable and smooth local gauge transformations and their right logarithmic derivative.

## i. Overview

Minkowski spacetime `SpaceTime d` is contractible, so every principal `G`-bundle over it is
isomorphic to the canonical trivial bundle `G.TrivialBundle d := Bundle.Trivial (SpaceTime d)
G.toSubgroup`. By `GaugeTheory.GaugeTransform.trivialEquiv`, its continuous gauge transformations
correspond to continuous maps `U : C(SpaceTime d, G.toSubgroup)` under pointwise multiplication.

Those differentiable as maps into matrices form a subgroup,
`GlobalGaugeGroup.differentiableLocalGaugeTransforms`. For these, the right logarithmic
derivative `(∂_v U) U⁻¹`, the term by which `U` shifts a gauge field, takes values in the Lie
algebra (`GlobalGaugeGroup.rightLogDeriv`) and obeys the cocycle law
`∂(U V) (U V)⁻¹ = (∂U) U⁻¹ + U ((∂V) V⁻¹) U⁻¹`. Those smooth as maps into matrices form the
subgroup `GlobalGaugeGroup.smoothLocalGaugeTransforms`, which embeds into the geometric gauge
group `GaugeTheory.GaugeTransform G.toSubgroup (G.TrivialBundle d)` via
`GlobalGaugeGroup.toGaugeTransform`.

## ii. Key results

- `GlobalGaugeGroup.TrivialBundle` : the canonical trivial principal `G`-bundle over spacetime.
- `GlobalGaugeGroup.differentiableLocalGaugeTransforms` : the subgroup of local gauge
  transformations that are differentiable as maps into matrices.
- `GlobalGaugeGroup.rightLogDeriv` : the right logarithmic derivative `(∂_v U) U⁻¹`, valued in
  the Lie algebra.
- `GlobalGaugeGroup.rightLogDeriv_mul` : its cocycle law.
- `GlobalGaugeGroup.smoothLocalGaugeTransforms` : the subgroup of local gauge transformations
  that are smooth as maps into matrices.
- `GlobalGaugeGroup.toGaugeTransform` : the injective group homomorphism sending a smooth local
  gauge transformation to its bundle automorphism of `G.TrivialBundle d`.
- `GlobalGaugeGroup.contDiff_rightLogDeriv` : for a smooth gauge transformation, the right
  logarithmic derivative is smooth in the spacetime point and direction.

## iii. Table of contents

- A. The trivial principal bundle over spacetime
- B. Differentiable local gauge transformations
- C. Smooth local gauge transformations

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 3, §3.2. [ref: bleecker_1981]

-/

@[expose] public section

open Bundle GaugeTheory

namespace GlobalGaugeGroup

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-!

## A. The trivial principal bundle over spacetime

-/

/-- The trivial principal `G`-bundle `SpaceTime d × G` over spacetime, whose fiber over each
  point is a copy of the global gauge group `G`. -/
abbrev TrivialBundle (G : GlobalGaugeGroup κ) (d : ℕ) : SpaceTime d → Type :=
  Bundle.Trivial (SpaceTime d) G.toSubgroup

/-!

## B. Differentiable local gauge transformations

-/

section Differentiable

variable {G : GlobalGaugeGroup κ} {d : ℕ}

variable (G d) in
/-- The differentiable local gauge transformations: the continuous local gauge transformations
  `U : C(SpaceTime d, G.toSubgroup)` which are differentiable as maps into matrices. They form a
  subgroup, since products and inverses of differentiable maps into invertible matrices are
  differentiable. -/
def differentiableLocalGaugeTransforms : Subgroup C(SpaceTime d, G.toSubgroup) where
  carrier := {U | Differentiable ℝ fun x => ((U x).1 : Matrix κ κ ℂ)}
  mul_mem' {U V} hU hV := by
    let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
    change Differentiable ℝ fun x => ((U x).1 : Matrix κ κ ℂ) * ((V x).1 : Matrix κ κ ℂ)
    exact hU.mul hV
  one_mem' := by
    change Differentiable ℝ fun _ => (1 : Matrix κ κ ℂ)
    exact differentiable_const 1
  inv_mem' {U} hU := by
    let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
    change Differentiable ℝ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ)
    simp_rw [← Ring.inverse_unit]
    exact hU.inverse fun x => (U x).1.isUnit

/-- The right logarithmic derivative `v ↦ (∂_v U)(x) U(x)⁻¹` of a differentiable local gauge
  transformation `U` at `x`, a linear map from spacetime directions into the Lie algebra. It is
  the term by which `U` shifts a gauge field. -/
noncomputable def rightLogDeriv (U : G.differentiableLocalGaugeTransforms d) (x : SpaceTime d) :
    SpaceTime d →ₗ[ℝ] G.lieAlgebra where
  toFun v := ⟨fderiv ℝ (fun y => ((U.1 y).1 : Matrix κ κ ℂ)) x v * (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ),
    G.fderiv_mul_inv_mem_lieAlgebra (U.2 x) v⟩
  map_add' v w := Subtype.ext <| by simp [add_mul]
  map_smul' r v := Subtype.ext <| by simp

@[simp]
lemma rightLogDeriv_val (U : G.differentiableLocalGaugeTransforms d) (x v : SpaceTime d) :
    (rightLogDeriv U x v : Matrix κ κ ℂ) =
      fderiv ℝ (fun y => ((U.1 y).1 : Matrix κ κ ℂ)) x v * (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) :=
  rfl

/-- The constant gauge transformation `1` has vanishing right logarithmic derivative. -/
@[simp]
lemma rightLogDeriv_one (x : SpaceTime d) :
    rightLogDeriv (1 : G.differentiableLocalGaugeTransforms d) x = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change fderiv ℝ (fun _ => (1 : Matrix κ κ ℂ)) x v * _ = 0
  simp

/-- The cocycle law of the right logarithmic derivative,
  `∂(U V) (U V)⁻¹ = (∂U) U⁻¹ + U ((∂V) V⁻¹) U⁻¹`. It makes the shift of a gauge field by a
  gauge transformation compatible with composing gauge transformations. -/
lemma rightLogDeriv_mul (U V : G.differentiableLocalGaugeTransforms d) (x v : SpaceTime d) :
    rightLogDeriv (U * V) x v = rightLogDeriv U x v + G.adjoint (U.1 x) (rightLogDeriv V x v) := by
  let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
  set a : SpaceTime d → Matrix κ κ ℂ := fun y => ((U.1 y).1 : Matrix κ κ ℂ)
  set b : SpaceTime d → Matrix κ κ ℂ := fun y => ((V.1 y).1 : Matrix κ κ ℂ)
  have hab : (fun y => (((U * V).1 y).1 : Matrix κ κ ℂ)) = fun y => a y * b y := rfl
  have hd : fderiv ℝ (fun y => a y * b y) x v = a x * fderiv ℝ b x v + fderiv ℝ a x v * b x :=
    (congrArg (fun L => L v) (fderiv_fun_mul' (a := a) (b := b) (U.2 x) (V.2 x))).trans rfl
  apply Subtype.ext
  simp only [rightLogDeriv_val, hab, hd, Submodule.coe_add, adjoint_val]
  change (a x * fderiv ℝ b x v + fderiv ℝ a x v * b x) *
      (↑((U.1 x).1 * (V.1 x).1)⁻¹ : Matrix κ κ ℂ) = _
  simp only [a, b, mul_inv_rev, Units.val_mul, add_mul, mul_assoc, Units.mul_inv_cancel_left]
  abel

end Differentiable

/-!

## C. Smooth local gauge transformations

-/

open scoped ContDiff Matrix.Norms.Operator

variable {G : GlobalGaugeGroup κ} {d : ℕ}

/-- Pointwise inversion of a smooth family of group elements is smooth as a matrix-valued map. -/
lemma contDiff_val_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → G.toSubgroup} (hg : ContDiff ℝ ∞ fun e => ((g e).1 : Matrix κ κ ℂ)) :
    ContDiff ℝ ∞ fun e => (↑(g e).1⁻¹ : Matrix κ κ ℂ) := by
  rw [contDiff_iff_contDiffAt]
  intro e
  simp_rw [← Ring.inverse_unit]
  exact (contDiffAt_ringInverse ℝ (g e).1).comp e hg.contDiffAt

variable (G d) in
/-- Local gauge transformations that are smooth as matrix-valued functions on spacetime. -/
def smoothLocalGaugeTransforms : Subgroup C(SpaceTime d, G.toSubgroup) where
  carrier := {U | ContDiff ℝ ∞ fun x => ((U x).1 : Matrix κ κ ℂ)}
  mul_mem' {U V} hU hV := by
    simp only [Set.mem_ofPred_eq, ContinuousMap.mul_apply]
    exact ContDiff.mul hU hV
  one_mem' := by
    simp only [Set.mem_ofPred_eq, ContinuousMap.one_apply, OneMemClass.coe_one, Units.val_one]
    exact contDiff_const
  inv_mem' {U} hU := contDiff_val_inv (g := U) hU

variable (G d) in
/-- The embedding of smooth local gauge transformations into continuous gauge transformations of
  the trivial bundle `G.TrivialBundle d`, sending `U` to `(x, g) ↦ (x, U x * g)`. -/
noncomputable def toGaugeTransform :
    G.smoothLocalGaugeTransforms d →*
      GaugeTransform G.toSubgroup (G.TrivialBundle d) :=
  GaugeTransform.trivialEquiv.symm.toMonoidHom.comp (G.smoothLocalGaugeTransforms d).subtype

@[simp]
lemma toGaugeTransform_apply (U : G.smoothLocalGaugeTransforms d)
    (x : SpaceTime d) (g : G.toSubgroup) :
    G.toGaugeTransform d U (⟨x, g⟩ : TotalSpace G.toSubgroup (G.TrivialBundle d)) =
      ⟨x, U.1 x * g⟩ := rfl

/-- Distinct smooth local gauge transformations induce distinct bundle automorphisms of
  `G.TrivialBundle d`. -/
lemma toGaugeTransform_injective :
    Function.Injective (G.toGaugeTransform d) :=
  GaugeTransform.trivialEquiv.symm.injective.comp Subtype.val_injective

variable (G d) in
/-- The inclusion of smooth local gauge transformations into the differentiable subgroup. -/
noncomputable def toDifferentiableLocalGaugeTransform :
    G.smoothLocalGaugeTransforms d →* G.differentiableLocalGaugeTransforms d :=
  Subgroup.inclusion fun {_} hU => ContDiff.differentiable (n := ∞) hU (by simp)

/-- For smooth `U`, the matrix `(∂_v U)(x) U(x)⁻¹` depends smoothly on `(x, v)`. -/
lemma contDiff_rightLogDeriv (U : G.smoothLocalGaugeTransforms d) :
    ContDiff ℝ ∞ fun p : SpaceTime d × SpaceTime d =>
      (rightLogDeriv (G.toDifferentiableLocalGaugeTransform d U) p.1 p.2 : Matrix κ κ ℂ) := by
  have hU : ContDiff ℝ ∞ fun x => ((U.1 x).1 : Matrix κ κ ℂ) := U.2
  have hinv : ContDiff ℝ ∞ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) := U⁻¹.2
  exact (((hU.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd).mul
    (hinv.comp contDiff_fst)

end GlobalGaugeGroup
