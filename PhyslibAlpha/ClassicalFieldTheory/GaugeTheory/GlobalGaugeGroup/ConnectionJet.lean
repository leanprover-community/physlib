/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Physlib.SpaceAndTime.SpaceTime.SpaceTimeAlgebra.TaylorSeries
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Connection
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.JetOperations

/-!
# Taylor jets of smooth gauge transformations and connections

The bridge from smooth gauge transformations and trivial-bundle connections on 4D spacetime to
gauge jets, Lie algebra jets, and the jet Maurer–Cartan form.

## i. Overview

On 4-dimensional Minkowski spacetime (`SpaceTime = SpaceTime 3`), taking the entrywise Taylor
series at a base point `x₀` maps the geometric bundle formulation into the algebraic jet
formulation.

For a smooth local gauge transformation `U : G.smoothLocalGaugeTransforms 3`, its entrywise
Taylor series at `x₀` is an invertible matrix of jets whose value at the base point is `U x₀ ∈ G`
and whose formal Maurer–Cartan form `(∂_μ J(U)) J(U)⁻¹` is the Taylor series of the right
logarithmic derivative `(∂_μ U) U⁻¹`. Since the latter takes values in the closed real subspace
`G.lieAlgebra`, all of its iterated derivatives at `x₀` remain in `G.lieAlgebra`, placing `J(U)`
in `G.gaugeJetGroup`. This defines a group homomorphism `GlobalGaugeGroup.gaugeJetAt x₀` from
smooth local gauge transformations to gauge jets, taking the geometric right logarithmic
derivative directly to `GlobalGaugeGroup.maurerCartan`.

Likewise, evaluating a smooth gauge potential `A : G.GaugePotential 3` (or the potential of a
trivial-bundle connection `c : G.TrivialConnection 3`) along the coordinate basis vector `e_μ`
and taking its Taylor series at `x₀` yields a Lie algebra jet `A.jetAt x₀ μ : G.jetLieSubalgebra`.
Under the gauge action `U • A`, this map intertwines the geometric transformation law
`Ad(U) A − (dU) U⁻¹` with the jet transformation law `Ad_{J(U)} A_μ − ω_μ(J(U))`, and in the
Hermitian physics convention `a = −i A` with `J(U) a_μ J(U)⁻¹ + i ω_μ(J(U))`.

## ii. Key results

- `GlobalGaugeGroup.gaugeJetAt` : the Taylor jet at `x₀` of a smooth local gauge transformation,
  as a group homomorphism into `G.gaugeJetGroup`.
- `GlobalGaugeGroup.evalGaugeJet_gaugeJetAt` : evaluating the gauge jet at the base point
  recovers `U x₀`.
- `GlobalGaugeGroup.maurerCartan_gaugeJetAt` : the Maurer–Cartan form of the gauge jet is the
  Taylor series of the right logarithmic derivative.
- `GlobalGaugeGroup.GaugePotential.jetAt` : the Lie algebra jet at `x₀` of a smooth gauge
  potential in direction `μ`.
- `GlobalGaugeGroup.GaugePotential.jetAt_smul` : taking jets intertwines the geometric gauge
  action on potentials with `GlobalGaugeGroup.adjointJ` and `GlobalGaugeGroup.maurerCartan`.
- `GlobalGaugeGroup.TrivialConnection.jetAt_smul` : the same intertwining law for smooth
  connections on the trivial bundle.

## iii. Table of contents

- A. Smooth gauge transformations to gauge jets
- B. Smooth gauge potentials and connections to Lie algebra jets

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Matrix MvPowerSeries SpaceTime SpaceTimeAlgebra
open scoped ContDiff Matrix.Norms.Operator

namespace GlobalGaugeGroup

variable {κ : Type} [Fintype κ] [DecidableEq κ] (G : GlobalGaugeGroup κ)

/-!

## A. Smooth gauge transformations to gauge jets

-/

/-- A smooth matrix-valued map on spacetime taking values in the Lie algebra has its Taylor
  series at any point in the Lie algebra jets. -/
lemma taylorSeriesMatrix_mem_jetLieAlgebra (x₀ : SpaceTime) {f : SpaceTime → Matrix κ κ ℂ}
    (hf : ContDiff ℝ ∞ f) (hmem : ∀ x, f x ∈ G.lieAlgebra) :
    taylorSeriesMatrix x₀ f ∈ G.jetLieAlgebra := fun s => by
  rw [derivValueMatrix_taylorSeriesMatrix x₀ s hf]
  exact SpaceTime.iteratedDeriv_mem_of_isClosed G.lieAlgebra.isClosed_of_finiteDimensional s
    hmem x₀

/-- The Taylor jet at a spacetime point of a smooth local gauge transformation, as an invertible
  matrix of jets. Its inverse is the Taylor jet of the pointwise inverse. -/
noncomputable def unitsJetAt (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    GeneralLinearGroup κ SpaceTimeAlgebra where
  val := taylorSeriesMatrix x₀ fun x => ((U.1 x).1 : Matrix κ κ ℂ)
  inv := taylorSeriesMatrix x₀ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ)
  val_inv := by
    rw [← taylorSeriesMatrix_mul x₀ (contDiff_smoothLocalGaugeTransform U)
      (contDiff_smoothLocalGaugeTransform_inv U)]
    simp
  inv_val := by
    rw [← taylorSeriesMatrix_mul x₀ (contDiff_smoothLocalGaugeTransform_inv U)
      (contDiff_smoothLocalGaugeTransform U)]
    simp

@[simp]
lemma unitsJetAt_val (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    (G.unitsJetAt x₀ U : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => ((U.1 x).1 : Matrix κ κ ℂ) := rfl

@[simp]
lemma unitsJetAt_inv_val (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    (↑(G.unitsJetAt x₀ U)⁻¹ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) := rfl

/-- Evaluating the Taylor jet of a smooth local gauge transformation at the base point recovers
  its value at that point. -/
lemma unitsEval_unitsJetAt (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    unitsEval (G.unitsJetAt x₀ U) = (U.1 x₀).1 :=
  Units.ext (mapMatrix_constantCoeff_taylorSeriesMatrix x₀ _)

private lemma unitsJetAt_maurerCartan (x₀ : SpaceTime)
    (U : G.smoothLocalGaugeTransforms 3) (μ : Fin 1 ⊕ Fin 3) :
    (G.unitsJetAt x₀ U : Matrix κ κ SpaceTimeAlgebra).map (pderiv μ) *
      (↑(G.unitsJetAt x₀ U)⁻¹ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x =>
        (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x
          (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) := by
  have hU' : ContDiff ℝ ∞ (∂_ μ fun x => ((U.1 x).1 : Matrix κ κ ℂ)) :=
    SpaceTime.contDiff_deriv μ _ (by simpa using contDiff_smoothLocalGaugeTransform U)
  rw [unitsJetAt_val, unitsJetAt_inv_val,
    taylorSeriesMatrix_deriv x₀ μ (contDiff_smoothLocalGaugeTransform U),
    ← taylorSeriesMatrix_mul x₀ hU' (contDiff_smoothLocalGaugeTransform_inv U)]
  rfl

/-- The Taylor jet at a spacetime point of a smooth local gauge transformation, as a
  homomorphism from smooth local gauge transformations to the jet gauge group. -/
noncomputable def gaugeJetAt (x₀ : SpaceTime) :
    G.smoothLocalGaugeTransforms 3 →* G.gaugeJetGroup where
  toFun U := ⟨G.unitsJetAt x₀ U, by rw [unitsEval_unitsJetAt]; exact (U.1 x₀).2, fun μ => by
    rw [unitsJetAt_maurerCartan]
    exact G.taylorSeriesMatrix_mem_jetLieAlgebra x₀ (contDiff_rightLogDeriv_apply U _)
      fun x => (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x _).2⟩
  map_one' := Subtype.ext <| Units.ext <| taylorSeriesMatrix_one (κ := κ) x₀
  map_mul' U V := Subtype.ext <| Units.ext <| taylorSeriesMatrix_mul x₀
    (contDiff_smoothLocalGaugeTransform U) (contDiff_smoothLocalGaugeTransform V)

@[simp]
lemma gaugeJetAt_val (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    ((G.gaugeJetAt x₀ U).1 : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => ((U.1 x).1 : Matrix κ κ ℂ) := rfl

@[simp]
lemma gaugeJetAt_inv_val (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    (↑(G.gaugeJetAt x₀ U).1⁻¹ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) := rfl

/-- Evaluating the Taylor jet of a smooth local gauge transformation at the base point recovers
  its value at that point. -/
@[simp]
lemma evalGaugeJet_gaugeJetAt (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    G.evalGaugeJet (G.gaugeJetAt x₀ U) = U.1 x₀ :=
  Subtype.ext (G.unitsEval_unitsJetAt x₀ U)

/-- The Maurer–Cartan form of the Taylor jet of a smooth local gauge transformation is the
  Taylor series of its right logarithmic derivative. -/
lemma maurerCartan_gaugeJetAt (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3)
    (μ : Fin 1 ⊕ Fin 3) :
    (G.maurerCartan (G.gaugeJetAt x₀ U) μ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x =>
        (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x
          (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) :=
  unitsJetAt_maurerCartan G x₀ U μ

/-- Evaluating the Maurer–Cartan form of the Taylor jet of a smooth local gauge transformation
  at the base point recovers its right logarithmic derivative at that point. -/
lemma evalLie_maurerCartan_gaugeJetAt (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3)
    (μ : Fin 1 ⊕ Fin 3) :
    (G.evalLie (G.maurerCartan (G.gaugeJetAt x₀ U) μ) : Matrix κ κ ℂ) =
      (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x₀
        (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) := by
  rw [evalLie_val, G.maurerCartan_gaugeJetAt x₀ U μ, mapMatrix_constantCoeff_taylorSeriesMatrix]

/-!

## B. Smooth gauge potentials and connections to Lie algebra jets

-/

variable {G}

/-- The Lie algebra jet at a spacetime point of a smooth gauge potential in a coordinate
  direction, obtained by taking the entrywise Taylor series of its component. -/
noncomputable def GaugePotential.jetAt (A : G.GaugePotential 3) (x₀ : SpaceTime)
    (μ : Fin 1 ⊕ Fin 3) : G.jetLieSubalgebra :=
  ⟨taylorSeriesMatrix x₀ fun x => (A.form x (Lorentz.Vector.basis μ) : Matrix κ κ ℂ),
    G.taylorSeriesMatrix_mem_jetLieAlgebra x₀ (A.contDiff_form_apply _)
      fun x => (A.form x (Lorentz.Vector.basis μ)).2⟩

@[simp]
lemma GaugePotential.jetAt_val (A : G.GaugePotential 3) (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3) :
    (A.jetAt x₀ μ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => (A.form x (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) := rfl

/-- Evaluating the jet of a gauge potential at the base point recovers its component at that
  point. -/
lemma GaugePotential.evalLie_jetAt (A : G.GaugePotential 3) (x₀ : SpaceTime)
    (μ : Fin 1 ⊕ Fin 3) :
    (G.evalLie (A.jetAt x₀ μ) : Matrix κ κ ℂ) =
      (A.form x₀ (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) := by
  rw [evalLie_val, GaugePotential.jetAt_val, mapMatrix_constantCoeff_taylorSeriesMatrix]

/-- Formal differentiation of the jet of a gauge potential matches taking the Taylor series of
  its spacetime derivative. -/
lemma GaugePotential.derivJ_jetAt (A : G.GaugePotential 3) (x₀ : SpaceTime)
    (ν μ : Fin 1 ⊕ Fin 3) :
    (G.derivJ ν (A.jetAt x₀ μ) : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ (∂_ ν fun x => (A.form x (Lorentz.Vector.basis μ) : Matrix κ κ ℂ)) :=
  taylorSeriesMatrix_deriv x₀ ν (A.contDiff_form_apply _)

/-- Taking the Taylor jet at a spacetime point intertwines the geometric gauge action on
  potentials with the adjoint action and Maurer–Cartan shift on Lie algebra jets. -/
lemma GaugePotential.jetAt_smul (U : G.smoothLocalGaugeTransforms 3) (A : G.GaugePotential 3)
    (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3) :
    (U • A).jetAt x₀ μ =
      G.adjointJ (G.gaugeJetAt x₀ U) (A.jetAt x₀ μ) -
        G.maurerCartan (G.gaugeJetAt x₀ U) μ := by
  have hU := contDiff_smoothLocalGaugeTransform U
  have hA := A.contDiff_form_apply (Lorentz.Vector.basis μ)
  apply Subtype.ext
  have hfun : (fun x => ((U • A).form x (Lorentz.Vector.basis μ) : Matrix κ κ ℂ)) =
      fun x => ((U.1 x).1 : Matrix κ κ ℂ) * (A.form x (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) *
        (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) -
        (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x
          (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) := by
    ext x i j
    simp [GaugePotential.smul_form, adjoint_val]
  rw [GaugePotential.jetAt_val, hfun,
    taylorSeriesMatrix_sub x₀ ((hU.mul hA).mul (contDiff_smoothLocalGaugeTransform_inv U))
      (contDiff_rightLogDeriv_apply U _),
    taylorSeriesMatrix_mul x₀ (hU.mul hA) (contDiff_smoothLocalGaugeTransform_inv U),
    taylorSeriesMatrix_mul x₀ hU hA,
    AddSubgroupClass.coe_sub, adjointJ_val, gaugeJetAt_val, gaugeJetAt_inv_val,
    GaugePotential.jetAt_val, G.maurerCartan_gaugeJetAt x₀ U μ]

/-- In the physics convention `a = −i A`, taking the Taylor jet intertwines the gauge action
  with `J(U) a_μ J(U)⁻¹ + i ω_μ(J(U))`. -/
lemma GaugePotential.neg_I_smul_jetAt_smul (U : G.smoothLocalGaugeTransforms 3)
    (A : G.GaugePotential 3) (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3) :
    (-Complex.I) • ((U • A).jetAt x₀ μ : Matrix κ κ SpaceTimeAlgebra) =
      ((G.gaugeJetAt x₀ U).1 : Matrix κ κ SpaceTimeAlgebra) *
          ((-Complex.I) • (A.jetAt x₀ μ : Matrix κ κ SpaceTimeAlgebra)) *
          (↑(G.gaugeJetAt x₀ U).1⁻¹ : Matrix κ κ SpaceTimeAlgebra) +
        Complex.I • (G.maurerCartan (G.gaugeJetAt x₀ U) μ : Matrix κ κ SpaceTimeAlgebra) := by
  rw [GaugePotential.jetAt_smul, AddSubgroupClass.coe_sub, adjointJ_val, smul_sub, mul_smul_comm,
    smul_mul_assoc, neg_smul, neg_smul, sub_neg_eq_add]

/-- The Lie algebra jet at a spacetime point of a smooth trivial-bundle connection in a
  coordinate direction, defined via its potential on the identity section. -/
noncomputable def TrivialConnection.jetAt (c : G.TrivialConnection 3) (x₀ : SpaceTime)
    (μ : Fin 1 ⊕ Fin 3) : G.jetLieSubalgebra :=
  c.potential.jetAt x₀ μ

/-- Taking the Taylor jet at a spacetime point intertwines the gauge action on trivial-bundle
  connections with the adjoint action and Maurer–Cartan shift on Lie algebra jets. -/
lemma TrivialConnection.jetAt_smul (U : G.smoothLocalGaugeTransforms 3)
    (c : G.TrivialConnection 3) (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3) :
    (U • c).jetAt x₀ μ =
      G.adjointJ (G.gaugeJetAt x₀ U) (c.jetAt x₀ μ) -
        G.maurerCartan (G.gaugeJetAt x₀ U) μ := by
  simp [TrivialConnection.jetAt, GaugePotential.jetAt_smul]

end GlobalGaugeGroup
