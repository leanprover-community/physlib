/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Physlib.SpaceAndTime.SpaceTime.SpaceTimeAlgebra.MatrixTaylorSeries
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Connection
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.JetOperations

/-!
# Jets of smooth gauge transformations and connections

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

- `GlobalGaugeGroup.gaugeJetAt` : the jet at `x₀` of a smooth local gauge transformation,
  as a group homomorphism into `G.gaugeJetGroup`.
- `GlobalGaugeGroup.gaugeJetAt_eq_iff` : two smooth gauge transformations have the same jet
  exactly when their values and all their derivatives agree at the base point.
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

/-- The Taylor series of the right logarithmic derivative `(∂_μ U) U⁻¹` of a smooth local gauge
  transformation is the formal Maurer–Cartan form `(∂_μ J(U)) J(U)⁻¹` of its Taylor series. -/
lemma taylorSeriesMatrix_rightLogDeriv (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3)
    (μ : Fin 1 ⊕ Fin 3) :
    taylorSeriesMatrix x₀ (fun x => (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x
        (Lorentz.Vector.basis μ) : Matrix κ κ ℂ)) =
      (taylorSeriesMatrix x₀ fun x => ((U.1 x).1 : Matrix κ κ ℂ)).map (pderiv μ) *
        taylorSeriesMatrix x₀ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) := by
  have hU' : ContDiff ℝ ∞ (∂_ μ fun x => ((U.1 x).1 : Matrix κ κ ℂ)) :=
    SpaceTime.contDiff_deriv μ _ (ContDiff.of_le (n := ∞) U.2 (by simp))
  have hUinv : ContDiff ℝ ∞ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) := U⁻¹.2
  rw [← taylorSeriesMatrix_deriv x₀ μ U.2, ← taylorSeriesMatrix_mul x₀ hU' hUinv]
  rfl

/-- The jet at a spacetime point of a smooth local gauge transformation, as a
  homomorphism from smooth local gauge transformations to the jet gauge group. -/
noncomputable def gaugeJetAt (x₀ : SpaceTime) :
    G.smoothLocalGaugeTransforms 3 →* G.gaugeJetGroup where
  toFun U :=
    have hUinv : ContDiff ℝ ∞ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) := U⁻¹.2
    ⟨{ val := taylorSeriesMatrix x₀ fun x => ((U.1 x).1 : Matrix κ κ ℂ)
       inv := taylorSeriesMatrix x₀ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ)
       val_inv := by rw [← taylorSeriesMatrix_mul x₀ U.2 hUinv]; simp [Pi.mul_def]
       inv_val := by rw [← taylorSeriesMatrix_mul x₀ hUinv U.2]; simp [Pi.mul_def] },
     by
       convert (U.1 x₀).2
       exact Units.ext (mapMatrix_constantCoeff_taylorSeriesMatrix x₀ _),
     fun μ => by
       change (taylorSeriesMatrix x₀ _).map (pderiv μ) * taylorSeriesMatrix x₀ _ ∈ G.jetLieAlgebra
       rw [← G.taylorSeriesMatrix_rightLogDeriv x₀ U μ]
       exact G.taylorSeriesMatrix_mem_jetLieAlgebra x₀
         ((contDiff_rightLogDeriv U).comp (contDiff_id.prodMk contDiff_const))
         fun x => (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x
           (Lorentz.Vector.basis μ)).2⟩
  map_one' := Subtype.ext <| Units.ext <| taylorSeriesMatrix_one (κ := κ) x₀
  map_mul' U V := Subtype.ext <| Units.ext <| taylorSeriesMatrix_mul x₀ U.2 V.2

@[simp]
lemma gaugeJetAt_val (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    ((G.gaugeJetAt x₀ U).1 : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => ((U.1 x).1 : Matrix κ κ ℂ) := rfl

@[simp]
lemma gaugeJetAt_inv_val (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    (↑(G.gaugeJetAt x₀ U).1⁻¹ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) := rfl

/-- Two smooth gauge transformations have the same jet at `x₀` exactly when all their
  spacetime derivatives agree there, including their values at order zero. -/
lemma gaugeJetAt_eq_iff (x₀ : SpaceTime) (U V : G.smoothLocalGaugeTransforms 3) :
    G.gaugeJetAt x₀ U = G.gaugeJetAt x₀ V ↔ ∀ s : Multiset (Fin 1 ⊕ Fin 3),
      iteratedDeriv s (fun x => ((U.1 x).1 : Matrix κ κ ℂ)) x₀ =
        iteratedDeriv s (fun x => ((V.1 x).1 : Matrix κ κ ℂ)) x₀ := by
  have hU : ContDiff ℝ ∞ fun x => ((U.1 x).1 : Matrix κ κ ℂ) := U.2
  have hV : ContDiff ℝ ∞ fun x => ((V.1 x).1 : Matrix κ κ ℂ) := V.2
  rw [Subtype.ext_iff, Units.ext_iff, gaugeJetAt_val, gaugeJetAt_val]
  constructor
  · intro h s
    rw [← derivValueMatrix_taylorSeriesMatrix x₀ s hU,
      ← derivValueMatrix_taylorSeriesMatrix x₀ s hV, h]
  · intro h
    apply matrix_ext_of_derivValueMatrix
    intro s
    rw [derivValueMatrix_taylorSeriesMatrix x₀ s hU, derivValueMatrix_taylorSeriesMatrix x₀ s hV,
      h s]

/-- Evaluating the jet of a smooth local gauge transformation at the base point recovers
  its value at that point. -/
@[simp]
lemma evalGaugeJet_gaugeJetAt (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3) :
    G.evalGaugeJet (G.gaugeJetAt x₀ U) = U.1 x₀ :=
  Subtype.ext <| Units.ext <| mapMatrix_constantCoeff_taylorSeriesMatrix x₀ _

/-- The Maurer–Cartan form of the jet of a smooth local gauge transformation is the
  Taylor series of its right logarithmic derivative. -/
lemma maurerCartan_gaugeJetAt (x₀ : SpaceTime) (U : G.smoothLocalGaugeTransforms 3)
    (μ : Fin 1 ⊕ Fin 3) :
    (G.maurerCartan (G.gaugeJetAt x₀ U) μ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x =>
        (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x
          (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) := by
  rw [maurerCartan_val, gaugeJetAt_val, gaugeJetAt_inv_val, G.taylorSeriesMatrix_rightLogDeriv]

/-- Evaluating the Maurer–Cartan form of the jet of a smooth local gauge transformation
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
    G.taylorSeriesMatrix_mem_jetLieAlgebra x₀ (A.smooth.comp (contDiff_id.prodMk contDiff_const))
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
  (taylorSeriesMatrix_deriv x₀ ν (A.smooth.comp (contDiff_id.prodMk contDiff_const))).symm

/-- Taking the jet at a spacetime point intertwines the geometric gauge action on
  potentials with the adjoint action and Maurer–Cartan shift on Lie algebra jets. -/
lemma GaugePotential.jetAt_smul (U : G.smoothLocalGaugeTransforms 3) (A : G.GaugePotential 3)
    (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3) :
    (U • A).jetAt x₀ μ =
      G.adjointJ (G.gaugeJetAt x₀ U) (A.jetAt x₀ μ) -
        G.maurerCartan (G.gaugeJetAt x₀ U) μ := by
  have hU : ContDiff ℝ ∞ fun x => ((U.1 x).1 : Matrix κ κ ℂ) := U.2
  have hUinv : ContDiff ℝ ∞ fun x => (↑(U.1 x).1⁻¹ : Matrix κ κ ℂ) := U⁻¹.2
  have hA : ContDiff ℝ ∞ fun x => (A.form x (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) :=
    A.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hR : ContDiff ℝ ∞ fun x =>
      (rightLogDeriv (G.toDifferentiableLocalGaugeTransform 3 U) x
        (Lorentz.Vector.basis μ) : Matrix κ κ ℂ) :=
    (contDiff_rightLogDeriv U).comp (contDiff_id.prodMk contDiff_const)
  apply Subtype.ext
  simp only [GaugePotential.jetAt_val, GaugePotential.smul_form, AddSubgroupClass.coe_sub,
    adjoint_val, adjointJ_val, gaugeJetAt_val, gaugeJetAt_inv_val, G.maurerCartan_gaugeJetAt]
  rw [← taylorSeriesMatrix_mul x₀ hU hA, ← taylorSeriesMatrix_mul x₀ (by exact hU.mul hA) hUinv,
    ← taylorSeriesMatrix_sub x₀ (by exact (hU.mul hA).mul hUinv) hR]
  rfl

/-- In the physics convention `a = −i A`, taking the jet intertwines the gauge action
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

/-- Taking the jet at a spacetime point intertwines the gauge action on trivial-bundle
  connections with the adjoint action and Maurer–Cartan shift on Lie algebra jets. -/
lemma TrivialConnection.jetAt_smul (U : G.smoothLocalGaugeTransforms 3)
    (c : G.TrivialConnection 3) (x₀ : SpaceTime) (μ : Fin 1 ⊕ Fin 3) :
    (U • c).jetAt x₀ μ =
      G.adjointJ (G.gaugeJetAt x₀ U) (c.jetAt x₀ μ) -
        G.maurerCartan (G.gaugeJetAt x₀ U) μ := by
  simp [TrivialConnection.jetAt, GaugePotential.jetAt_smul]

end GlobalGaugeGroup
