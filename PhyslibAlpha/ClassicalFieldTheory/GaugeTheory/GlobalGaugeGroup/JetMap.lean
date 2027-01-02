/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Physlib.SpaceAndTime.SpaceTime.SpaceTimeAlgebra.MatrixTaylorSeries
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.FieldStrength
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.JetOperations

/-!
# Jets of smooth gauge transformations, potentials and field strength

Taylor series at a point give jets of gauge transformations, potentials and field strength.

## i. Overview

Jets are formal power series in the four spacetime coordinates, so this file works on
`SpaceTime 3`, written `SpaceTime`. Throughout, `x₀` is a base point and `J(f)` is the
entrywise Taylor series at `x₀` of a smooth matrix-valued function `f`.

Let `U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯`. Since
Taylor series preserve products, `J(U)` is invertible with inverse `J(U⁻¹)`, and its value at the
base point is `U x₀ ∈ G`. Its formal Maurer–Cartan form `ω_μ(J(U)) = (∂_μ J(U)) J(U)⁻¹` is the
Taylor series of the pullback right Maurer–Cartan form `(U^* θ_R)_μ = (∂_μ U) U⁻¹`. That form
takes values in the closed real subspace `G.lieAlgebra`, so all its iterated derivatives at `x₀`
do too, and `J(U)` is a gauge jet. This gives a group homomorphism `GlobalGaugeGroup.gaugeJetAt x₀`
from smooth gauge transformations into `G.gaugeJetGroup`.

For a smooth geometric gauge potential `A : GaugeTheory.GaugePotential ...`, write `A_μ` for its
value on the coordinate basis vector `e_μ`. The Taylor series `J(A_μ)` is a Lie algebra jet,
`G.potentialJetAt x₀ A μ`. Taking jets intertwines the two gauge transformation laws: the jet of
`U A_μ U⁻¹ − (∂_μ U) U⁻¹` is `J(U) J(A_μ) J(U)⁻¹ − ω_μ(J(U))`. In the physics convention
`a = −i A`, which is Hermitian when `G` is unitary, the law reads
`J(a_μ) ↦ J(U) J(a_μ) J(U)⁻¹ + i ω_μ(J(U))`.

Likewise, taking the Taylor series of the geometric field strength `F_{μν}(x) = F_A(x; e_μ, e_ν)`
produces a Lie algebra jet `G.fieldStrengthJetAt x₀ A μ ν`. It agrees with the formal jet formula
`∂_μ J(A_ν) − ∂_ν J(A_μ) + [J(A_μ), J(A_ν)]` (`GlobalGaugeGroup.fieldStrengthJetAt_eq`), is
antisymmetric in `(μ, ν)`, and intertwines the geometric gauge action on potentials with the
adjoint jet action `G.adjointJ (G.gaugeJetAt x₀ U)` (`GlobalGaugeGroup.fieldStrengthJetAt_smul`).

## ii. Key results

- `GlobalGaugeGroup.gaugeJetAt` : the jet at `x₀` of a smooth local gauge map, as a group
  homomorphism into `G.gaugeJetGroup`.
- `GlobalGaugeGroup.evalGaugeJet_gaugeJetAt` : evaluating the gauge jet at the base point
  recovers `U x₀`.
- `GlobalGaugeGroup.maurerCartan_gaugeJetAt` : the Maurer–Cartan form of the gauge jet is the
  Taylor series of the pullback right Maurer–Cartan form `(∂_μ U) U⁻¹`.
- `GlobalGaugeGroup.potentialJetAt` : the Lie algebra jet at `x₀` of a smooth geometric gauge
  potential in direction `μ`.
- `GlobalGaugeGroup.potentialJetAt_smul` : taking jets intertwines the geometric gauge action on
  potentials with `GlobalGaugeGroup.adjointJ` and `GlobalGaugeGroup.maurerCartan`.
- `GlobalGaugeGroup.fieldStrengthJetAt` : the Lie algebra jet at `x₀` of the geometric field
  strength in directions `(μ, ν)`.
- `GlobalGaugeGroup.fieldStrengthJetAt_eq` : formal Yang–Mills formula
  `∂_μ J(A_ν) − ∂_ν J(A_μ) + [J(A_μ), J(A_ν)]` on jets.
- `GlobalGaugeGroup.fieldStrengthJetAt_smul` : taking jets intertwines gauge covariance of the
  field strength with `GlobalGaugeGroup.adjointJ`.

## iii. Table of contents

- A. Smooth gauge transformations to gauge jets
- B. Smooth gauge potentials to Lie algebra jets
- C. Field strength jets

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open GaugeTheory Matrix Matrix.ClosedSubgroup MvPowerSeries SpaceTime SpaceTimeAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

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
  exact SpaceTime.iteratedDeriv_mem_of_isClosed (S := G.lieAlgebra.toSubmodule)
    G.isClosed_linearLieAlgebra s hmem x₀

/-- The Taylor series of the pullback right Maurer–Cartan form `(U^* θ_R)_μ = (∂_μ U) U⁻¹` of a
  smooth local gauge transformation is the formal Maurer–Cartan form `(∂_μ J(U)) J(U)⁻¹` of its
  Taylor series. -/
lemma taylorSeriesMatrix_rightMaurerCartan (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (μ : Fin 1 ⊕ Fin 3) :
    taylorSeriesMatrix x₀ (fun x =>
        lieMatrix G (GroupLieAlgebra.rightMaurerCartan 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
          (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x
            (Lorentz.Vector.basis μ)))) =
      (taylorSeriesMatrix x₀ fun x => ((U x).1 : Matrix κ κ ℂ)).map (pderiv μ) *
        taylorSeriesMatrix x₀ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := by
  have hU : ContDiff ℝ ∞ fun x => ((U x).1 : Matrix κ κ ℂ) := contDiff_val U
  have hU' : ContDiff ℝ ∞ (∂_ μ fun x => ((U x).1 : Matrix κ κ ℂ)) :=
    SpaceTime.contDiff_deriv μ _ (ContDiff.of_le (n := ∞) hU (by simp))
  have hUinv : ContDiff ℝ ∞ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := contDiff_val U⁻¹
  have heq : (fun x =>
      lieMatrix G (GroupLieAlgebra.rightMaurerCartan 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
        (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x
          (Lorentz.Vector.basis μ)))) =
      fun x => (∂_ μ (fun y => ((U y).1 : Matrix κ κ ℂ)) x) * (↑(U x).1⁻¹ : Matrix κ κ ℂ) :=
    funext fun x => rightMaurerCartan_val U x (Lorentz.Vector.basis μ)
  rw [heq, ← taylorSeriesMatrix_deriv x₀ μ hU, ← taylorSeriesMatrix_mul x₀ hU' hUinv]
  rfl

/-- The jet at a spacetime point of a smooth local gauge map, as a group homomorphism into the
  jet gauge group. -/
noncomputable def gaugeJetAt (x₀ : SpaceTime) :
    C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯ →*
      G.gaugeJetGroup where
  toFun U :=
    have hU : ContDiff ℝ ∞ fun x => ((U x).1 : Matrix κ κ ℂ) := contDiff_val U
    have hUinv : ContDiff ℝ ∞ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := contDiff_val U⁻¹
    ⟨{ val := taylorSeriesMatrix x₀ fun x => ((U x).1 : Matrix κ κ ℂ)
       inv := taylorSeriesMatrix x₀ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ)
       val_inv := by rw [← taylorSeriesMatrix_mul x₀ hU hUinv]; simp [Pi.mul_def]
       inv_val := by rw [← taylorSeriesMatrix_mul x₀ hUinv hU]; simp [Pi.mul_def] },
     by
       convert (U x₀).2
       exact Units.ext (mapMatrix_constantCoeff_taylorSeriesMatrix x₀ _),
     fun μ => by
       change (taylorSeriesMatrix x₀ _).map (pderiv μ) * taylorSeriesMatrix x₀ _ ∈ G.jetLieAlgebra
       rw [← G.taylorSeriesMatrix_rightMaurerCartan x₀ U μ]
       apply G.taylorSeriesMatrix_mem_jetLieAlgebra
       · have hμ : ContDiff ℝ ∞ (fun x : SpaceTime => (x, Lorentz.Vector.basis μ)) :=
           contDiff_id.prodMk contDiff_const
         exact ((contDiff_rightMaurerCartan_val U).comp hμ :)
       · exact fun _ => lieMatrix_mem G _⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change taylorSeriesMatrix x₀ (fun x => (((1 : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime;
      𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯) x).1 : Matrix κ κ ℂ)) = 1
    simp only [ContMDiffMap.coe_one, Pi.one_apply, OneMemClass.coe_one, Units.val_one]
    exact taylorSeriesMatrix_one (κ := κ) x₀
  map_mul' U V := by
    apply Subtype.ext; apply Units.ext
    change taylorSeriesMatrix x₀ (fun x => (((U * V) x).1 : Matrix κ κ ℂ)) =
      taylorSeriesMatrix x₀ (fun x => ((U x).1 : Matrix κ κ ℂ)) *
        taylorSeriesMatrix x₀ (fun x => ((V x).1 : Matrix κ κ ℂ))
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul]
    exact taylorSeriesMatrix_mul x₀ (contDiff_val U) (contDiff_val V)

@[simp]
lemma gaugeJetAt_val (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯) :
    ((G.gaugeJetAt x₀ U).1 : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => ((U x).1 : Matrix κ κ ℂ) := rfl

@[simp]
lemma gaugeJetAt_inv_val (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯) :
    (↑(G.gaugeJetAt x₀ U).1⁻¹ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := rfl

/-- Evaluating the jet of a smooth local gauge transformation at the base point recovers
  its value at that point. -/
@[simp]
lemma evalGaugeJet_gaugeJetAt (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯) :
    G.evalGaugeJet (G.gaugeJetAt x₀ U) = U x₀ :=
  Subtype.ext <| Units.ext <| mapMatrix_constantCoeff_taylorSeriesMatrix x₀ _

/-- The Maurer–Cartan form of the jet of a smooth local gauge transformation is the
  Taylor series of its pullback right Maurer–Cartan form. -/
lemma maurerCartan_gaugeJetAt (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (μ : Fin 1 ⊕ Fin 3) :
    (G.maurerCartan (G.gaugeJetAt x₀ U) μ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x =>
        lieMatrix G (GroupLieAlgebra.rightMaurerCartan 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
          (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x
            (Lorentz.Vector.basis μ))) := by
  rw [maurerCartan_val, gaugeJetAt_val, gaugeJetAt_inv_val,
    G.taylorSeriesMatrix_rightMaurerCartan]

/-- Evaluating the Maurer–Cartan form of the jet of a smooth local gauge transformation
  at the base point recovers its pullback right Maurer–Cartan form at that point. -/
lemma evalLie_maurerCartan_gaugeJetAt (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (μ : Fin 1 ⊕ Fin 3) :
    (G.evalLie (G.maurerCartan (G.gaugeJetAt x₀ U) μ) : Matrix κ κ ℂ) =
      lieMatrix G (GroupLieAlgebra.rightMaurerCartan 𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x₀)
        (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x₀
          (Lorentz.Vector.basis μ))) := by
  rw [evalLie_val, G.maurerCartan_gaugeJetAt x₀ U μ, mapMatrix_constantCoeff_taylorSeriesMatrix]

/-!

## B. Smooth gauge potentials to Lie algebra jets

-/

/-- The Lie algebra jet at a spacetime point of a smooth geometric gauge potential in a coordinate
  direction, obtained by taking the entrywise Taylor series of its component. -/
noncomputable def potentialJetAt (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ : Fin 1 ⊕ Fin 3) : G.jetLieSubalgebra :=
  ⟨taylorSeriesMatrix x₀ fun x => lieMatrix G (A.form x (Lorentz.Vector.basis μ)),
    G.taylorSeriesMatrix_mem_jetLieAlgebra x₀
      ((contDiff_gaugePotential_val A).comp (contDiff_id.prodMk contDiff_const))
      fun _ => lieMatrix_mem G _⟩

@[simp]
lemma potentialJetAt_val (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ : Fin 1 ⊕ Fin 3) :
    (G.potentialJetAt x₀ A μ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x => lieMatrix G (A.form x (Lorentz.Vector.basis μ)) := rfl

/-- Evaluating the jet of a gauge potential at the base point recovers its component at that
  point. -/
lemma evalLie_potentialJetAt (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ : Fin 1 ⊕ Fin 3) :
    (G.evalLie (G.potentialJetAt x₀ A μ) : Matrix κ κ ℂ) =
      lieMatrix G (A.form x₀ (Lorentz.Vector.basis μ)) := by
  rw [evalLie_val, potentialJetAt_val, mapMatrix_constantCoeff_taylorSeriesMatrix]

/-- Formal differentiation of the jet of a gauge potential matches taking the Taylor series of
  its spacetime derivative. -/
lemma derivJ_potentialJetAt (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (ν μ : Fin 1 ⊕ Fin 3) :
    (G.derivJ ν (G.potentialJetAt x₀ A μ) : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ (∂_ ν fun x => lieMatrix G (A.form x (Lorentz.Vector.basis μ))) :=
  (taylorSeriesMatrix_deriv x₀ ν
    ((contDiff_gaugePotential_val A).comp (contDiff_id.prodMk contDiff_const))).symm

/-- Taking the jet at a spacetime point intertwines the geometric gauge action on
  potentials with the adjoint action and Maurer–Cartan shift on Lie algebra jets. -/
lemma potentialJetAt_smul (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ : Fin 1 ⊕ Fin 3) :
    G.potentialJetAt x₀ (U • A) μ =
      G.adjointJ (G.gaugeJetAt x₀ U) (G.potentialJetAt x₀ A μ) -
        G.maurerCartan (G.gaugeJetAt x₀ U) μ := by
  have hU : ContDiff ℝ ∞ fun x => ((U x).1 : Matrix κ κ ℂ) := contDiff_val U
  have hU' : ContDiff ℝ ∞ (∂_ μ fun x => ((U x).1 : Matrix κ κ ℂ)) :=
    SpaceTime.contDiff_deriv μ _ (ContDiff.of_le (n := ∞) hU (by simp))
  have hUinv : ContDiff ℝ ∞ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := contDiff_val U⁻¹
  have hg : ContDiff ℝ ∞ (fun x : SpaceTime => (x, Lorentz.Vector.basis μ)) :=
    contDiff_id.prodMk contDiff_const
  have hA : ContDiff ℝ ∞ fun x => lieMatrix G (A.form x (Lorentz.Vector.basis μ)) :=
    (contDiff_gaugePotential_val A).comp hg
  have hR : ContDiff ℝ ∞ ((∂_ μ fun x => ((U x).1 : Matrix κ κ ℂ)) *
      fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ)) :=
    hU'.mul hUinv
  apply Subtype.ext
  simp only [potentialJetAt_val, AddSubgroupClass.coe_sub, adjointJ_val, gaugeJetAt_val,
    gaugeJetAt_inv_val, maurerCartan_val]
  rw [← taylorSeriesMatrix_deriv x₀ μ hU, ← taylorSeriesMatrix_mul x₀ hU' hUinv,
    ← taylorSeriesMatrix_mul x₀ hU hA, ← taylorSeriesMatrix_mul x₀ (by exact hU.mul hA) hUinv,
    ← taylorSeriesMatrix_sub x₀ (by exact (hU.mul hA).mul hUinv) hR]
  congr 1
  funext x
  exact gaugePotential_smul_form_val U A x (Lorentz.Vector.basis μ)

/-- In the physics convention `a = −i A`, taking the jet intertwines the gauge action
  with `J(U) a_μ J(U)⁻¹ + i ω_μ(J(U))`. -/
lemma neg_I_smul_potentialJetAt_smul (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ : Fin 1 ⊕ Fin 3) :
    (-Complex.I) • (G.potentialJetAt x₀ (U • A) μ : Matrix κ κ SpaceTimeAlgebra) =
      ((G.gaugeJetAt x₀ U).1 : Matrix κ κ SpaceTimeAlgebra) *
          ((-Complex.I) • (G.potentialJetAt x₀ A μ : Matrix κ κ SpaceTimeAlgebra)) *
          (↑(G.gaugeJetAt x₀ U).1⁻¹ : Matrix κ κ SpaceTimeAlgebra) +
        Complex.I • (G.maurerCartan (G.gaugeJetAt x₀ U) μ : Matrix κ κ SpaceTimeAlgebra) := by
  rw [potentialJetAt_smul, AddSubgroupClass.coe_sub, adjointJ_val, smul_sub, mul_smul_comm,
    smul_mul_assoc, neg_smul, neg_smul, sub_neg_eq_add]

/-!

## C. Field strength jets

-/

/-- The Lie algebra jet at a spacetime point of the geometric field strength `F_A(·; e_μ, e_ν)`
  of a smooth gauge potential, obtained by taking the entrywise Taylor series of its component. -/
noncomputable def fieldStrengthJetAt (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ ν : Fin 1 ⊕ Fin 3) : G.jetLieSubalgebra :=
  ⟨taylorSeriesMatrix x₀ fun x =>
      lieMatrix G (A.fieldStrength.form x ![Lorentz.Vector.basis μ, Lorentz.Vector.basis ν]),
    G.taylorSeriesMatrix_mem_jetLieAlgebra x₀
      (contDiff_gaugePotential_fieldStrength_val A (Lorentz.Vector.basis μ)
        (Lorentz.Vector.basis ν))
      fun _ => lieMatrix_mem G _⟩

@[simp]
lemma fieldStrengthJetAt_val (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ ν : Fin 1 ⊕ Fin 3) :
    (G.fieldStrengthJetAt x₀ A μ ν : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x =>
        lieMatrix G (A.fieldStrength.form x ![Lorentz.Vector.basis μ, Lorentz.Vector.basis ν]) :=
  rfl

/-- Evaluating the field strength jet at the base point recovers the field strength component at
  that point. -/
lemma evalLie_fieldStrengthJetAt (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ ν : Fin 1 ⊕ Fin 3) :
    (G.evalLie (G.fieldStrengthJetAt x₀ A μ ν) : Matrix κ κ ℂ) =
      lieMatrix G (A.fieldStrength.form x₀ ![Lorentz.Vector.basis μ, Lorentz.Vector.basis ν]) := by
  rw [evalLie_val, fieldStrengthJetAt_val, mapMatrix_constantCoeff_taylorSeriesMatrix]

/-- The jet of the geometric field strength equals the formal Yang–Mills combination of the
  potential jets and their Lie bracket. -/
lemma fieldStrengthJetAt_eq (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ ν : Fin 1 ⊕ Fin 3) :
    G.fieldStrengthJetAt x₀ A μ ν =
      G.derivJ μ (G.potentialJetAt x₀ A ν) - G.derivJ ν (G.potentialJetAt x₀ A μ) +
        ⁅G.potentialJetAt x₀ A μ, G.potentialJetAt x₀ A ν⁆ := by
  let a (ρ : Fin 1 ⊕ Fin 3) (x : SpaceTime) := lieMatrix G (A.form x (Lorentz.Vector.basis ρ))
  have hA (ρ : Fin 1 ⊕ Fin 3) : ContDiff ℝ ∞ (a ρ) :=
    (contDiff_gaugePotential_val A).comp (contDiff_id.prodMk contDiff_const)
  have hd (σ ρ : Fin 1 ⊕ Fin 3) : ContDiff ℝ ∞ (∂_ σ (a ρ)) :=
    SpaceTime.contDiff_deriv σ _ (ContDiff.of_le (n := ∞) (hA ρ) (by simp))
  have hmul (σ ρ : Fin 1 ⊕ Fin 3) : ContDiff ℝ ∞ (a σ * a ρ) := (hA σ).mul (hA ρ)
  apply Subtype.ext
  rw [fieldStrengthJetAt_val, AddMemClass.coe_add, AddSubgroupClass.coe_sub,
    LieSubalgebra.coe_bracket, Ring.lie_def, derivJ_potentialJetAt, derivJ_potentialJetAt,
    potentialJetAt_val, potentialJetAt_val,
    ← taylorSeriesMatrix_sub x₀ (hd μ ν) (hd ν μ),
    ← taylorSeriesMatrix_mul x₀ (hA μ) (hA ν), ← taylorSeriesMatrix_mul x₀ (hA ν) (hA μ),
    ← taylorSeriesMatrix_sub x₀ (hmul μ ν) (hmul ν μ),
    ← taylorSeriesMatrix_add x₀
      (show ContDiff ℝ ∞ (∂_ μ (a ν) - ∂_ ν (a μ)) from (hd μ ν).sub (hd ν μ))
      (show ContDiff ℝ ∞ (a μ * a ν - a ν * a μ) from (hmul μ ν).sub (hmul ν μ))]
  exact congrArg (taylorSeriesMatrix x₀) (funext fun x =>
    gaugePotential_fieldStrength_val A x (Lorentz.Vector.basis μ) (Lorentz.Vector.basis ν))

/-- The field strength jet is antisymmetric in its Lorentz indices. -/
lemma fieldStrengthJetAt_swap (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ ν : Fin 1 ⊕ Fin 3) :
    G.fieldStrengthJetAt x₀ A ν μ = -G.fieldStrengthJetAt x₀ A μ ν := by
  rw [fieldStrengthJetAt_eq, fieldStrengthJetAt_eq, ← lie_skew (G.potentialJetAt x₀ A μ)]; abel

/-- Taking jets intertwines the geometric gauge action on potentials with the adjoint
  representation of the gauge jet group. -/
lemma fieldStrengthJetAt_smul (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ ν : Fin 1 ⊕ Fin 3) :
    G.fieldStrengthJetAt x₀ (U • A) μ ν =
      G.adjointJ (G.gaugeJetAt x₀ U) (G.fieldStrengthJetAt x₀ A μ ν) := by
  have hF := contDiff_gaugePotential_fieldStrength_val A
    (Lorentz.Vector.basis μ) (Lorentz.Vector.basis ν)
  have hUF : ContDiff ℝ ∞ ((fun x : SpaceTime => ((U x).1 : Matrix κ κ ℂ)) * _) :=
    (contDiff_val U).mul hF
  have hUinv : ContDiff ℝ ∞ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := contDiff_val U⁻¹
  apply Subtype.ext
  simp only [fieldStrengthJetAt_val, adjointJ_val, gaugeJetAt_val, gaugeJetAt_inv_val]
  rw [← taylorSeriesMatrix_mul x₀ (contDiff_val U) hF, ← taylorSeriesMatrix_mul x₀ hUF hUinv]
  exact congrArg (taylorSeriesMatrix x₀) (funext fun x =>
    gaugePotential_fieldStrength_smul_val U A x (Lorentz.Vector.basis μ) (Lorentz.Vector.basis ν))

end GlobalGaugeGroup
