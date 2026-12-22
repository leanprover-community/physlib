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

Taking Taylor series at a point sends smooth geometric gauge transformations to gauge jets and
smooth geometric gauge potentials and principal connections to Lie algebra jets.

## i. Overview

Jets are formal power series in the four spacetime coordinates, so this file works on
`SpaceTime 3`, written `SpaceTime`. Throughout, `x₀` is a base point and `J(f)` is the
entrywise Taylor series at `x₀` of a smooth matrix-valued function `f`.

Let `U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯`. Since
Taylor series preserve products, `J(U)` is invertible with inverse `J(U⁻¹)`, and its value at the
base point is `U x₀ ∈ G`. Its formal Maurer–Cartan form `ω_μ(J(U)) = (∂_μ J(U)) J(U)⁻¹` is the
Taylor series of the pullback right Maurer–Cartan form `(U^* θ_R)_μ = (∂_μ U) U⁻¹`. That form
takes values in the closed real subspace `G.lieAlgebra`, so all its iterated derivatives at `x₀`
do too, and `J(U)` is a gauge jet. This gives group homomorphisms `GlobalGaugeGroup.gaugeJetAt x₀`
and `GlobalGaugeGroup.smoothGaugeTransformJetAt x₀` from smooth gauge transformations of
`G.TrivialBundle 3` into `G.gaugeJetGroup`.

For a smooth geometric gauge potential `A : GaugeTheory.GaugePotential ...`, write `A_μ` for its
value on the coordinate basis vector `e_μ`. The Taylor series `J(A_μ)` is a Lie algebra jet,
Lie algebra jet, `G.potentialJetAt x₀ A μ`. The jet of a principal connection on `G.TrivialBundle 3`
is the jet of its potential on the identity section (`G.connectionJetAt x₀ c μ`). Taking jets
intertwines the two gauge transformation laws: the jet of `U A_μ U⁻¹ − (∂_μ U) U⁻¹` is
`J(U) J(A_μ) J(U)⁻¹ − ω_μ(J(U))`. In the physics convention `a = −i A`, which is Hermitian when
`G` is unitary, the law reads `J(a_μ) ↦ J(U) J(a_μ) J(U)⁻¹ + i ω_μ(J(U))`.

## ii. Key results

- `GlobalGaugeGroup.gaugeJetAt` : the jet at `x₀` of a smooth local gauge map, as a group
  homomorphism into `G.gaugeJetGroup`.
- `GlobalGaugeGroup.smoothGaugeTransformJetAt` : the jet at `x₀` of a geometric smooth gauge
  transformation of `G.TrivialBundle 3`.
- `GlobalGaugeGroup.evalGaugeJet_gaugeJetAt` : evaluating the gauge jet at the base point
  recovers `U x₀`.
- `GlobalGaugeGroup.maurerCartan_gaugeJetAt` : the Maurer–Cartan form of the gauge jet is the
  Taylor series of the pullback right Maurer–Cartan form `(∂_μ U) U⁻¹`.
- `GlobalGaugeGroup.potentialJetAt` : the Lie algebra jet at `x₀` of a smooth geometric gauge
  potential in direction `μ`.
- `GlobalGaugeGroup.potentialJetAt_smul` : taking jets intertwines the geometric gauge action on
  potentials with `GlobalGaugeGroup.adjointJ` and `GlobalGaugeGroup.maurerCartan`.
- `GlobalGaugeGroup.connectionJetAt` and `GlobalGaugeGroup.connectionJetAt_smul` : the same jet
  map and intertwining law for geometric principal connections on `G.TrivialBundle 3`.

## iii. Table of contents

- A. Smooth gauge transformations to gauge jets
- B. Smooth gauge potentials and principal connections to Lie algebra jets

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open GaugeTheory Matrix Matrix.ClosedSubgroup MvPowerSeries SpaceTime SpaceTimeAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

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

/-- The Taylor series of the pullback right Maurer–Cartan form `(U^* θ_R)_μ = (∂_μ U) U⁻¹` of a
  smooth local gauge transformation is the formal Maurer–Cartan form `(∂_μ J(U)) J(U)⁻¹` of its
  Taylor series. -/
lemma taylorSeriesMatrix_rightMaurerCartan (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (μ : Fin 1 ⊕ Fin 3) :
    taylorSeriesMatrix x₀ (fun x =>
        (show ClosedSubgroupLieAlgebra G from GroupLieAlgebra.rightMaurerCartan
          𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
          (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x
            (Lorentz.Vector.basis μ))).val) =
      (taylorSeriesMatrix x₀ fun x => ((U x).1 : Matrix κ κ ℂ)).map (pderiv μ) *
        taylorSeriesMatrix x₀ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := by
  have hU : ContDiff ℝ ∞ fun x => ((U x).1 : Matrix κ κ ℂ) := contDiff_val U
  have hU' : ContDiff ℝ ∞ (∂_ μ fun x => ((U x).1 : Matrix κ κ ℂ)) :=
    SpaceTime.contDiff_deriv μ _ (ContDiff.of_le (n := ∞) hU (by simp))
  have hUinv : ContDiff ℝ ∞ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := contDiff_inv_val U
  have heq : (fun x => (show ClosedSubgroupLieAlgebra G from GroupLieAlgebra.rightMaurerCartan
        𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
        (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x
          (Lorentz.Vector.basis μ))).val) =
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
    have hUinv : ContDiff ℝ ∞ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := contDiff_inv_val U
    ⟨{ val := taylorSeriesMatrix x₀ fun x => ((U x).1 : Matrix κ κ ℂ)
       inv := taylorSeriesMatrix x₀ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ)
       val_inv := by rw [← taylorSeriesMatrix_mul x₀ hU hUinv]; simp [Pi.mul_def]
       inv_val := by rw [← taylorSeriesMatrix_mul x₀ hUinv hU]; simp [Pi.mul_def] },
     by
       convert (U x₀).2
       exact Units.ext (mapMatrix_constantCoeff_taylorSeriesMatrix x₀ _),
     fun μ => by
       have hU' : ContDiff ℝ ∞ (∂_ μ fun x => ((U x).1 : Matrix κ κ ℂ)) :=
         SpaceTime.contDiff_deriv μ _ (ContDiff.of_le (n := ∞) hU (by simp))
       change (taylorSeriesMatrix x₀ _).map (pderiv μ) * taylorSeriesMatrix x₀ _ ∈ G.jetLieAlgebra
       rw [← taylorSeriesMatrix_deriv x₀ μ hU, ← taylorSeriesMatrix_mul x₀ hU' hUinv]
       refine G.taylorSeriesMatrix_mem_jetLieAlgebra x₀ (hU'.mul hUinv) fun x => ?_
       change fderiv ℝ (fun y => ((U y).1 : Matrix κ κ ℂ)) x (Lorentz.Vector.basis μ) *
         (↑(U x).1⁻¹ : Matrix κ κ ℂ) ∈ G.lieAlgebra
       rw [← rightMaurerCartan_val U x (Lorentz.Vector.basis μ)]
       exact (show ClosedSubgroupLieAlgebra G from GroupLieAlgebra.rightMaurerCartan
         𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
         (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x
           (Lorentz.Vector.basis μ))).mem⟩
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

/-- The jet at a spacetime point of a geometric smooth gauge transformation of `G.TrivialBundle 3`,
  as a group homomorphism into `G.gaugeJetGroup`. -/
noncomputable def smoothGaugeTransformJetAt (x₀ : SpaceTime) :
    GaugeTheory.smoothGaugeTransforms 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
        G.toSubgroup (G.TrivialBundle 3) →*
      G.gaugeJetGroup :=
  (G.gaugeJetAt x₀).comp GaugeTheory.smoothGaugeTransforms.trivialEquiv.toMonoidHom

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
        (show ClosedSubgroupLieAlgebra G from GroupLieAlgebra.rightMaurerCartan
          𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x)
          (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x
            (Lorentz.Vector.basis μ))).val := by
  rw [maurerCartan_val, gaugeJetAt_val, gaugeJetAt_inv_val,
    G.taylorSeriesMatrix_rightMaurerCartan]

/-- Evaluating the Maurer–Cartan form of the jet of a smooth local gauge transformation
  at the base point recovers its pullback right Maurer–Cartan form at that point. -/
lemma evalLie_maurerCartan_gaugeJetAt (x₀ : SpaceTime)
    (U : C^∞⟮𝓘(ℝ, SpaceTime), SpaceTime; 𝓘(ℝ, ClosedSubgroupLieAlgebra G), G.toSubgroup⟯)
    (μ : Fin 1 ⊕ Fin 3) :
    (G.evalLie (G.maurerCartan (G.gaugeJetAt x₀ U) μ) : Matrix κ κ ℂ) =
      (show ClosedSubgroupLieAlgebra G from GroupLieAlgebra.rightMaurerCartan
        𝓘(ℝ, ClosedSubgroupLieAlgebra G) (U x₀)
        (mfderiv 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G) U x₀
          (Lorentz.Vector.basis μ))).val := by
  rw [evalLie_val, G.maurerCartan_gaugeJetAt x₀ U μ, mapMatrix_constantCoeff_taylorSeriesMatrix]

/-!

## B. Smooth gauge potentials and principal connections to Lie algebra jets

-/

/-- The Lie algebra jet at a spacetime point of a smooth geometric gauge potential in a coordinate
  direction, obtained by taking the entrywise Taylor series of its component. -/
noncomputable def potentialJetAt (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ : Fin 1 ⊕ Fin 3) : G.jetLieSubalgebra :=
  ⟨taylorSeriesMatrix x₀ fun x =>
      (show ClosedSubgroupLieAlgebra G from A.form x (Lorentz.Vector.basis μ)).val,
    G.taylorSeriesMatrix_mem_jetLieAlgebra x₀
      ((contDiff_gaugePotential_val A).comp (contDiff_id.prodMk contDiff_const))
      fun x => (show ClosedSubgroupLieAlgebra G from A.form x (Lorentz.Vector.basis μ)).mem⟩

@[simp]
lemma potentialJetAt_val (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ : Fin 1 ⊕ Fin 3) :
    (G.potentialJetAt x₀ A μ : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ fun x =>
        (show ClosedSubgroupLieAlgebra G from A.form x (Lorentz.Vector.basis μ)).val := rfl

/-- Evaluating the jet of a gauge potential at the base point recovers its component at that
  point. -/
lemma evalLie_potentialJetAt (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (μ : Fin 1 ⊕ Fin 3) :
    (G.evalLie (G.potentialJetAt x₀ A μ) : Matrix κ κ ℂ) =
      (show ClosedSubgroupLieAlgebra G from A.form x₀ (Lorentz.Vector.basis μ)).val := by
  rw [evalLie_val, potentialJetAt_val, mapMatrix_constantCoeff_taylorSeriesMatrix]

/-- Formal differentiation of the jet of a gauge potential matches taking the Taylor series of
  its spacetime derivative. -/
lemma derivJ_potentialJetAt (x₀ : SpaceTime)
    (A : GaugeTheory.GaugePotential 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      SpaceTime G.toSubgroup) (ν μ : Fin 1 ⊕ Fin 3) :
    (G.derivJ ν (G.potentialJetAt x₀ A μ) : Matrix κ κ SpaceTimeAlgebra) =
      taylorSeriesMatrix x₀ (∂_ ν fun x =>
        (show ClosedSubgroupLieAlgebra G from A.form x (Lorentz.Vector.basis μ)).val) :=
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
  have hUinv : ContDiff ℝ ∞ fun x => (↑(U x).1⁻¹ : Matrix κ κ ℂ) := contDiff_inv_val U
  have hg : ContDiff ℝ ∞ (fun x : SpaceTime => (x, Lorentz.Vector.basis μ)) :=
    contDiff_id.prodMk contDiff_const
  have hA : ContDiff ℝ ∞ fun x =>
      (show ClosedSubgroupLieAlgebra G from A.form x (Lorentz.Vector.basis μ)).val :=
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

/-- The Lie algebra jet at a spacetime point of a geometric principal connection on
  `G.TrivialBundle 3` in a coordinate direction, defined via its potential on the identity
  section. -/
noncomputable def connectionJetAt (x₀ : SpaceTime)
    (c : GaugeTheory.PrincipalConnection 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      G.toSubgroup (G.TrivialBundle 3)) (μ : Fin 1 ⊕ Fin 3) : G.jetLieSubalgebra :=
  G.potentialJetAt x₀ c.trivialPotential μ

/-- Taking the jet at a spacetime point intertwines the geometric gauge action on principal
  connections of `G.TrivialBundle 3` with the adjoint action and Maurer–Cartan shift on Lie
  algebra jets. -/
lemma connectionJetAt_smul (x₀ : SpaceTime)
    (f : GaugeTheory.smoothGaugeTransforms 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      G.toSubgroup (G.TrivialBundle 3))
    (c : GaugeTheory.PrincipalConnection 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ClosedSubgroupLieAlgebra G)
      G.toSubgroup (G.TrivialBundle 3)) (μ : Fin 1 ⊕ Fin 3) :
    G.connectionJetAt x₀ (f • c) μ =
      G.adjointJ (G.smoothGaugeTransformJetAt x₀ f) (G.connectionJetAt x₀ c μ) -
        G.maurerCartan (G.smoothGaugeTransformJetAt x₀ f) μ := by
  simp [connectionJetAt, smoothGaugeTransformJetAt,
    GaugeTheory.PrincipalConnection.trivialPotential_smul, potentialJetAt_smul]

end GlobalGaugeGroup
