/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Krystian Nowakowski
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.Function.BoundedMeasurableFunction
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.PVM.ProjectionValuedMeasure

/-!
# Bounded-Measurable Spectral Calculus

This file extends `QuantumLib.ProjectionValuedMeasure` from simple functions to bounded measurable
functions. It defines scalar integrals against the scalar complex measures associated to a
resolution of the identity, packages those integrals as continuous sesquilinear forms and
reconstructs the corresponding bounded operators.

## Main definitions

- `MeasureTheory.ResolutionOfIdentity.scalarIntegral`
- `MeasureTheory.ResolutionOfIdentity.scalarKernel`
- `MeasureTheory.ResolutionOfIdentity.mapFromScalarKernel`
- `MeasureTheory.ResolutionOfIdentity.mapFromScalarKernelLinear`

## Main statements

- `MeasureTheory.ResolutionOfIdentity.scalarIntegral_eq_integral`: the scalar integral is
  Mathlib's pairing integral `∫ᵛ p, f p ∂[ContinuousLinearMap.mul ℝ ℂ; μ_{x,y}]`.

## References

This file is adapted from the `SpectralThm` development of Oliver Butterley and Yoh Tanimoto.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/MeasureTheory/PVM/ProjectionValuedMeasureCalculus.lean`, with the author's permission.
-/

@[expose] public noncomputable section
namespace MeasureTheory

open MeasureTheory
open scoped BigOperators Function InnerProductSpace ENNReal

variable {α : Type*} [MeasurableSpace α]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section BoundedMeasurableCalculus

theorem BoundedMeasurableFunction.integrable_toComplexMeasure_variation
    (f : BoundedMeasurableFunction α ℂ) (E : ResolutionOfIdentity α H) (x y : H) :
    Integrable f (VectorMeasure.variation (E.toComplexMeasure x y)) :=
  E.integrable_of_bounded_measurable f f.measurable f.isBounded_range x y

/-- The scalar integral of a bounded measurable function against `E.toComplexMeasure x y`. -/
noncomputable def ResolutionOfIdentity.scalarIntegral (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (x y : H) : ℂ :=
  (E.toComplexMeasure x y).integral
    ((BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y).toL1 f)

theorem ResolutionOfIdentity.scalarIntegral_eq_integral_of_measure_eq
    (E : ResolutionOfIdentity α H) (f : BoundedMeasurableFunction α ℂ) {x y : H}
    {μ : MeasureTheory.ComplexMeasure α} (hμ : E.toComplexMeasure x y = μ)
    (hInt : Integrable f μ.variation) :
    E.scalarIntegral f x y = μ.integral (hInt.toL1 f) := by
  let hint := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  calc
    E.scalarIntegral f x y =
        MeasureTheory.setToFun (E.toComplexMeasure x y).variation
          (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) (E.toComplexMeasure x y))
          (dominatedFinMeasAdditive_weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ)
            (E.toComplexMeasure x y)) f := by
          rw [ResolutionOfIdentity.scalarIntegral]
          exact ComplexMeasure.integral_eq_setToFun _ _ hint
    _ =
        MeasureTheory.setToFun μ.variation
          (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) μ)
          (dominatedFinMeasAdditive_weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) μ) f := by
          simp [hμ]
    _ = μ.integral (hInt.toL1 f) := by
          exact (ComplexMeasure.integral_eq_setToFun _ _ hInt).symm

theorem ResolutionOfIdentity.scalarIntegral_congr_ae
    (E : ResolutionOfIdentity α H) {f g : BoundedMeasurableFunction α ℂ} {x y : H}
    (hfg : (f : α → ℂ) =ᵐ[VectorMeasure.variation (E.toComplexMeasure x y)] g) :
    E.scalarIntegral f x y = E.scalarIntegral g x y := by
  let μ := E.toComplexMeasure x y
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hf := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  let hg := BoundedMeasurableFunction.integrable_toComplexMeasure_variation g E x y
  calc
    E.scalarIntegral f x y
      = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT f := by
          rw [ResolutionOfIdentity.scalarIntegral]
          exact ComplexMeasure.integral_eq_setToFun μ f hf
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT g := by
          exact MeasureTheory.setToFun_congr_ae hT hfg
    _ = E.scalarIntegral g x y := by
          rw [ResolutionOfIdentity.scalarIntegral]
          exact (ComplexMeasure.integral_eq_setToFun μ g hg).symm

/-- The scalar integral is Mathlib's pairing integral against `μ_{x,y}(s) = ⟪x, E(s) y⟫`, for
the multiplication pairing (`ComplexMeasure.integral_toL1_eq_integral`). -/
theorem ResolutionOfIdentity.scalarIntegral_eq_integral (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarIntegral f x y = ∫ᵛ p, f p ∂[ContinuousLinearMap.mul ℝ ℂ; E.toComplexMeasure x y] :=
  ComplexMeasure.integral_toL1_eq_integral _ _

theorem ResolutionOfIdentity.toComplexMeasure_variation_eq_zero_of_eventProjection_eq_zero
    (E : ResolutionOfIdentity α H) {s : Set α} (hs : MeasurableSet s)
    (hEs : E.eventProjection s = 0) (x y : H) :
    VectorMeasure.variation (E.toComplexMeasure x y) s = 0 := by
  refine VectorMeasure.variation_eq_zero_of_forall_apply_eq_zero (μ := E.toComplexMeasure x y) hs ?_
  intro t ht hts
  rw [ResolutionOfIdentity.toComplexMeasure_apply]
  have hEt : E t = 0 := by
    calc
      E t = E t * E s := by
        rw [E.mul_eq_left_of_subset ht hs hts]
      _ = E t * 0 := by
        simpa [ResolutionOfIdentity.eventProjection] using
          congrArg (fun A : H →L[ℂ] H => E t * A) hEs
      _ = 0 := by simp
  simp [hEt]

theorem ResolutionOfIdentity.ae_eq_of_eqOn_compl_of_eventProjection_eq_zero
    (E : ResolutionOfIdentity α H) {f g : BoundedMeasurableFunction α ℂ} {s : Set α}
    (hs : MeasurableSet s) (hEs : E.eventProjection s = 0) (hfg : Set.EqOn f g sᶜ)
    (x y : H) :
    (f : α → ℂ) =ᵐ[VectorMeasure.variation (E.toComplexMeasure x y)] g := by
  change ∀ᵐ a ∂VectorMeasure.variation (E.toComplexMeasure x y), f a = g a
  rw [MeasureTheory.ae_iff]
  apply le_antisymm ?_ bot_le
  have hsub : {a | ¬f a = g a} ⊆ s := by
    intro a ha
    by_contra has
    exact ha (hfg has)
  calc
    VectorMeasure.variation (E.toComplexMeasure x y) {a | ¬f a = g a}
      ≤ VectorMeasure.variation (E.toComplexMeasure x y) s := MeasureTheory.measure_mono hsub
    _ = 0 := E.toComplexMeasure_variation_eq_zero_of_eventProjection_eq_zero hs hEs x y

theorem ResolutionOfIdentity.eventProjection_eq_zero_of_forall_variation_eq_zero
    (E : ResolutionOfIdentity α H) {s : Set α}
    (hvar : ∀ x y, VectorMeasure.variation (E.toComplexMeasure x y) s = 0) :
    E.eventProjection s = 0 := by
  apply ContinuousLinearMap.ext_inner
  intro x y
  have hnorm := VectorMeasure.eNorm_measure_le_variation (E.toComplexMeasure x y) s
  have hzeroNorm : ‖E.toComplexMeasure x y s‖ₑ = 0 := by
    have hle : ‖E.toComplexMeasure x y s‖ₑ ≤ 0 := by
      simpa [hvar x y] using hnorm
    exact le_antisymm hle bot_le
  have hμzero : E.toComplexMeasure x y s = 0 := by
    simpa using hzeroNorm
  simpa [ResolutionOfIdentity.eventProjection,
    ResolutionOfIdentity.toComplexMeasure_apply] using hμzero

theorem ResolutionOfIdentity.scalarIntegral_map
    {β : Type*} [MeasurableSpace β] [TopologicalSpace β] [SecondCountableTopology β]
    [OpensMeasurableSpace β] (E : ResolutionOfIdentity α H)
    (g : α → β) (hg : Measurable g) (f : BoundedMeasurableFunction β ℂ)
    (x y : H) :
    (E.map g hg).scalarIntegral f x y = E.scalarIntegral (f.compMeasurable g hg) x y := by
  have hμ :
      (E.map g hg).toComplexMeasure x y = (E.toComplexMeasure x y).map g := by
    refine MeasureTheory.VectorMeasure.ext ?_
    intro s hs
    rw [ResolutionOfIdentity.toComplexMeasure_map_apply E g hg x y s hs]
    symm
    exact VectorMeasure.map_apply (E.toComplexMeasure x y) hg hs
  let hf :=
    BoundedMeasurableFunction.integrable_toComplexMeasure_variation f (E.map g hg) x y
  let hfcomp :=
    BoundedMeasurableFunction.integrable_toComplexMeasure_variation (f.compMeasurable g hg) E x y
  have hfμ :
      Integrable f
        (((E.toComplexMeasure x y).map g : MeasureTheory.ComplexMeasure β).variation) := by
    simpa [hμ] using hf
  calc
    (E.map g hg).scalarIntegral f x y
      = MeasureTheory.ComplexMeasure.integral
          (μ := ((E.toComplexMeasure x y).map g : MeasureTheory.ComplexMeasure β))
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (f : β → ℂ)) hfμ) := by
            exact (E.map g hg).scalarIntegral_eq_integral_of_measure_eq f
              (x := x) (y := y) hμ hfμ
    _ = MeasureTheory.ComplexMeasure.integral (μ := E.toComplexMeasure x y)
          (MeasureTheory.Integrable.toL1 (β := ℂ)
            (f := ((f.compMeasurable g hg : BoundedMeasurableFunction α ℂ) : α → ℂ)) hfcomp) := by
            simpa [BoundedMeasurableFunction.coe_compMeasurable] using
              MeasureTheory.ComplexMeasure.integral_map_eq_integral_comp
                (μ := E.toComplexMeasure x y) g hg f.measurable hfμ hfcomp
    _ = E.scalarIntegral (f.compMeasurable g hg) x y := by
          symm
          exact E.scalarIntegral_eq_integral_of_measure_eq (f.compMeasurable g hg)
            (x := x) (y := y) (hμ := rfl) hfcomp

theorem ResolutionOfIdentity.scalarIntegral_zero (E : ResolutionOfIdentity α H) (x y : H) :
    E.scalarIntegral (0 : BoundedMeasurableFunction α ℂ) x y = 0 := by
  let μ := E.toComplexMeasure x y
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let h0 := BoundedMeasurableFunction.integrable_toComplexMeasure_variation
    (0 : BoundedMeasurableFunction α ℂ) E x y
  calc
    E.scalarIntegral (0 : BoundedMeasurableFunction α ℂ) x y = μ.integral (h0.toL1 0) := by
      exact E.scalarIntegral_eq_integral_of_measure_eq (0 : BoundedMeasurableFunction α ℂ)
        (x := x) (y := y) (hμ := rfl) h0
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT (0 : α → ℂ) := by
      exact ComplexMeasure.integral_eq_setToFun μ (0 : α → ℂ) h0
    _ = 0 := MeasureTheory.setToFun_zero hT

theorem ResolutionOfIdentity.scalarIntegral_add (E : ResolutionOfIdentity α H)
    (f g : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarIntegral (f + g) x y = E.scalarIntegral f x y + E.scalarIntegral g x y := by
  let μ := E.toComplexMeasure x y
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hf := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  let hg := BoundedMeasurableFunction.integrable_toComplexMeasure_variation g E x y
  let hfg := BoundedMeasurableFunction.integrable_toComplexMeasure_variation (f + g) E x y
  calc
    E.scalarIntegral (f + g) x y = μ.integral (hfg.toL1 (f + g)) := by
      exact E.scalarIntegral_eq_integral_of_measure_eq (f + g) (x := x) (y := y) (hμ := rfl) hfg
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT (f + g) := by
      exact ComplexMeasure.integral_eq_setToFun μ (f + g) hfg
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT f +
          MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT g := by
            exact MeasureTheory.setToFun_add hT hf hg
    _ = μ.integral (hf.toL1 f) + μ.integral (hg.toL1 g) := by
      rw [← ComplexMeasure.integral_eq_setToFun μ f hf,
        ← ComplexMeasure.integral_eq_setToFun μ g hg]
    _ = E.scalarIntegral f x y + E.scalarIntegral g x y := by
      rw [← E.scalarIntegral_eq_integral_of_measure_eq f (x := x) (y := y) (hμ := rfl) hf,
        ← E.scalarIntegral_eq_integral_of_measure_eq g (x := x) (y := y) (hμ := rfl) hg]

theorem ResolutionOfIdentity.scalarIntegral_neg (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarIntegral (-f) x y = -E.scalarIntegral f x y := by
  let μ := E.toComplexMeasure x y
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hf := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  let hneg := BoundedMeasurableFunction.integrable_toComplexMeasure_variation (-f) E x y
  calc
    E.scalarIntegral (-f) x y = μ.integral (hneg.toL1 (-f)) := by
      exact E.scalarIntegral_eq_integral_of_measure_eq (-f) (x := x) (y := y) (hμ := rfl) hneg
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT (-f) := by
      exact ComplexMeasure.integral_eq_setToFun μ (-f) hneg
    _ = -MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT f := by
      exact MeasureTheory.setToFun_neg hT f
    _ = -μ.integral (hf.toL1 f) := by
      rw [← ComplexMeasure.integral_eq_setToFun μ f hf]
    _ = -E.scalarIntegral f x y := by
      rw [← E.scalarIntegral_eq_integral_of_measure_eq f (x := x) (y := y) (hμ := rfl) hf]

theorem ResolutionOfIdentity.scalarIntegral_sub (E : ResolutionOfIdentity α H)
    (f g : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarIntegral (f - g) x y = E.scalarIntegral f x y - E.scalarIntegral g x y := by
  let μ := E.toComplexMeasure x y
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hf := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  let hg := BoundedMeasurableFunction.integrable_toComplexMeasure_variation g E x y
  let hsub := BoundedMeasurableFunction.integrable_toComplexMeasure_variation (f - g) E x y
  calc
    E.scalarIntegral (f - g) x y = μ.integral (hsub.toL1 (f - g)) := by
      exact E.scalarIntegral_eq_integral_of_measure_eq (f - g) (x := x) (y := y) (hμ := rfl) hsub
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT (f - g) := by
      exact ComplexMeasure.integral_eq_setToFun μ (f - g) hsub
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT f -
          MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT g := by
            exact MeasureTheory.setToFun_sub hT hf hg
    _ = μ.integral (hf.toL1 f) - μ.integral (hg.toL1 g) := by
      rw [← ComplexMeasure.integral_eq_setToFun μ f hf,
        ← ComplexMeasure.integral_eq_setToFun μ g hg]
    _ = E.scalarIntegral f x y - E.scalarIntegral g x y := by
      rw [← E.scalarIntegral_eq_integral_of_measure_eq f (x := x) (y := y) (hμ := rfl) hf,
        ← E.scalarIntegral_eq_integral_of_measure_eq g (x := x) (y := y) (hμ := rfl) hg]

theorem ResolutionOfIdentity.scalarIntegral_smul (E : ResolutionOfIdentity α H)
    (c : ℂ) (f : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarIntegral (c • f) x y = c * E.scalarIntegral f x y := by
  let μ := E.toComplexMeasure x y
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hc : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  let hf := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  let hcf := BoundedMeasurableFunction.integrable_toComplexMeasure_variation (c • f) E x y
  have h_smul : ∀ c' : ℂ, ∀ s z,
      weightedVectorSMul B μ s (c' • z) = c' • weightedVectorSMul B μ s z := by
    intro c' s z
    simp [B, weightedVectorSMul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, mul_assoc]
  calc
    E.scalarIntegral (c • f) x y = μ.integral (hcf.toL1 (c • f)) := by
      exact E.scalarIntegral_eq_integral_of_measure_eq (c • f) (x := x) (y := y) (hμ := rfl) hcf
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT (c • f) := by
      exact ComplexMeasure.integral_eq_setToFun μ (c • f) hcf
    _ = c • MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT f := by
      exact MeasureTheory.setToFun_smul hT h_smul c f
    _ = c * μ.integral (hf.toL1 f) := by
      rw [← ComplexMeasure.integral_eq_setToFun μ f hf]
      simp [smul_eq_mul]
    _ = c * E.scalarIntegral f x y := by
      rw [← E.scalarIntegral_eq_integral_of_measure_eq f (x := x) (y := y) (hμ := rfl) hf]

theorem ResolutionOfIdentity.scalarIntegral_add_left (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (x₁ x₂ y : H) :
    E.scalarIntegral f (x₁ + x₂) y = E.scalarIntegral f x₁ y + E.scalarIntegral f x₂ y := by
  let μ₁ := E.toComplexMeasure x₁ y
  let μ₂ := E.toComplexMeasure x₂ y
  let h₁ := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x₁ y
  let h₂ := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x₂ y
  let hsum : Integrable f (μ₁.variation + μ₂.variation) := h₁.add_measure h₂
  let hplus : Integrable f (μ₁ + μ₂).variation :=
    hsum.of_measure_le_smul (c := 1) ENNReal.one_ne_top
      (by simpa using (VectorMeasure.variation_add_le))
  calc
    E.scalarIntegral f (x₁ + x₂) y = (μ₁ + μ₂).integral (hplus.toL1 f) := by
      refine E.scalarIntegral_eq_integral_of_measure_eq f
        (by simpa [μ₁, μ₂] using E.toComplexMeasure_add_left x₁ x₂ y) hplus
    _ = μ₁.integral (h₁.toL1 f) + μ₂.integral (h₂.toL1 f) :=
      ComplexMeasure.integral_add_of_integrable μ₁ μ₂ f hsum
    _ = E.scalarIntegral f x₁ y + E.scalarIntegral f x₂ y := by
      rw [← E.scalarIntegral_eq_integral_of_measure_eq f (hμ := rfl) h₁,
        ← E.scalarIntegral_eq_integral_of_measure_eq f (hμ := rfl) h₂]

theorem ResolutionOfIdentity.scalarIntegral_add_right (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (x y₁ y₂ : H) :
    E.scalarIntegral f x (y₁ + y₂) = E.scalarIntegral f x y₁ + E.scalarIntegral f x y₂ := by
  let μ₁ := E.toComplexMeasure x y₁
  let μ₂ := E.toComplexMeasure x y₂
  let h₁ := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y₁
  let h₂ := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y₂
  let hsum : Integrable f (μ₁.variation + μ₂.variation) := h₁.add_measure h₂
  let hplus : Integrable f (μ₁ + μ₂).variation :=
    hsum.of_measure_le_smul (c := 1) ENNReal.one_ne_top
      (by simpa using (VectorMeasure.variation_add_le))
  calc
    E.scalarIntegral f x (y₁ + y₂) = (μ₁ + μ₂).integral (hplus.toL1 f) := by
      refine E.scalarIntegral_eq_integral_of_measure_eq f
        (by simpa [μ₁, μ₂] using E.toComplexMeasure_add_right x y₁ y₂) hplus
    _ = μ₁.integral (h₁.toL1 f) + μ₂.integral (h₂.toL1 f) :=
      ComplexMeasure.integral_add_of_integrable μ₁ μ₂ f hsum
    _ = E.scalarIntegral f x y₁ + E.scalarIntegral f x y₂ := by
      rw [← E.scalarIntegral_eq_integral_of_measure_eq f (hμ := rfl) h₁,
        ← E.scalarIntegral_eq_integral_of_measure_eq f (hμ := rfl) h₂]

theorem ResolutionOfIdentity.scalarIntegral_smul_left (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (c : ℂ) (x y : H) :
    E.scalarIntegral f (c • x) y = starRingEnd ℂ c * E.scalarIntegral f x y := by
  let μ := E.toComplexMeasure x y
  let hμ := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  let hsmul : Integrable f ((starRingEnd ℂ c • μ).variation) :=
    hμ.of_measure_le_smul (c := ENNReal.ofReal ‖starRingEnd ℂ c‖) ENNReal.ofReal_ne_top
      (VectorMeasure.variation_smul_le (starRingEnd ℂ c) μ)
  calc
    E.scalarIntegral f (c • x) y = (starRingEnd ℂ c • μ).integral (hsmul.toL1 f) := by
      refine E.scalarIntegral_eq_integral_of_measure_eq f
        (by simpa [μ] using E.toComplexMeasure_smul_left c x y) hsmul
    _ = starRingEnd ℂ c * μ.integral (hμ.toL1 f) :=
      ComplexMeasure.integral_smul_of_integrable μ (starRingEnd ℂ c) f hμ
    _ = starRingEnd ℂ c * E.scalarIntegral f x y := by
      rw [← E.scalarIntegral_eq_integral_of_measure_eq f (hμ := rfl) hμ]

theorem ResolutionOfIdentity.scalarIntegral_smul_right (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (c : ℂ) (x y : H) :
    E.scalarIntegral f x (c • y) = c * E.scalarIntegral f x y := by
  let μ := E.toComplexMeasure x y
  let hμ := BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  let hsmul : Integrable f (c • μ).variation :=
    hμ.of_measure_le_smul (c := ENNReal.ofReal ‖c‖) ENNReal.ofReal_ne_top
      (VectorMeasure.variation_smul_le c μ)
  calc
    E.scalarIntegral f x (c • y) = (c • μ).integral (hsmul.toL1 f) := by
      refine E.scalarIntegral_eq_integral_of_measure_eq f
        (by simpa [μ] using E.toComplexMeasure_smul_right c x y) hsmul
    _ = c * μ.integral (hμ.toL1 f) := ComplexMeasure.integral_smul_of_integrable μ c f hμ
    _ = c * E.scalarIntegral f x y := by
      rw [← E.scalarIntegral_eq_integral_of_measure_eq f (hμ := rfl) hμ]

theorem indicator_mul_eq_indicator
    (s : Set α) (hs : MeasurableSet s) (f : BoundedMeasurableFunction α ℂ) :
    (((BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f :
        BoundedMeasurableFunction α ℂ) : α → ℂ) = s.indicator (fun y => f y) := by
  funext x
  by_cases hx : x ∈ s
  · simp [BoundedMeasurableFunction.indicator, BoundedMeasurableFunction.mul_apply, hx]
  · simp [BoundedMeasurableFunction.indicator, BoundedMeasurableFunction.mul_apply, hx]

theorem ResolutionOfIdentity.scalarIntegral_eventProjection_right (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) (f : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarIntegral f x (E.eventProjection s y) =
      E.scalarIntegral
        ((BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f) x y := by
  let μ : ComplexMeasure α := E.toComplexMeasure x y
  let g : BoundedMeasurableFunction α ℂ :=
    (BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  have hμ :
      E.toComplexMeasure x (E.eventProjection s y) = (μ.restrict s : ComplexMeasure α) := by
    simpa [μ] using E.toComplexMeasure_eventProjection_right hs x y
  have hμvar :
      VectorMeasure.variation (E.toComplexMeasure x (E.eventProjection s y)) =
        VectorMeasure.variation (μ.restrict s : ComplexMeasure α) := by
    simpa [μ] using congrArg VectorMeasure.variation hμ
  have hfrestrict : Integrable f ((μ.restrict s : ComplexMeasure α).variation) := by
    simpa [hμvar] using
      BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x (E.eventProjection s y)
  have hIntg : Integrable g μ.variation :=
    BoundedMeasurableFunction.integrable_toComplexMeasure_variation g E x y
  have hfun : ((g : BoundedMeasurableFunction α ℂ) : α → ℂ) = s.indicator (fun z => f z) :=
    indicator_mul_eq_indicator s hs f
  have hind : Integrable (s.indicator (fun z => f z)) μ.variation :=
    hIntg.congr (Filter.Eventually.of_forall fun z => by simpa using congrFun hfun z)
  calc
    E.scalarIntegral f x (E.eventProjection s y)
      = ComplexMeasure.integral (μ := (μ.restrict s : ComplexMeasure α))
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f) hfrestrict) := by
            exact E.scalarIntegral_eq_integral_of_measure_eq f
              (x := x) (y := E.eventProjection s y) hμ hfrestrict
    _ = μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := s.indicator (fun z => f z)) hind) := by
            exact ComplexMeasure.integral_restrict_eq_integral_indicator μ hs f.measurable
              hfrestrict hind
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT g := by
          rw [ComplexMeasure.integral_eq_setToFun μ (s.indicator (fun z => f z)) hind]
          exact MeasureTheory.setToFun_congr_ae hT
            (Filter.Eventually.of_forall fun z => by simpa using (congrFun hfun z).symm)
    _ = μ.integral (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hIntg) := by
          symm
          exact ComplexMeasure.integral_eq_setToFun μ g hIntg
    _ = E.scalarIntegral g x y := by
          symm
          exact E.scalarIntegral_eq_integral_of_measure_eq g (x := x) (y := y) (hμ := rfl) hIntg

theorem ResolutionOfIdentity.scalarIntegral_eventProjection_left (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) (f : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarIntegral f (E.eventProjection s x) y =
      E.scalarIntegral
        ((BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f) x y := by
  let μ : ComplexMeasure α := E.toComplexMeasure x y
  let g : BoundedMeasurableFunction α ℂ :=
    (BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  have hμ :
      E.toComplexMeasure (E.eventProjection s x) y = (μ.restrict s : ComplexMeasure α) := by
    simpa [μ] using E.toComplexMeasure_eventProjection_left hs x y
  have hμvar :
      VectorMeasure.variation (E.toComplexMeasure (E.eventProjection s x) y) =
        VectorMeasure.variation (μ.restrict s : ComplexMeasure α) := by
    simpa [μ] using congrArg VectorMeasure.variation hμ
  have hfrestrict : Integrable f ((μ.restrict s : ComplexMeasure α).variation) := by
    simpa [hμvar] using
      BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E (E.eventProjection s x) y
  have hIntg : Integrable g μ.variation :=
    BoundedMeasurableFunction.integrable_toComplexMeasure_variation g E x y
  have hfun : ((g : BoundedMeasurableFunction α ℂ) : α → ℂ) = s.indicator (fun z => f z) :=
    indicator_mul_eq_indicator s hs f
  have hind : Integrable (s.indicator (fun z => f z)) μ.variation :=
    hIntg.congr (Filter.Eventually.of_forall fun z => by simpa using congrFun hfun z)
  calc
    E.scalarIntegral f (E.eventProjection s x) y
      = ComplexMeasure.integral (μ := (μ.restrict s : ComplexMeasure α))
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f) hfrestrict) := by
            exact E.scalarIntegral_eq_integral_of_measure_eq f
              (x := E.eventProjection s x) (y := y) hμ hfrestrict
    _ = μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := s.indicator (fun z => f z)) hind) := by
            exact ComplexMeasure.integral_restrict_eq_integral_indicator μ hs f.measurable
              hfrestrict hind
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT g := by
          rw [ComplexMeasure.integral_eq_setToFun μ (s.indicator (fun z => f z)) hind]
          exact MeasureTheory.setToFun_congr_ae hT
            (Filter.Eventually.of_forall fun z => by simpa using (congrFun hfun z).symm)
    _ = μ.integral (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hIntg) := by
          symm
          exact ComplexMeasure.integral_eq_setToFun μ g hIntg
    _ = E.scalarIntegral g x y := by
          symm
          exact E.scalarIntegral_eq_integral_of_measure_eq g (x := x) (y := y) (hμ := rfl) hIntg

theorem ResolutionOfIdentity.exists_scalarIntegral_bound (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) :
    ∃ C ≥ 0, ∀ x y, ‖E.scalarIntegral f x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨K, hK⟩ := f.isBounded_range.exists_norm_le
  have hnormnonneg :
      0 ≤ ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ := by
    exact norm_nonneg (ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
  have hCnonneg :
      0 ≤ ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ * max K 0 := by
    exact mul_nonneg hnormnonneg (le_max_right _ _)
  refine ⟨‖ContinuousLinearMap.mul ℝ ℂ‖ * max K 0,
    hCnonneg, ?_⟩
  intro x y
  let ν : Measure α := VectorMeasure.variation (E.toComplexMeasure x y)
  let hint : Integrable f ν :=
    BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y
  have hL1 :
      (BoundedMeasurableFunction.integrable_toComplexMeasure_variation f E x y).toL1 f =
        hint.toL1 f := rfl
  have hIntegral :
      ‖E.scalarIntegral f x y‖ ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ * ‖hint.toL1 f‖ := by
    rw [ResolutionOfIdentity.scalarIntegral, hL1, ComplexMeasure.integral_apply]
    exact VectorMeasureWithPairing.integral_le
      (Bμ := (E.toComplexMeasure x y).withPairing) (hint.toL1 f)
  have hL1Norm : ‖hint.toL1 f‖ ≤ max K 0 * (‖x‖ * ‖y‖) := by
    rw [hint.norm_toL1_eq_lintegral_norm]
    have hlin :
        ∫⁻ ω, ENNReal.ofReal ‖f ω‖ ∂ν ≤ ENNReal.ofReal (max K 0) * ν Set.univ := by
      calc
        ∫⁻ ω, ENNReal.ofReal ‖f ω‖ ∂ν ≤ ∫⁻ ω, ENNReal.ofReal (max K 0) ∂ν := by
          refine lintegral_mono ?_
          intro ω
          exact ENNReal.ofReal_le_ofReal
            ((hK (f ω) (Set.mem_range_self ω)).trans (le_max_left _ _))
        _ = ENNReal.ofReal (max K 0) * ν Set.univ := by rw [lintegral_const]
    have hvariationReal : ν.real Set.univ ≤ ‖x‖ * ‖y‖ := by
      rw [Measure.real]
      simpa [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
        (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).2
          (E.toComplexMeasure_variation_univ_le x y)
    have hlinTop : ∫⁻ ω, ENNReal.ofReal ‖f ω‖ ∂ν < ∞ := by
      simpa [hasFiniteIntegral_iff_eNorm, ofReal_norm] using hint.hasFiniteIntegral
    calc
      (∫⁻ ω, ENNReal.ofReal ‖f ω‖ ∂ν).toReal
          ≤ (ENNReal.ofReal (max K 0) * ν Set.univ).toReal := by
            exact (ENNReal.toReal_le_toReal hlinTop.ne (by finiteness)).2 hlin
      _ = max K 0 * ν.real Set.univ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _), Measure.real]
      _ ≤ max K 0 * (‖x‖ * ‖y‖) := by
        gcongr
  calc
    ‖E.scalarIntegral f x y‖ ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ * ‖hint.toL1 f‖ := hIntegral
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ * (max K 0 * (‖x‖ * ‖y‖)) := by gcongr
    _ = (‖ContinuousLinearMap.mul ℝ ℂ‖ * max K 0) * ‖x‖ * ‖y‖ := by ring

/-- The scalar integral, regarded as a continuous sesquilinear form. -/
noncomputable def ResolutionOfIdentity.scalarKernel (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) : H →L⋆[ℂ] H →L[ℂ] ℂ := by
  let C := Classical.choose (E.exists_scalarIntegral_bound f)
  have hC : ∀ x y, ‖E.scalarIntegral f x y‖ ≤ C * ‖x‖ * ‖y‖ :=
    (Classical.choose_spec (E.exists_scalarIntegral_bound f)).2
  exact LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y ↦ E.scalarIntegral f x y)
      (fun x₁ x₂ y ↦ E.scalarIntegral_add_left f x₁ x₂ y)
      (fun c x y ↦ by simpa [smul_eq_mul] using E.scalarIntegral_smul_left f c x y)
      (fun x y₁ y₂ ↦ E.scalarIntegral_add_right f x y₁ y₂)
      (fun c x y ↦ by simpa [smul_eq_mul] using E.scalarIntegral_smul_right f c x y))
    C hC

@[simp]
theorem ResolutionOfIdentity.scalarKernel_apply (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarKernel f x y = E.scalarIntegral f x y := by
  classical
  simp [ResolutionOfIdentity.scalarKernel, LinearMap.mkContinuous₂_apply]

/-- The bounded operator associated to `scalarKernel` via Fréchet-Riesz. -/
noncomputable def ResolutionOfIdentity.mapFromScalarKernel (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) : H →L[ℂ] H :=
  star (InnerProductSpace.continuousLinearMapOfBilin (E.scalarKernel f))

theorem ResolutionOfIdentity.inner_mapFromScalarKernel_apply (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) (x y : H) :
    ⟪x, (E.mapFromScalarKernel f) y⟫_ℂ = E.scalarIntegral f x y := by
  calc
    ⟪x, (E.mapFromScalarKernel f) y⟫_ℂ =
        ⟪InnerProductSpace.continuousLinearMapOfBilin (E.scalarKernel f) x, y⟫_ℂ := by
          simpa [ResolutionOfIdentity.mapFromScalarKernel] using
            ContinuousLinearMap.star_inner_right
              (InnerProductSpace.continuousLinearMapOfBilin (E.scalarKernel f)) x y
    _ = E.scalarKernel f x y := by
      exact InnerProductSpace.continuousLinearMapOfBilin_apply (B := E.scalarKernel f) x y
    _ = E.scalarIntegral f x y := E.scalarKernel_apply f x y

theorem ResolutionOfIdentity.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
    (E : ResolutionOfIdentity α H) (f : BoundedMeasurableFunction α ℂ) {A : H →L[ℂ] H}
    (hA : ∀ x y, ⟪x, A y⟫_ℂ = E.scalarIntegral f x y) :
    A = E.mapFromScalarKernel f := by
  apply ContinuousLinearMap.ext_inner
  intro x y
  calc
    ⟪x, A y⟫_ℂ = E.scalarIntegral f x y := hA x y
    _ = ⟪x, (E.mapFromScalarKernel f) y⟫_ℂ := (E.inner_mapFromScalarKernel_apply f x y).symm

theorem ResolutionOfIdentity.mapFromScalarKernel_congr_ae
    (E : ResolutionOfIdentity α H) {f g : BoundedMeasurableFunction α ℂ}
    (hfg : ∀ x y,
      (f : α → ℂ) =ᵐ[VectorMeasure.variation (E.toComplexMeasure x y)] g) :
    E.mapFromScalarKernel f = E.mapFromScalarKernel g := by
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral g
  intro x y
  calc
    ⟪x, E.mapFromScalarKernel f y⟫_ℂ = E.scalarIntegral f x y :=
      E.inner_mapFromScalarKernel_apply f x y
    _ = E.scalarIntegral g x y := E.scalarIntegral_congr_ae (x := x) (y := y) (hfg x y)

theorem ResolutionOfIdentity.mapFromScalarKernel_eq_iff_forall_inner_eq_scalarIntegral
    (E : ResolutionOfIdentity α H) (f : BoundedMeasurableFunction α ℂ) {A : H →L[ℂ] H} :
    A = E.mapFromScalarKernel f ↔ ∀ x y, ⟪x, A y⟫_ℂ = E.scalarIntegral f x y := by
  constructor
  · intro hA x y
    rw [hA]
    exact E.inner_mapFromScalarKernel_apply f x y
  · intro hA
    exact E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral f hA

@[simp]
theorem ResolutionOfIdentity.mapFromScalarKernel_zero (E : ResolutionOfIdentity α H) :
    E.mapFromScalarKernel (0 : BoundedMeasurableFunction α ℂ) = 0 := by
  symm
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  simp [E.scalarIntegral_zero x y]

theorem ResolutionOfIdentity.mapFromScalarKernel_add (E : ResolutionOfIdentity α H)
    (f g : BoundedMeasurableFunction α ℂ) :
    E.mapFromScalarKernel (f + g) = E.mapFromScalarKernel f + E.mapFromScalarKernel g := by
  symm
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  calc
    ⟪x, (E.mapFromScalarKernel f + E.mapFromScalarKernel g) y⟫_ℂ
      = ⟪x, E.mapFromScalarKernel f y⟫_ℂ + ⟪x, E.mapFromScalarKernel g y⟫_ℂ := by
          rw [add_apply, inner_add_right]
    _ = E.scalarIntegral f x y + E.scalarIntegral g x y := by
          rw [E.inner_mapFromScalarKernel_apply, E.inner_mapFromScalarKernel_apply]
    _ = E.scalarIntegral (f + g) x y := by
          rw [E.scalarIntegral_add]

theorem ResolutionOfIdentity.mapFromScalarKernel_neg (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) :
    E.mapFromScalarKernel (-f) = -E.mapFromScalarKernel f := by
  symm
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  calc
    ⟪x, (-E.mapFromScalarKernel f) y⟫_ℂ = -⟪x, E.mapFromScalarKernel f y⟫_ℂ := by
      simp
    _ = -E.scalarIntegral f x y := by rw [E.inner_mapFromScalarKernel_apply]
    _ = E.scalarIntegral (-f) x y := by rw [E.scalarIntegral_neg]

theorem ResolutionOfIdentity.mapFromScalarKernel_sub (E : ResolutionOfIdentity α H)
    (f g : BoundedMeasurableFunction α ℂ) :
    E.mapFromScalarKernel (f - g) = E.mapFromScalarKernel f - E.mapFromScalarKernel g := by
  symm
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  calc
    ⟪x, (E.mapFromScalarKernel f - E.mapFromScalarKernel g) y⟫_ℂ
      = ⟪x, E.mapFromScalarKernel f y⟫_ℂ - ⟪x, E.mapFromScalarKernel g y⟫_ℂ := by
          rw [sub_apply, inner_sub_right]
    _ = E.scalarIntegral f x y - E.scalarIntegral g x y := by
          rw [E.inner_mapFromScalarKernel_apply, E.inner_mapFromScalarKernel_apply]
    _ = E.scalarIntegral (f - g) x y := by
          rw [E.scalarIntegral_sub]

theorem ResolutionOfIdentity.mapFromScalarKernel_smul (E : ResolutionOfIdentity α H)
    (c : ℂ) (f : BoundedMeasurableFunction α ℂ) :
    E.mapFromScalarKernel (c • f) = c • E.mapFromScalarKernel f := by
  symm
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  calc
    ⟪x, (c • E.mapFromScalarKernel f) y⟫_ℂ = c * ⟪x, E.mapFromScalarKernel f y⟫_ℂ := by
      rw [smul_apply, inner_smul_right]
    _ = c * E.scalarIntegral f x y := by rw [E.inner_mapFromScalarKernel_apply]
    _ = E.scalarIntegral (c • f) x y := by rw [E.scalarIntegral_smul]

/-- The bounded measurable functional calculus as a complex-linear map. -/
noncomputable def ResolutionOfIdentity.mapFromScalarKernelLinear (E : ResolutionOfIdentity α H) :
    BoundedMeasurableFunction α ℂ →ₗ[ℂ] H →L[ℂ] H where
  toFun := E.mapFromScalarKernel
  map_add' := E.mapFromScalarKernel_add
  map_smul' := E.mapFromScalarKernel_smul

@[simp]
lemma ResolutionOfIdentity.mapFromScalarKernelLinear_apply (E : ResolutionOfIdentity α H)
    (f : BoundedMeasurableFunction α ℂ) :
    E.mapFromScalarKernelLinear f = E.mapFromScalarKernel f :=
  rfl

theorem ResolutionOfIdentity.scalarIntegral_ofSimpleFunc (E : ResolutionOfIdentity α H)
    (f : SimpleFunc α ℂ) (x y : H) :
    E.scalarIntegral (BoundedMeasurableFunction.ofSimpleFunc f) x y =
      ⟪x, E.simpleFuncCalculus f y⟫_ℂ := by
  let hint :=
    BoundedMeasurableFunction.integrable_toComplexMeasure_variation
      (BoundedMeasurableFunction.ofSimpleFunc f) E x y
  have hL1 : hint.toL1 (BoundedMeasurableFunction.ofSimpleFunc f) = hint.toL1 f := rfl
  simp only [ResolutionOfIdentity.scalarIntegral, hL1]
  rw [ComplexMeasure.integral_toL1_eq_setToSimpleFunc (μ := E.toComplexMeasure x y) f hint]
  exact (ResolutionOfIdentity.inner_simpleFuncCalculus_apply E f x y).symm

theorem ResolutionOfIdentity.mapFromScalarKernel_ofSimpleFunc_eq_simpleFuncCalculus
    (E : ResolutionOfIdentity α H) (f : SimpleFunc α ℂ) :
    E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f) = E.simpleFuncCalculus f := by
  symm
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  exact (E.scalarIntegral_ofSimpleFunc f x y).symm

theorem ResolutionOfIdentity.mapFromScalarKernel_const [Nonempty α]
    (E : ResolutionOfIdentity α H) (c : ℂ) :
    E.mapFromScalarKernel (BoundedMeasurableFunction.const α c) =
      c • (1 : H →L[ℂ] H) := by
  calc
    E.mapFromScalarKernel (BoundedMeasurableFunction.const α c)
      = E.simpleFuncCalculus (SimpleFunc.const α c) := by
          simpa [BoundedMeasurableFunction.const] using
            E.mapFromScalarKernel_ofSimpleFunc_eq_simpleFuncCalculus (SimpleFunc.const α c)
    _ = c • (1 : H →L[ℂ] H) := E.simpleFuncCalculus_const (c := c)

theorem ResolutionOfIdentity.mapFromScalarKernel_indicator (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) :
    E.mapFromScalarKernel (BoundedMeasurableFunction.indicator α s hs) = E.eventProjection s := by
  calc
    E.mapFromScalarKernel (BoundedMeasurableFunction.indicator α s hs)
      = E.simpleFuncCalculus
          (SimpleFunc.piecewise s hs (SimpleFunc.const α 1) (SimpleFunc.const α 0)) := by
            simpa [BoundedMeasurableFunction.indicator] using
              E.mapFromScalarKernel_ofSimpleFunc_eq_simpleFuncCalculus
                (SimpleFunc.piecewise s hs (SimpleFunc.const α 1) (SimpleFunc.const α 0))
    _ = E.eventProjection s := E.simpleFuncCalculus_indicator s hs

theorem ResolutionOfIdentity.mapFromScalarKernel_indicator_mul_right
    (E : ResolutionOfIdentity α H) (s : Set α) (hs : MeasurableSet s)
    (f : BoundedMeasurableFunction α ℂ) :
    E.mapFromScalarKernel
        ((BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f) =
      E.mapFromScalarKernel f * E.eventProjection s := by
  symm
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  calc
    ⟪x, (E.mapFromScalarKernel f * E.eventProjection s) y⟫_ℂ
      = ⟪x, E.mapFromScalarKernel f (E.eventProjection s y)⟫_ℂ := by
          rw [mul_apply_eq_comp]
    _ = E.scalarIntegral f x (E.eventProjection s y) := by
          rw [E.inner_mapFromScalarKernel_apply]
    _ = E.scalarIntegral
          ((BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f) x y :=
          E.scalarIntegral_eventProjection_right s hs f x y

theorem ResolutionOfIdentity.mapFromScalarKernel_indicator_mul_left
    (E : ResolutionOfIdentity α H) (s : Set α) (hs : MeasurableSet s)
    (f : BoundedMeasurableFunction α ℂ) :
    E.mapFromScalarKernel
        ((BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f) =
      E.eventProjection s * E.mapFromScalarKernel f := by
  symm
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  calc
    ⟪x, (E.eventProjection s * E.mapFromScalarKernel f) y⟫_ℂ
      = ⟪x, E.eventProjection s (E.mapFromScalarKernel f y)⟫_ℂ := by
          rw [mul_apply_eq_comp]
    _ = ⟪E.eventProjection s x, E.mapFromScalarKernel f y⟫_ℂ := by
          have hproj := E.isStarProjection s hs
          calc
            ⟪x, E.eventProjection s (E.mapFromScalarKernel f y)⟫_ℂ
              = ⟪x, star (E.eventProjection s) (E.mapFromScalarKernel f y)⟫_ℂ := by
                  rw [hproj.isSelfAdjoint.star_eq]
            _ = ⟪E.eventProjection s x, E.mapFromScalarKernel f y⟫_ℂ := by
                  exact ContinuousLinearMap.star_inner_right (E.eventProjection s) x
                    (E.mapFromScalarKernel f y)
    _ = E.scalarIntegral f (E.eventProjection s x) y := by
          rw [E.inner_mapFromScalarKernel_apply]
    _ = E.scalarIntegral
          ((BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f) x y :=
          E.scalarIntegral_eventProjection_left s hs f x y

theorem bmf_finset_sum_apply {ι : Type*}
    (s : Finset ι) (F : ι → BoundedMeasurableFunction α ℂ) (x : α) :
    (((Finset.sum s F : BoundedMeasurableFunction α ℂ) : α → ℂ) x) =
      Finset.sum s (fun i ↦ F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

theorem simpleFunc_indicator_decomp_mul
    (f : SimpleFunc α ℂ) (g : BoundedMeasurableFunction α ℂ) :
    (∑ z ∈ f.range,
        z • ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
          (f.measurableSet_fiber z)) * g)) =
      BoundedMeasurableFunction.ofSimpleFunc f * g := by
  ext x
  have hxmem : f x ∈ f.range := by
    rw [SimpleFunc.mem_range]
    exact ⟨x, rfl⟩
  rw [show (((Finset.sum f.range fun z ↦
      z • ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
        (f.measurableSet_fiber z)) * g) : BoundedMeasurableFunction α ℂ) :
      α → ℂ) x) =
      Finset.sum f.range (fun z ↦
        (((z • ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
          (f.measurableSet_fiber z)) * g) : BoundedMeasurableFunction α ℂ) :
          α → ℂ) x)) by
        exact bmf_finset_sum_apply f.range
          (fun z ↦ z • ((BoundedMeasurableFunction.indicator α
            (f ⁻¹' ({z} : Set ℂ)) (f.measurableSet_fiber z)) * g)) x]
  simp only [BoundedMeasurableFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ z ∈ f.range,
        z * ((((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
          (f.measurableSet_fiber z)) * g : BoundedMeasurableFunction α ℂ) :
          α → ℂ) x)
      = ∑ z ∈ f.range,
          z * ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
            (f.measurableSet_fiber z) x) * g x) := by
              refine Finset.sum_congr rfl ?_
              intro z hz
              simp [BoundedMeasurableFunction.mul_apply]
    _ = ∑ z ∈ f.range, z * (if f x = z then 1 else 0) * g x := by
          refine Finset.sum_congr rfl ?_
          intro z hz
          by_cases hzx : f x = z
          · simp [BoundedMeasurableFunction.indicator, hzx]
          · simp [BoundedMeasurableFunction.indicator, hzx]
    _ = f x * g x := by
          rw [Finset.sum_eq_single (f x)]
          · simp
          · intro z hz hzne
            have hne : ¬ f x = z := by
              intro h
              exact hzne h.symm
            simp [hne]
          · intro hnot
            exact False.elim (hnot hxmem)
    _ = (BoundedMeasurableFunction.ofSimpleFunc f * g) x := by
          simp [BoundedMeasurableFunction.mul_apply]

theorem ResolutionOfIdentity.simpleFuncCalculus_mul_mapFromScalarKernel
    (E : ResolutionOfIdentity α H) (f : SimpleFunc α ℂ)
    (g : BoundedMeasurableFunction α ℂ) :
    E.simpleFuncCalculus f * E.mapFromScalarKernel g =
      E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f * g) := by
  calc
    E.simpleFuncCalculus f * E.mapFromScalarKernel g
      = (∑ z ∈ f.range, z • E (f ⁻¹' ({z} : Set ℂ))) * E.mapFromScalarKernel g := by
          rfl
    _ = ∑ z ∈ f.range, z • (E (f ⁻¹' ({z} : Set ℂ)) * E.mapFromScalarKernel g) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro z hz
          rw [smul_mul_assoc]
    _ = ∑ z ∈ f.range, z • E.mapFromScalarKernel
          ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
            (f.measurableSet_fiber z)) * g) := by
              refine Finset.sum_congr rfl ?_
              intro z hz
              rw [E.mapFromScalarKernel_indicator_mul_left
                (f ⁻¹' ({z} : Set ℂ)) (f.measurableSet_fiber z) g]
    _ = ∑ z ∈ f.range, E.mapFromScalarKernel
          (z • ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
            (f.measurableSet_fiber z)) * g)) := by
              refine Finset.sum_congr rfl ?_
              intro z hz
              rw [E.mapFromScalarKernel_smul]
    _ = E.mapFromScalarKernel
          (∑ z ∈ f.range,
            z • ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
              (f.measurableSet_fiber z)) * g)) := by
                symm
                exact map_sum (E.mapFromScalarKernelLinear)
                  (fun z ↦ z • ((BoundedMeasurableFunction.indicator α
                    (f ⁻¹' ({z} : Set ℂ)) (f.measurableSet_fiber z)) * g)) f.range
    _ = E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f * g) := by
          simp [simpleFunc_indicator_decomp_mul]

theorem ResolutionOfIdentity.mapFromScalarKernel_mul_simpleFuncCalculus
    (E : ResolutionOfIdentity α H) (g : BoundedMeasurableFunction α ℂ)
    (f : SimpleFunc α ℂ) :
    E.mapFromScalarKernel g * E.simpleFuncCalculus f =
      E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f * g) := by
  have hmul :
      E.mapFromScalarKernel g * (∑ z ∈ f.range, z • E (f ⁻¹' ({z} : Set ℂ))) =
        ∑ z ∈ f.range, z • (E.mapFromScalarKernel g * E (f ⁻¹' ({z} : Set ℂ))) := by
    classical
    induction f.range using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp [ha, ih, mul_add]
  calc
    E.mapFromScalarKernel g * E.simpleFuncCalculus f
      = E.mapFromScalarKernel g * (∑ z ∈ f.range, z • E (f ⁻¹' ({z} : Set ℂ))) := by
          rfl
    _ = ∑ z ∈ f.range, z • (E.mapFromScalarKernel g * E (f ⁻¹' ({z} : Set ℂ))) := hmul
    _ = ∑ z ∈ f.range, z • E.mapFromScalarKernel
          ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
            (f.measurableSet_fiber z)) * g) := by
              refine Finset.sum_congr rfl ?_
              intro z hz
              rw [E.mapFromScalarKernel_indicator_mul_right
                (f ⁻¹' ({z} : Set ℂ)) (f.measurableSet_fiber z) g]
    _ = ∑ z ∈ f.range, E.mapFromScalarKernel
          (z • ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
            (f.measurableSet_fiber z)) * g)) := by
              refine Finset.sum_congr rfl ?_
              intro z hz
              rw [E.mapFromScalarKernel_smul]
    _ = E.mapFromScalarKernel
          (∑ z ∈ f.range,
            z • ((BoundedMeasurableFunction.indicator α (f ⁻¹' ({z} : Set ℂ))
              (f.measurableSet_fiber z)) * g)) := by
                symm
                exact map_sum (E.mapFromScalarKernelLinear)
                  (fun z ↦ z • ((BoundedMeasurableFunction.indicator α
                    (f ⁻¹' ({z} : Set ℂ)) (f.measurableSet_fiber z)) * g)) f.range
    _ = E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f * g) := by
          simp [simpleFunc_indicator_decomp_mul]

theorem ResolutionOfIdentity.simpleFuncCalculus_commute_mapFromScalarKernel
    (E : ResolutionOfIdentity α H) (f : SimpleFunc α ℂ)
    (g : BoundedMeasurableFunction α ℂ) :
    Commute (E.simpleFuncCalculus f) (E.mapFromScalarKernel g) := by
  change E.simpleFuncCalculus f * E.mapFromScalarKernel g =
    E.mapFromScalarKernel g * E.simpleFuncCalculus f
  calc
    E.simpleFuncCalculus f * E.mapFromScalarKernel g
      = E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f * g) :=
          E.simpleFuncCalculus_mul_mapFromScalarKernel f g
    _ = E.mapFromScalarKernel g * E.simpleFuncCalculus f := by
          symm
          exact E.mapFromScalarKernel_mul_simpleFuncCalculus g f

theorem ResolutionOfIdentity.scalarIntegral_ofSimpleFunc_mapFromScalarKernel_right
    (E : ResolutionOfIdentity α H) (f : SimpleFunc α ℂ)
    (g : BoundedMeasurableFunction α ℂ) (x y : H) :
    E.scalarIntegral (BoundedMeasurableFunction.ofSimpleFunc f) x (E.mapFromScalarKernel g y) =
      E.scalarIntegral (BoundedMeasurableFunction.ofSimpleFunc f * g) x y := by
  calc
    E.scalarIntegral (BoundedMeasurableFunction.ofSimpleFunc f) x (E.mapFromScalarKernel g y)
      = inner ℂ x (E.simpleFuncCalculus f (E.mapFromScalarKernel g y)) := by
          rw [E.scalarIntegral_ofSimpleFunc]
    _ = inner ℂ x (E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f * g) y) := by
          have happly :=
            congrArg (fun A : H →L[ℂ] H => A y)
              (E.simpleFuncCalculus_mul_mapFromScalarKernel f g)
          simpa [mul_apply_eq_comp] using congrArg (fun v : H => inner ℂ x v) happly
    _ = E.scalarIntegral (BoundedMeasurableFunction.ofSimpleFunc f * g) x y := by
          rw [E.inner_mapFromScalarKernel_apply]

theorem approxOn_bmf_norm_le_two
    (f : BoundedMeasurableFunction α ℂ) (n : ℕ) (t : α) :
    ‖(MeasureTheory.SimpleFunc.approxOn f f.measurable
        (Set.range f ∪ {0}) 0 (by simp) n) t‖ ≤
      2 * ‖(f t : ℂ)‖ := by
  let sf : MeasureTheory.SimpleFunc α ℂ :=
    MeasureTheory.SimpleFunc.approxOn f f.measurable
      (Set.range f ∪ {0}) 0 (by simp) n
  have hedist := MeasureTheory.SimpleFunc.edist_approxOn_le f.measurable
    (s := Set.range f ∪ {0}) (y₀ := (0 : ℂ)) (h₀ := by simp) t n
  have hedist' : ENNReal.ofReal (dist (sf t) (f t)) ≤ ‖f t‖ₑ := by
    simpa [sf, edist_dist, dist_eq_norm] using hedist
  have hdist : dist (sf t) (f t) ≤ dist (0 : ℂ) (f t) := by
    refine (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp ?_
    simpa [dist_eq_norm] using hedist'
  have htriangle : ‖sf t‖ ≤ ‖sf t - f t‖ + ‖f t‖ := by
    calc
      ‖sf t‖ = ‖(sf t - f t) + f t‖ := by abel_nf
      _ ≤ ‖sf t - f t‖ + ‖f t‖ := norm_add_le _ _
  calc
    ‖sf t‖ ≤ ‖sf t - f t‖ + ‖f t‖ := htriangle
    _ ≤ dist (sf t) (f t) + ‖f t‖ := by simp [dist_eq_norm]
    _ ≤ dist (0 : ℂ) (f t) + ‖f t‖ := by gcongr
    _ = 2 * ‖f t‖ := by simp [dist_eq_norm, two_mul]

/-- Transport the scalar integral across a right action by the bounded functional calculus. -/
theorem ResolutionOfIdentity.scalarIntegral_mapFromScalarKernel_right
    (E : ResolutionOfIdentity α H) (f g : BoundedMeasurableFunction α ℂ)
    (x y : H) :
    E.scalarIntegral f x (E.mapFromScalarKernel g y) =
      E.scalarIntegral (f * g) x y := by
  let μ : ComplexMeasure α := E.toComplexMeasure x y
  let ν : ComplexMeasure α := E.toComplexMeasure x (E.mapFromScalarKernel g y)
  let sf : ℕ → MeasureTheory.SimpleFunc α ℂ := fun n ↦
    MeasureTheory.SimpleFunc.approxOn f f.measurable
      (Set.range f ∪ {0}) 0 (by simp) n
  obtain ⟨Cf, hCf⟩ := f.isBounded_range.exists_norm_le
  let Bf : ℝ := 2 * max Cf 0
  have hνconst : Integrable (fun _ : α ↦ Bf) ν.variation := by
    exact integrable_const Bf
  have hleftFsMeas : ∀ n, AEStronglyMeasurable (sf n) ν.variation := by
    intro n
    exact (sf n).measurable.aestronglyMeasurable
  have hleftFsBound : ∀ n, ∀ᵐ t ∂ν.variation, ‖sf n t‖ ≤ Bf := by
    intro n
    exact Filter.Eventually.of_forall fun t ↦ by
      calc
        ‖sf n t‖ ≤ 2 * ‖(f t : ℂ)‖ := approxOn_bmf_norm_le_two f n t
        _ ≤ 2 * max Cf 0 := by
              gcongr
              exact (hCf _ (Set.mem_range_self t)).trans (le_max_left _ _)
        _ = Bf := by rfl
  have hleftTargetBound : ∀ᵐ t ∂ν.variation, ‖f t‖ ≤ Bf := by
    exact Filter.Eventually.of_forall fun t ↦ by
      have hle : ‖(f t : ℂ)‖ ≤ max Cf 0 :=
        (hCf _ (Set.mem_range_self t)).trans (le_max_left _ _)
      have hnn : 0 ≤ max Cf 0 := le_max_right _ _
      nlinarith
  have hleftLim :
      ∀ᵐ t ∂ν.variation, Filter.Tendsto (fun n ↦ sf n t) Filter.atTop (nhds (f t)) := by
    exact Filter.Eventually.of_forall fun t ↦
      MeasureTheory.SimpleFunc.tendsto_approxOn f.measurable
        (s := Set.range f ∪ {0}) (y₀ := (0 : ℂ)) (h₀ := by simp)
        (x := t) (subset_closure (by exact Or.inl ⟨t, rfl⟩))
  obtain ⟨Cg, hCg⟩ := g.isBounded_range.exists_norm_le
  let Bfg : ℝ := Bf * max Cg 0
  have hμconst : Integrable (fun _ : α ↦ Bfg) μ.variation := by
    exact integrable_const Bfg
  have hrightFsMeas :
      ∀ n, AEStronglyMeasurable (fun t ↦ sf n t * g t) μ.variation := by
    intro n
    exact ((sf n).measurable.mul g.measurable).aestronglyMeasurable
  have hrightFsBound :
      ∀ n, ∀ᵐ t ∂μ.variation, ‖sf n t * g t‖ ≤ Bfg := by
    intro n
    exact Filter.Eventually.of_forall fun t ↦ by
      calc
        ‖sf n t * g t‖ ≤ ‖sf n t‖ * ‖g t‖ := by simp
        _ ≤ (2 * ‖(f t : ℂ)‖) * ‖g t‖ := by
              gcongr
              exact approxOn_bmf_norm_le_two f n t
        _ ≤ (2 * max Cf 0) * max Cg 0 := by
              gcongr
              · exact (hCf _ (Set.mem_range_self t)).trans (le_max_left _ _)
              · exact (hCg _ (Set.mem_range_self t)).trans (le_max_left _ _)
        _ = Bfg := by rfl
  have hrightTargetBound : ∀ᵐ t ∂μ.variation, ‖f t * g t‖ ≤ Bfg := by
    exact Filter.Eventually.of_forall fun t ↦ by
      have hle :
          ‖(f t : ℂ) * g t‖ ≤ max Cf 0 * max Cg 0 := by
        calc
          ‖(f t : ℂ) * g t‖ ≤ ‖f t‖ * ‖g t‖ := by simp
          _ ≤ max Cf 0 * max Cg 0 := by
                gcongr
                · exact (hCf _ (Set.mem_range_self t)).trans (le_max_left _ _)
                · exact (hCg _ (Set.mem_range_self t)).trans (le_max_left _ _)
      have hnnf : 0 ≤ max Cf 0 := le_max_right _ _
      have hnng : 0 ≤ max Cg 0 := le_max_right _ _
      have hnn : 0 ≤ max Cf 0 * max Cg 0 := mul_nonneg hnnf hnng
      rw [show Bfg = 2 * (max Cf 0 * max Cg 0) by ring]
      nlinarith
  have hrightLim :
      ∀ᵐ t ∂μ.variation, Filter.Tendsto (fun n ↦ sf n t * g t) Filter.atTop (nhds ((f * g) t)) := by
    exact Filter.Eventually.of_forall fun t ↦ by
      have htend :=
        MeasureTheory.SimpleFunc.tendsto_approxOn f.measurable
          (s := Set.range f ∪ {0}) (y₀ := (0 : ℂ)) (h₀ := by simp)
          (x := t) (subset_closure (by exact Or.inl ⟨t, rfl⟩))
      simpa [sf, BoundedMeasurableFunction.mul_apply] using htend.mul_const (g t)
  have hleft :
      Filter.Tendsto
        (fun n ↦ ν.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : α → ℂ))
            (hνconst.mono' (hleftFsMeas n) (hleftFsBound n))))
        Filter.atTop
        (nhds (ν.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f)
            (hνconst.mono' f.measurable.aestronglyMeasurable hleftTargetBound)))) := by
    exact MeasureTheory.ComplexMeasure.tendsto_integral_of_dominated_convergence ν
      (fun _ ↦ Bf) hleftFsMeas f.measurable.aestronglyMeasurable
      hνconst hleftFsBound hleftTargetBound hleftLim
  have hrightBase :
      Filter.Tendsto
        (fun n ↦ μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := fun t ↦ sf n t * g t)
            (hμconst.mono' (hrightFsMeas n) (hrightFsBound n))))
        Filter.atTop
        (nhds (μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (f * g : α → ℂ))
            (hμconst.mono' (f * g).measurable.aestronglyMeasurable hrightTargetBound)))) := by
    exact MeasureTheory.ComplexMeasure.tendsto_integral_of_dominated_convergence μ
      (fun _ ↦ Bfg) hrightFsMeas (f * g).measurable.aestronglyMeasurable
      hμconst hrightFsBound hrightTargetBound hrightLim
  have hseq :
      ∀ n,
        ν.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : α → ℂ))
              (hνconst.mono' (hleftFsMeas n) (hleftFsBound n))) =
          μ.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := fun t ↦ sf n t * g t)
              (hμconst.mono' (hrightFsMeas n) (hrightFsBound n))) := by
    intro n
    let fn : BoundedMeasurableFunction α ℂ := BoundedMeasurableFunction.ofSimpleFunc (sf n)
    have hνint :
        ν.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : α → ℂ))
              (hνconst.mono' (hleftFsMeas n) (hleftFsBound n))) =
          E.scalarIntegral fn x (E.mapFromScalarKernel g y) := by
      have hproof :
          hνconst.mono' (hleftFsMeas n) (hleftFsBound n) =
            BoundedMeasurableFunction.integrable_toComplexMeasure_variation
              fn E x (E.mapFromScalarKernel g y) := by
        apply Subsingleton.elim
      symm
      exact
        E.scalarIntegral_eq_integral_of_measure_eq fn (x := x)
          (y := E.mapFromScalarKernel g y) (hμ := rfl)
          (BoundedMeasurableFunction.integrable_toComplexMeasure_variation
            fn E x (E.mapFromScalarKernel g y))
    have hμint :
        μ.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := fun t ↦ sf n t * g t)
              (hμconst.mono' (hrightFsMeas n) (hrightFsBound n))) =
          E.scalarIntegral (fn * g) x y := by
      have hproof :
          hμconst.mono' (hrightFsMeas n) (hrightFsBound n) =
            BoundedMeasurableFunction.integrable_toComplexMeasure_variation
              (fn * g) E x y := by
        apply Subsingleton.elim
      symm
      simpa [μ, fn, hproof, Pi.mul_def] using
        E.scalarIntegral_eq_integral_of_measure_eq (fn * g)
          (x := x) (y := y) (hμ := rfl)
          (BoundedMeasurableFunction.integrable_toComplexMeasure_variation
            (fn * g) E x y)
    calc
      ν.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : α → ℂ))
            (hνconst.mono' (hleftFsMeas n) (hleftFsBound n)))
        = E.scalarIntegral fn x (E.mapFromScalarKernel g y) := hνint
      _ = E.scalarIntegral (fn * g) x y :=
            E.scalarIntegral_ofSimpleFunc_mapFromScalarKernel_right (sf n) g x y
      _ = μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := fun t ↦ sf n t * g t)
            (hμconst.mono' (hrightFsMeas n) (hrightFsBound n))) := by
              symm
              exact hμint
  have hright :
      Filter.Tendsto
        (fun n ↦ ν.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : α → ℂ))
            (hνconst.mono' (hleftFsMeas n) (hleftFsBound n))))
        Filter.atTop
        (nhds (μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (f * g : α → ℂ))
            (hμconst.mono' (f * g).measurable.aestronglyMeasurable hrightTargetBound)))) := by
    exact Filter.Tendsto.congr (fun n ↦ (hseq n).symm) hrightBase
  have htargetLeft :
      ν.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f)
            (hνconst.mono' f.measurable.aestronglyMeasurable hleftTargetBound)) =
        E.scalarIntegral f x (E.mapFromScalarKernel g y) := by
    have hproof :
        hνconst.mono' f.measurable.aestronglyMeasurable hleftTargetBound =
          BoundedMeasurableFunction.integrable_toComplexMeasure_variation
            f E x (E.mapFromScalarKernel g y) := by
      apply Subsingleton.elim
    symm
    exact
      E.scalarIntegral_eq_integral_of_measure_eq f (x := x)
        (y := E.mapFromScalarKernel g y) (hμ := rfl)
        (BoundedMeasurableFunction.integrable_toComplexMeasure_variation
          f E x (E.mapFromScalarKernel g y))
  have htargetRight :
      μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (f * g : α → ℂ))
            (hμconst.mono' (f * g).measurable.aestronglyMeasurable hrightTargetBound)) =
        E.scalarIntegral (f * g) x y := by
    have hproof :
        hμconst.mono' (f * g).measurable.aestronglyMeasurable hrightTargetBound =
          BoundedMeasurableFunction.integrable_toComplexMeasure_variation
            (f * g) E x y := by
      apply Subsingleton.elim
    symm
    simpa [μ, hproof] using
      E.scalarIntegral_eq_integral_of_measure_eq (f * g)
        (x := x) (y := y) (hμ := rfl)
        (BoundedMeasurableFunction.integrable_toComplexMeasure_variation
          (f * g) E x y)
  exact tendsto_nhds_unique
    (hleft.trans (by simp [htargetLeft]))
    (hright.trans (by simp [htargetRight]))

/-- The bounded functional calculus attached to a resolution of the identity is multiplicative. -/
theorem ResolutionOfIdentity.mapFromScalarKernel_mul
    (E : ResolutionOfIdentity α H) (f g : BoundedMeasurableFunction α ℂ) :
    E.mapFromScalarKernel f * E.mapFromScalarKernel g =
      E.mapFromScalarKernel (f * g) := by
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  calc
    ⟪x, (E.mapFromScalarKernel f * E.mapFromScalarKernel g) y⟫_ℂ
      = ⟪x, E.mapFromScalarKernel f (E.mapFromScalarKernel g y)⟫_ℂ := by
          rw [mul_apply_eq_comp]
    _ = E.scalarIntegral f x (E.mapFromScalarKernel g y) := by
          rw [E.inner_mapFromScalarKernel_apply]
    _ = E.scalarIntegral (f * g) x y :=
          E.scalarIntegral_mapFromScalarKernel_right f g x y

theorem ResolutionOfIdentity.mapFromScalarKernel_commute
    (E : ResolutionOfIdentity α H) (f g : BoundedMeasurableFunction α ℂ) :
    Commute (E.mapFromScalarKernel f) (E.mapFromScalarKernel g) := by
  change E.mapFromScalarKernel f * E.mapFromScalarKernel g =
    E.mapFromScalarKernel g * E.mapFromScalarKernel f
  calc
    E.mapFromScalarKernel f * E.mapFromScalarKernel g =
        E.mapFromScalarKernel (f * g) :=
          E.mapFromScalarKernel_mul f g
    _ = E.mapFromScalarKernel (g * f) := by simp [mul_comm]
    _ = E.mapFromScalarKernel g * E.mapFromScalarKernel f := by
          symm
          exact E.mapFromScalarKernel_mul g f

theorem ResolutionOfIdentity.eventProjection_commute_mapFromScalarKernel
    (E : ResolutionOfIdentity α H) (s : Set α) (hs : MeasurableSet s)
    (f : BoundedMeasurableFunction α ℂ) :
    Commute (E.eventProjection s) (E.mapFromScalarKernel f) := by
  change E.eventProjection s * E.mapFromScalarKernel f =
    E.mapFromScalarKernel f * E.eventProjection s
  calc
    E.eventProjection s * E.mapFromScalarKernel f
      = E.mapFromScalarKernel
          ((BoundedMeasurableFunction.indicator α s hs : BoundedMeasurableFunction α ℂ) * f) := by
            symm
            exact E.mapFromScalarKernel_indicator_mul_left s hs f
    _ = E.mapFromScalarKernel f * E.eventProjection s :=
      E.mapFromScalarKernel_indicator_mul_right s hs f

theorem ResolutionOfIdentity.mapFromScalarKernel_ofSimpleFunc_eq_simpleFuncCalculusFromKernel
    (E : ResolutionOfIdentity α H) (f : SimpleFunc α ℂ) :
    E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f) =
      E.simpleFuncCalculusFromKernel f := by
  calc
    E.mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f) = E.simpleFuncCalculus f :=
      E.mapFromScalarKernel_ofSimpleFunc_eq_simpleFuncCalculus f
    _ = E.simpleFuncCalculusFromKernel f :=
      (E.simpleFuncCalculusFromKernel_eq_simpleFuncCalculus f).symm

theorem ResolutionOfIdentity.simpleFuncCalculus_star (E : ResolutionOfIdentity α H)
    (f : SimpleFunc α ℂ) :
    star (E.simpleFuncCalculus f) = E.simpleFuncCalculus (star f) := by
  classical
  rw [ResolutionOfIdentity.simpleFuncCalculus, ResolutionOfIdentity.simpleFuncCalculus]
  calc
    star (∑ z ∈ f.range, z • E (f ⁻¹' ({z} : Set ℂ)))
      = ∑ z ∈ f.range, star z • E (f ⁻¹' ({z} : Set ℂ)) := by
          rw [star_sum]
          refine Finset.sum_congr rfl ?_
          intro z hz
          rw [star_smul]
          simpa using congrArg (fun T : H →L[ℂ] H => star z • T)
            ((E.selfAdjoint (f ⁻¹' ({z} : Set ℂ)) (f.measurableSet_fiber z)).star_eq)
    _ = ∑ w ∈ (star f).range, w • E ((star f) ⁻¹' ({w} : Set ℂ)) := by
          refine Finset.sum_bij (fun z _ ↦ star z) ?_ ?_ ?_ ?_
          · intro z hz
            rw [SimpleFunc.mem_range] at hz ⊢
            rcases hz with ⟨x, rfl⟩
            exact ⟨x, by simp⟩
          · intro z₁ _ z₂ _ hz
            exact star_injective hz
          · intro w hw
            rw [SimpleFunc.mem_range] at hw
            rcases hw with ⟨x, hx⟩
            refine ⟨f x, ?_, ?_⟩
            · rw [SimpleFunc.mem_range]
              exact ⟨x, rfl⟩
            · simpa using hx
          · intro z hz
            have hpre : (star f) ⁻¹' ({star z} : Set ℂ) = f ⁻¹' ({z} : Set ℂ) := by
              ext x
              constructor
              · intro hx
                exact star_injective (by simpa using hx)
              · intro hx
                simpa using congrArg star hx
            rw [hpre]

theorem ResolutionOfIdentity.scalarIntegral_star_ofSimpleFunc
    (E : ResolutionOfIdentity α H) (f : SimpleFunc α ℂ) (x y : H) :
    star (E.scalarIntegral (BoundedMeasurableFunction.ofSimpleFunc f) x y) =
      E.scalarIntegral (star (BoundedMeasurableFunction.ofSimpleFunc f)) y x := by
  have hsimple :
      E.scalarIntegral (BoundedMeasurableFunction.ofSimpleFunc f) x y =
        ⟪x, E.simpleFuncCalculus f y⟫_ℂ := by
    exact E.scalarIntegral_ofSimpleFunc f x y
  have hsimpleStar :
      E.scalarIntegral (star (BoundedMeasurableFunction.ofSimpleFunc f)) y x =
        ⟪y, E.simpleFuncCalculus (star f) x⟫_ℂ := by
    rw [BoundedMeasurableFunction.star_ofSimpleFunc]
    exact E.scalarIntegral_ofSimpleFunc (star f) y x
  calc
    star (E.scalarIntegral (BoundedMeasurableFunction.ofSimpleFunc f) x y)
      = star ⟪x, E.simpleFuncCalculus f y⟫_ℂ := by
          rw [hsimple]
    _ = ⟪E.simpleFuncCalculus f y, x⟫_ℂ := inner_conj_symm _ _
    _ = ⟪y, star (E.simpleFuncCalculus f) x⟫_ℂ := by
          exact (ContinuousLinearMap.star_inner_right (E.simpleFuncCalculus f) y x).symm
    _ = ⟪y, E.simpleFuncCalculus (star f) x⟫_ℂ := by
          rw [E.simpleFuncCalculus_star]
    _ = E.scalarIntegral (star (BoundedMeasurableFunction.ofSimpleFunc f)) y x := by
          rw [hsimpleStar]

/-- Dominated convergence for the scalar integral.

If a sequence of bounded measurable functions is uniformly bounded by a constant and converges
pointwise almost everywhere with respect to the variation of `⟪x, E · y⟫`, then its scalar
integrals converge to that of the limit. -/
theorem ResolutionOfIdentity.tendsto_scalarIntegral_of_dominated
    (E : ResolutionOfIdentity α H) (x y : H)
    (F : ℕ → BoundedMeasurableFunction α ℂ) (g : BoundedMeasurableFunction α ℂ) (B : ℝ)
    (hFb : ∀ n, ∀ᵐ t ∂(E.toComplexMeasure x y).variation, ‖F n t‖ ≤ B)
    (hgb : ∀ᵐ t ∂(E.toComplexMeasure x y).variation, ‖g t‖ ≤ B)
    (hlim : ∀ᵐ t ∂(E.toComplexMeasure x y).variation,
      Filter.Tendsto (fun n ↦ F n t) Filter.atTop (nhds (g t))) :
    Filter.Tendsto (fun n ↦ E.scalarIntegral (F n) x y) Filter.atTop
      (nhds (E.scalarIntegral g x y)) := by
  have hconst : Integrable (fun _ : α ↦ B) (E.toComplexMeasure x y).variation :=
    integrable_const B
  have h := MeasureTheory.ComplexMeasure.tendsto_integral_of_dominated_convergence
    (E.toComplexMeasure x y) (fun _ ↦ B)
    (fun n ↦ (F n).measurable.aestronglyMeasurable)
    g.measurable.aestronglyMeasurable hconst hFb hgb hlim
  have hF : ∀ n, E.scalarIntegral (F n) x y
      = (E.toComplexMeasure x y).integral
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (F n : α → ℂ))
          (hconst.mono' (F n).measurable.aestronglyMeasurable (hFb n))) :=
    fun n => E.scalarIntegral_eq_integral_of_measure_eq (F n) (hμ := rfl) _
  have hg : E.scalarIntegral g x y
      = (E.toComplexMeasure x y).integral
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (g : α → ℂ))
          (hconst.mono' g.measurable.aestronglyMeasurable hgb)) :=
    E.scalarIntegral_eq_integral_of_measure_eq g (hμ := rfl) _
  simpa only [hF, hg] using h

/-- Conjugation transports the scalar integral, exchanging the two vectors.

Both sides are limits along the simple-function approximation of `f`, where the identity is
`ResolutionOfIdentity.scalarIntegral_star_ofSimpleFunc`. -/
theorem ResolutionOfIdentity.scalarIntegral_star
    (E : ResolutionOfIdentity α H) (f : BoundedMeasurableFunction α ℂ) (x y : H) :
    star (E.scalarIntegral f x y) = E.scalarIntegral (star f) y x := by
  classical
  obtain ⟨Cf, hCf⟩ := f.isBounded_range.exists_norm_le
  set B : ℝ := 2 * max Cf 0 with hB
  set sf : ℕ → BoundedMeasurableFunction α ℂ := fun n ↦
    BoundedMeasurableFunction.ofSimpleFunc
      (MeasureTheory.SimpleFunc.approxOn f f.measurable (Set.range f ∪ {0}) 0 (by simp) n) with hsf
  have hsfb : ∀ (n : ℕ) (t : α), ‖sf n t‖ ≤ B := fun n t => by
    calc ‖sf n t‖ ≤ 2 * ‖(f t : ℂ)‖ := approxOn_bmf_norm_le_two f n t
      _ ≤ B := by
          rw [hB]; gcongr; exact (hCf _ (Set.mem_range_self t)).trans (le_max_left _ _)
  have hfb : ∀ t : α, ‖f t‖ ≤ B := fun t => by
    have hle : ‖(f t : ℂ)‖ ≤ max Cf 0 :=
      (hCf _ (Set.mem_range_self t)).trans (le_max_left _ _)
    have hnn : 0 ≤ max Cf 0 := le_max_right _ _
    rw [hB]; nlinarith
  have hsflim : ∀ t : α, Filter.Tendsto (fun n ↦ sf n t) Filter.atTop (nhds (f t)) := fun t =>
    MeasureTheory.SimpleFunc.tendsto_approxOn f.measurable
      (s := Set.range f ∪ {0}) (y₀ := (0 : ℂ)) (h₀ := by simp)
      (x := t) (subset_closure (by exact Or.inl ⟨t, rfl⟩))
  have hleft := E.tendsto_scalarIntegral_of_dominated x y sf f B
    (fun n => Filter.Eventually.of_forall (hsfb n))
    (Filter.Eventually.of_forall hfb)
    (Filter.Eventually.of_forall hsflim)
  have hright := E.tendsto_scalarIntegral_of_dominated y x (fun n ↦ star (sf n)) (star f) B
    (fun n => Filter.Eventually.of_forall fun t => by
      simpa [BoundedMeasurableFunction.star_apply] using hsfb n t)
    (Filter.Eventually.of_forall fun t => by
      simpa [BoundedMeasurableFunction.star_apply] using hfb t)
    (Filter.Eventually.of_forall fun t => by
      simpa [BoundedMeasurableFunction.star_apply, Function.comp_def] using
        (continuous_star.tendsto (f t)).comp (hsflim t))
  refine tendsto_nhds_unique ((Filter.Tendsto.star hleft).congr fun n => ?_) hright
  exact E.scalarIntegral_star_ofSimpleFunc _ x y

theorem ResolutionOfIdentity.mapFromScalarKernel_star
    (E : ResolutionOfIdentity α H) (f : BoundedMeasurableFunction α ℂ) :
    star (E.mapFromScalarKernel f) = E.mapFromScalarKernel (star f) := by
  apply E.mapFromScalarKernel_eq_of_forall_inner_eq_scalarIntegral
  intro x y
  calc
    ⟪x, star (E.mapFromScalarKernel f) y⟫_ℂ = ⟪E.mapFromScalarKernel f x, y⟫_ℂ := by
      exact ContinuousLinearMap.star_inner_right (E.mapFromScalarKernel f) x y
    _ = star ⟪y, E.mapFromScalarKernel f x⟫_ℂ := by
          simp [inner_conj_symm]
    _ = star (E.scalarIntegral f y x) := by
          rw [E.inner_mapFromScalarKernel_apply]
    _ = E.scalarIntegral (star f) x y := by
          simpa using E.scalarIntegral_star f y x

theorem ResolutionOfIdentity.integral_toComplexMeasure_self_eq
    (E : ResolutionOfIdentity α H) (x : H) {f : α → ℂ}
    (hf : MeasureTheory.Integrable f
      (MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x))) :
    (E.toComplexMeasure x x).integral (hf.toL1 f) =
      ∫ a, f a ∂(MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x)) := by
  let μ : MeasureTheory.Measure α := MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x)
  let ν : MeasureTheory.ComplexMeasure α := E.toComplexMeasure x x
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hTν := MeasureTheory.dominatedFinMeasAdditive_weightedVectorSMul B ν
  have hcomp :
      ∀ s, MeasurableSet s → μ s < ⊤ →
        MeasureTheory.weightedVectorSMul B ν s =
          (ContinuousLinearMap.id ℝ ℂ).comp (MeasureTheory.weightedSMul μ s) := by
    intro s hs hsfin
    ext z
    rw [MeasureTheory.weightedVectorSMul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, MeasureTheory.weightedSMul_apply]
    have hμs : (μ s).toReal = ‖E s x‖ ^ 2 := by
      rw [show μ s = MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x) s by rfl,
        E.toComplexMeasure_self_variation_apply x s hs, ENNReal.toReal_ofReal (sq_nonneg _)]
    have hμreal : μ.real s = ‖E s x‖ ^ 2 := by
      simpa [MeasureTheory.Measure.real] using hμs
    rw [show ν s = E.toComplexMeasure x x s by rfl, E.toComplexMeasure_self_apply]
    simp only [Complex.ofReal_pow, ContinuousLinearMap.mul_apply', hμreal,
      Complex.real_smul, B]
    rw [mul_comm]
  calc
    ν.integral (hf.toL1 f)
      = MeasureTheory.setToFun μ (MeasureTheory.weightedVectorSMul B ν) hTν f := by
          exact MeasureTheory.ComplexMeasure.integral_eq_setToFun ν f hf
    _ = (ContinuousLinearMap.id ℝ ℂ)
          (MeasureTheory.setToFun μ (MeasureTheory.weightedSMul μ)
            (MeasureTheory.dominatedFinMeasAdditive_weightedSMul μ) f) := by
            exact MeasureTheory.L1.setToFun_comp_left'
              (MeasureTheory.dominatedFinMeasAdditive_weightedSMul μ)
              hTν (ContinuousLinearMap.id ℝ ℂ) hcomp f
    _ = MeasureTheory.setToFun μ (MeasureTheory.weightedSMul μ)
          (MeasureTheory.dominatedFinMeasAdditive_weightedSMul μ) f := by
            simp
    _ = ∫ a, f a ∂μ := by
          symm
          exact MeasureTheory.integral_eq_setToFun (μ := μ) (f := f)

theorem ResolutionOfIdentity.scalarIntegral_star_mul_self_eq_integral
    (E : ResolutionOfIdentity α H) (f : BoundedMeasurableFunction α ℂ) (x : H) :
    E.scalarIntegral (star f * f) x x =
      Complex.ofReal
        (∫ t, ‖f t‖ ^ 2 ∂(MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x))) := by
  let μ : MeasureTheory.ComplexMeasure α := E.toComplexMeasure x x
  have hInt :
      MeasureTheory.Integrable (fun t ↦ star (f t) * f t) μ.variation :=
    BoundedMeasurableFunction.integrable_toComplexMeasure_variation (star f * f) E x x
  calc
    E.scalarIntegral (star f * f) x x = μ.integral (hInt.toL1 (fun t ↦ star (f t) * f t)) := by
      exact E.scalarIntegral_eq_integral_of_measure_eq (star f * f)
        (x := x) (y := x) (hμ := rfl) hInt
    _ = ∫ t, (fun t ↦ star (f t) * f t) t ∂μ.variation := by
          simpa [μ] using E.integral_toComplexMeasure_self_eq x hInt
    _ = ∫ t, Complex.ofReal (‖f t‖ ^ 2) ∂μ.variation := by
          refine integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro t
          calc
            star (f t) * f t = f t * star (f t) := by rw [mul_comm]
            _ = Complex.ofReal (Complex.normSq (f t)) := by
                  simpa using (Complex.mul_conj (f t))
            _ = Complex.ofReal (‖f t‖ ^ 2) := by rw [Complex.normSq_eq_norm_sq]
    _ = Complex.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ.variation) := integral_complex_ofReal

theorem ResolutionOfIdentity.mapFromScalarKernel_apply_norm_sq_eq_integral
    (E : ResolutionOfIdentity α H) (f : BoundedMeasurableFunction α ℂ) (x : H) :
    ‖E.mapFromScalarKernel f x‖ ^ 2 =
      ∫ t, ‖f t‖ ^ 2 ∂(MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x)) := by
  apply Complex.ofReal_injective
  calc
    Complex.ofReal (‖E.mapFromScalarKernel f x‖ ^ 2)
      = ⟪E.mapFromScalarKernel f x, E.mapFromScalarKernel f x⟫_ℂ := by
          exact_mod_cast (inner_self_eq_norm_sq_to_K (E.mapFromScalarKernel f x)).symm
    _ = ⟪x, star (E.mapFromScalarKernel f) (E.mapFromScalarKernel f x)⟫_ℂ := by
          exact (ContinuousLinearMap.star_inner_right (E.mapFromScalarKernel f) x
            (E.mapFromScalarKernel f x)).symm
    _ = ⟪x, ((E.mapFromScalarKernel (star f)) * E.mapFromScalarKernel f) x⟫_ℂ := by
          rw [E.mapFromScalarKernel_star, mul_apply_eq_comp]
    _ = ⟪x, E.mapFromScalarKernel (star f * f) x⟫_ℂ := by
          rw [E.mapFromScalarKernel_mul]
    _ = E.scalarIntegral (star f * f) x x := by
          rw [E.inner_mapFromScalarKernel_apply]
    _ = Complex.ofReal
          (∫ t, ‖f t‖ ^ 2 ∂(MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x))) := by
            exact E.scalarIntegral_star_mul_self_eq_integral f x

theorem ResolutionOfIdentity.mapFromScalarKernel_map
    {β : Type*} [MeasurableSpace β] [TopologicalSpace β] [SecondCountableTopology β]
    [OpensMeasurableSpace β] (E : ResolutionOfIdentity α H)
    (g : α → β) (hg : Measurable g) (f : BoundedMeasurableFunction β ℂ) :
    (E.map g hg).mapFromScalarKernel f =
      E.mapFromScalarKernel (f.compMeasurable g hg) := by
  apply ContinuousLinearMap.ext_inner
  intro x y
  calc
    ⟪x, (E.map g hg).mapFromScalarKernel f y⟫_ℂ
      = (E.map g hg).scalarIntegral f x y :=
          (E.map g hg).inner_mapFromScalarKernel_apply f x y
    _ = E.scalarIntegral (f.compMeasurable g hg) x y := E.scalarIntegral_map g hg f x y
    _ = ⟪x, E.mapFromScalarKernel (f.compMeasurable g hg) y⟫_ℂ := by
          symm
          exact E.inner_mapFromScalarKernel_apply (f.compMeasurable g hg) x y

theorem ResolutionOfIdentity.mapFromScalarKernel_ofSimpleFunc_map
    {β : Type*} [MeasurableSpace β] [TopologicalSpace β] [SecondCountableTopology β]
    [OpensMeasurableSpace β] (E : ResolutionOfIdentity α H)
    (g : α → β) (hg : Measurable g) (f : SimpleFunc β ℂ) :
    (E.map g hg).mapFromScalarKernel (BoundedMeasurableFunction.ofSimpleFunc f) =
      E.mapFromScalarKernel
        (BoundedMeasurableFunction.ofSimpleFunc (f.comp g hg)) := by
  have hcomp :
      (BoundedMeasurableFunction.ofSimpleFunc f).compMeasurable g hg =
        BoundedMeasurableFunction.ofSimpleFunc (f.comp g hg) := by
    ext x
    rfl
  simpa [hcomp] using E.mapFromScalarKernel_map g hg (BoundedMeasurableFunction.ofSimpleFunc f)

end BoundedMeasurableCalculus

end MeasureTheory
