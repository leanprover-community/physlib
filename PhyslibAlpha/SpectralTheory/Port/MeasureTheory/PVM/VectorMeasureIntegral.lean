/-
Copyright (c) 2025 Yoh Tanimoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoh Tanimoto, Matteo Cipollina, Krystian Nowakowski
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.SetToL1.ChangeMeasure
public import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.SetToL1.Function
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs

/-!
# Vector-Measure Integral Helpers

Auxiliary lemmas for integrating against vector measures via `setToL1`. It
contains variation estimates, compatibility results for `setToSimpleFunc`, `setToL1` and
`setToFun` and the resulting complex-valued integration interface on `L¹`. That interface is
Mathlib's pairing integral `∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]` evaluated on `L¹`
representatives (`MeasureTheory.ComplexMeasure.integral_toL1_eq_integral`), so statements may be
made with the total `∫ᵛ` and proved with this file.

## Main definitions

- `weightedVectorSMul`
- `VectorMeasureWithPairing`
- `VectorMeasureWithPairing.integral`
- `MeasureTheory.ComplexMeasure.integral`

## Main statements

- `MeasureTheory.ComplexMeasure.integral_toL1_eq_integral`: the `L¹` integral is Mathlib's
  `MeasureTheory.VectorMeasure.integral` for the multiplication pairing.

## References

This file is adapted from the `SpectralThm` development of Oliver Butterley and Yoh Tanimoto.

## Pin `v4.34.1`

`scalarSMulCLM`, `VectorMeasure.withPairing` and `VectorMeasure.integral` (real `L¹` functions
against a vector measure) are dropped. They had no consumer and the last clashes with Mathlib's
`MeasureTheory.VectorMeasure.integral` at this pin, which supersedes it.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/MeasureTheory/PVM/VectorMeasureIntegral.lean`, with the author's permission.
-/

@[expose] public noncomputable section
open scoped ENNReal
open ContinuousLinearMap

namespace MeasureTheory

namespace VectorMeasure

variable {α V : Type*} [MeasurableSpace α]
variable [NormedAddCommGroup V]

theorem variation_smul_le {𝕜 : Type*} [NormedSpace ℝ V] [RCLike 𝕜] [NormedSpace 𝕜 V]
    [T2Space V] (c : 𝕜) (μ : VectorMeasure α V) :
    (c • μ).variation ≤ ENNReal.ofReal ‖c‖ • μ.variation := by
  refine Measure.le_iff.2 ?_
  intro s hs
  rw [VectorMeasure.variation, MeasureTheory.preVariation,
    VectorMeasure.ennrealToMeasure_apply hs]
  rw [smul_apply]
  rw [VectorMeasure.variation, MeasureTheory.preVariation,
    VectorMeasure.ennrealToMeasure_apply hs]
  change MeasureTheory.preVariationFun (fun t : Set α ↦ ‖(c • μ) t‖ₑ) s ≤
    (ENNReal.ofReal ‖c‖) * MeasureTheory.preVariationFun (fun t : Set α ↦ ‖μ t‖ₑ) s
  simp only [MeasureTheory.preVariationFun, hs]
  change (⨆ P : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet),
      ∑ p ∈ P.parts, ‖(c • μ) p‖ₑ) ≤
    ENNReal.ofReal ‖c‖ *
      ⨆ P : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet), ∑ p ∈ P.parts, ‖μ p‖ₑ
  exact iSup_le fun (P : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet)) => by
    calc
      ∑ p ∈ P.parts, ‖(c • μ) p‖ₑ
          = ∑ p ∈ P.parts, (ENNReal.ofReal ‖c‖ * ‖μ p‖ₑ) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            simp [smul_apply, eNorm_smul]
      _ = ENNReal.ofReal ‖c‖ * ∑ p ∈ P.parts, ‖μ p‖ₑ := by
            rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal ‖c‖ *
            ⨆ P : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet), ∑ p ∈ P.parts, ‖μ p‖ₑ := by
            gcongr
            exact le_iSup (fun Q : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet) =>
              ∑ p ∈ Q.parts, ‖μ p‖ₑ) P

/-- If a vector measure vanishes on every measurable subset of `s`, then its total variation also
vanishes on `s`. -/
theorem variation_eq_zero_of_forall_apply_eq_zero (μ : VectorMeasure α V) {s : Set α}
    (hs : MeasurableSet s)
    (hμ : ∀ t, MeasurableSet t → t ⊆ s → μ t = 0) :
    μ.variation s = 0 := by
  rw [VectorMeasure.variation, MeasureTheory.preVariation,
    VectorMeasure.ennrealToMeasure_apply hs]
  change MeasureTheory.preVariationFun (fun t : Set α ↦ ‖μ t‖ₑ) s = 0
  simp only [MeasureTheory.preVariationFun, hs]
  apply le_antisymm ?_ bot_le
  refine iSup_le ?_
  intro P
  have hsum :
      ∑ p ∈ P.parts, ‖μ p‖ₑ = 0 := by
    calc
      ∑ p ∈ P.parts, ‖μ p‖ₑ = ∑ p ∈ P.parts, 0 := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hp_sub : (p : Set α) ⊆ s := P.le hp
        have hμp : μ p = 0 := hμ p p.2 hp_sub
        simp [hμp]
      _ = 0 := by simp
  exact hsum.le

end VectorMeasure

section WeightedVectorSMul

variable {α E F G : Type*} [MeasurableSpace α]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The set function `s ↦ fun x ↦ B x (μ s)` used to build vector-measure integrals from `setToL1`.
-/
def weightedVectorSMul (B : E →L[ℝ] F →L[ℝ] G) (μ : VectorMeasure α F) (s : Set α) :
    E →L[ℝ] G where
  toFun x := B x (μ s)
  map_add' _ _ := by
    rw [map_add, add_apply]
  map_smul' _ _ := by
    rw [map_smul, smul_apply, RingHom.id_apply]

@[simp]
lemma weightedVectorSMul_apply (B : E →L[ℝ] F →L[ℝ] G) (μ : VectorMeasure α F)
    (s : Set α) (x : E) :
    weightedVectorSMul B μ s x = B x (μ s) :=
  rfl

theorem weightedVectorSMul_union (B : E →L[ℝ] F →L[ℝ] G) (μ : VectorMeasure α F)
    (s t : Set α) (hs : MeasurableSet s) (ht : MeasurableSet t) (hdisj : Disjoint s t) :
    (weightedVectorSMul B μ (s ∪ t) : E →L[ℝ] G)
      = weightedVectorSMul B μ s + weightedVectorSMul B μ t := by
  ext x
  simp only [weightedVectorSMul_apply, add_apply]
  rw [← (B x).map_add]
  congr
  exact VectorMeasure.of_union hdisj hs ht

theorem norm_weightedVectorSMul_le (B : E →L[ℝ] F →L[ℝ] G) (μ : VectorMeasure α F)
    (s : Set α) :
    ‖(weightedVectorSMul B μ s : E →L[ℝ] G)‖ ≤ ‖B‖ * ‖μ s‖ := by
  rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg B) (norm_nonneg (μ s)))]
  intro x
  calc
    ‖weightedVectorSMul B μ s x‖ = ‖B x (μ s)‖ := by rfl
    _ ≤ ‖B x‖ * ‖μ s‖ := ContinuousLinearMap.le_opNorm (B x) (μ s)
    _ ≤ (‖B‖ * ‖x‖) * ‖μ s‖ := by
      gcongr
      exact ContinuousLinearMap.le_opNorm B x
    _ = ‖B‖ * ‖μ s‖ * ‖x‖ := by ring

theorem dominatedFinMeasAdditive_weightedVectorSMul (B : E →L[ℝ] F →L[ℝ] G)
    (μ : VectorMeasure α F) :
    DominatedFinMeasAdditive μ.variation
      (weightedVectorSMul B μ : Set α → E →L[ℝ] G) ‖B‖ := by
  refine ⟨fun s t hs ht _ _ hdisj => weightedVectorSMul_union B μ s t hs ht hdisj, ?_⟩
  intro s hs hsf
  apply (norm_weightedVectorSMul_le B μ s).trans
  gcongr
  rw [Measure.real, ← ENNReal.ofReal_le_iff_le_toReal hsf.ne]
  simpa [ofReal_norm] using VectorMeasure.eNorm_measure_le_variation μ s

end WeightedVectorSMul

namespace SimpleFunc

variable {α β E F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

section Approximation

variable [MeasurableSpace E] [OpensMeasurableSpace E]

omit [NormedSpace ℝ E] in
/-- If the approximation sequence starts at `0`, then the nearest-point simple approximation also
fixes `0`. -/
theorem nearestPt_apply_zero (e : ℕ → E) (he0 : e 0 = 0) :
    ∀ N : ℕ, SimpleFunc.nearestPt (α := E) e N 0 = 0 := by
  intro N
  induction N with
  | zero =>
      simp [SimpleFunc.nearestPt_zero, he0]
  | succ N ih =>
      rw [SimpleFunc.nearestPt, SimpleFunc.nearestPtInd]
      rw [SimpleFunc.map_apply, SimpleFunc.piecewise_apply]
      have ih' : e (SimpleFunc.nearestPtInd e N 0) = 0 := by
        simpa [SimpleFunc.nearestPt, SimpleFunc.map_apply] using ih
      have hnot : 0 ∉ ⋂ k, ⋂ (_ : k ≤ N), {x | edist (e (N + 1)) x < edist (e k) x} := by
        intro hmem
        have hlt : edist (e (N + 1)) 0 < edist (e 0) 0 := by
          exact Set.mem_iInter.mp (Set.mem_iInter.mp hmem 0) (by simp)
        simp [he0] at hlt
      simp [hnot, ih']

omit [NormedSpace ℝ E] in
/-- Approximating an indicator-valued function with `SimpleFunc.approxOn` is the same as
approximating inside the set and using `0` outside. -/
theorem approxOn_indicator {f : α → E} (hf : Measurable f) {s : Set α} (hs : MeasurableSet s)
    (S : Set E) (h0 : (0 : E) ∈ S) [TopologicalSpace.SeparableSpace ↑S] (n : ℕ) :
    SimpleFunc.approxOn (s.indicator f) (Measurable.indicator hf hs) S 0 h0 n =
      SimpleFunc.piecewise s hs (SimpleFunc.approxOn f hf S 0 h0 n) (SimpleFunc.const α 0) := by
  let : Nonempty ↑S := ⟨⟨0, h0⟩⟩
  ext x
  by_cases hx : x ∈ s
  · simp [SimpleFunc.approxOn, SimpleFunc.piecewise_apply, hx]
  · have hzero :
        (SimpleFunc.nearestPt (α := E)
          (fun k => Nat.casesOn k (0 : E) (Subtype.val ∘ TopologicalSpace.denseSeq ↑S)) n) 0 = 0 :=
      SimpleFunc.nearestPt_apply_zero _ rfl n
    simpa [SimpleFunc.approxOn, SimpleFunc.piecewise_apply, hx] using hzero

end Approximation

/-- Evaluating a simple function against the pushforward of a vector measure is the same as
evaluating its measurable pullback against the original vector measure. -/
theorem setToSimpleFunc_weightedVectorSMul_map
    (B : E →L[ℝ] F →L[ℝ] G) (μ : VectorMeasure α F) (g : α → β) (hg : Measurable g)
    (f : SimpleFunc β E) :
    f.setToSimpleFunc (weightedVectorSMul B (μ.map g)) =
      (f.comp g hg).setToSimpleFunc (weightedVectorSMul B μ) := by
  rw [SimpleFunc.setToSimpleFunc, SimpleFunc.setToSimpleFunc]
  calc
    Finset.sum f.range (fun z ↦ weightedVectorSMul B (μ.map g) (f ⁻¹' {z}) z)
      = Finset.sum f.range
          (fun z ↦ weightedVectorSMul B μ ((f.comp g hg) ⁻¹' {z}) z) := by
            refine Finset.sum_congr rfl ?_
            intro z hz
            rw [weightedVectorSMul_apply, weightedVectorSMul_apply,
              VectorMeasure.map_apply _ hg (f.measurableSet_fiber z)]
            rfl
    _ = Finset.sum (f.comp g hg).range
          (fun z ↦ weightedVectorSMul B μ ((f.comp g hg) ⁻¹' {z}) z) := by
            rw [Finset.sum_subset (f.range_comp_subset_range hg)]
            intro z hz hznot
            have hempty : (f.comp g hg) ⁻¹' ({z} : Set E) = ∅ := by
              ext x
              constructor
              · intro hx
                have hzmem : z ∈ (f.comp g hg).range := by
                  rw [SimpleFunc.mem_range]
                  exact ⟨x, by simpa using hx⟩
                exact False.elim (hznot hzmem)
              · intro hx
                exact False.elim hx
            have hμempty : μ ((f.comp g hg) ⁻¹' ({z} : Set E)) = 0 := by
              simpa [hempty] using congrArg μ hempty
            rw [weightedVectorSMul_apply]
            change (B z) (μ ((f.comp g hg) ⁻¹' ({z} : Set E))) = 0
            rw [hμempty]
            simp

/-- If a simple function vanishes outside a measurable set `s`, then evaluating it against the
restriction of a vector measure to `s` agrees with evaluating it against the original vector
measure. -/
theorem setToSimpleFunc_weightedVectorSMul_restrict_of_eq_zero_outside
    (B : E →L[ℝ] F →L[ℝ] G) (μ : VectorMeasure α F) {s : Set α} (hs : MeasurableSet s)
    (f : SimpleFunc α E) (hzero : ∀ x, x ∉ s → f x = 0) :
    f.setToSimpleFunc (weightedVectorSMul B (μ.restrict s)) =
      f.setToSimpleFunc (weightedVectorSMul B μ) := by
  rw [SimpleFunc.setToSimpleFunc, SimpleFunc.setToSimpleFunc]
  refine Finset.sum_congr rfl ?_
  intro z hz
  rw [weightedVectorSMul_apply, weightedVectorSMul_apply]
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hsub : f ⁻¹' ({z} : Set E) ⊆ s := by
      intro x hx
      by_contra hxs
      have hfx : f x = z := by simpa using hx
      have hx0 : f x = 0 := hzero x hxs
      exact hz0 <| by calc
        z = f x := hfx.symm
        _ = 0 := hx0
    have hrestrict :
        (μ.restrict s) (f ⁻¹' ({z} : Set E)) = μ (f ⁻¹' ({z} : Set E)) := by
      rw [VectorMeasure.restrict_apply _ hs (f.measurableSet_fiber z)]
      exact congrArg μ (Set.inter_eq_left.mpr hsub)
    rw [hrestrict]

/-- `setToSimpleFunc` commutes with postcomposition by a continuous linear map. -/
theorem setToSimpleFunc_comp_left
    (T : Set α → E →L[ℝ] F) (L : F →L[ℝ] G) (f : SimpleFunc α E) :
    f.setToSimpleFunc (fun s ↦ L.comp (T s)) = L (f.setToSimpleFunc T) := by
  simp [SimpleFunc.setToSimpleFunc, map_sum]

end SimpleFunc

namespace L1

variable {α E F G : Type*} [MeasurableSpace α]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
variable {μ : Measure α}
variable {T : Set α → E →L[ℝ] F} {T' : Set α → E →L[ℝ] G} {C C' : ℝ}

/-- `setToL1` commutes with postcomposition by a continuous linear map on the codomain. -/
theorem setToL1_comp_left' (hT : DominatedFinMeasAdditive μ T C)
    (hT' : DominatedFinMeasAdditive μ T' C') (L : F →L[ℝ] G)
    (hcomp : ∀ s, MeasurableSet s → μ s < ∞ → T' s = L.comp (T s)) (f : α →₁[μ] E) :
    setToL1 hT' f = L (setToL1 hT f) := by
  apply setToL1_unique hT' (A := L.comp (setToL1 hT)) _ f
  intro sf
  change L1.SimpleFunc.setToL1S T' sf = L ((setToL1 hT) (↑sf : α →₁[μ] E))
  rw [show ((↑sf : α →₁[μ] E)) =
      Lp.simpleFunc.coeToLp (α := α) (E := E) (p := 1) (μ := μ) (𝕜 := ℝ) sf from rfl]
  rw [setToL1_apply_coeToLp]
  change L1.SimpleFunc.setToL1S T' sf = L (L1.SimpleFunc.setToL1S T sf)
  rw [L1.SimpleFunc.setToL1S_eq_setToSimpleFunc, L1.SimpleFunc.setToL1S_eq_setToSimpleFunc]
  calc
    (Lp.simpleFunc.toSimpleFunc sf).setToSimpleFunc T'
        = (Lp.simpleFunc.toSimpleFunc sf).setToSimpleFunc (fun s ↦ L.comp (T s)) := by
            apply SimpleFunc.setToSimpleFunc_congr_left
            · exact hcomp
            · exact L1.SimpleFunc.integrable sf
    _ = L ((Lp.simpleFunc.toSimpleFunc sf).setToSimpleFunc T) :=
          SimpleFunc.setToSimpleFunc_comp_left T L _

/-- `setToFun` commutes with postcomposition by a continuous linear map on the codomain. -/
theorem setToFun_comp_left' (hT : DominatedFinMeasAdditive μ T C)
    (hT' : DominatedFinMeasAdditive μ T' C') (L : F →L[ℝ] G)
    (hcomp : ∀ s, MeasurableSet s → μ s < ∞ → T' s = L.comp (T s)) (f : α → E) :
    MeasureTheory.setToFun μ T' hT' f = L (MeasureTheory.setToFun μ T hT f) := by
  by_cases hf : Integrable f μ
  · rw [MeasureTheory.setToFun_eq _ hf, MeasureTheory.setToFun_eq _ hf]
    exact setToL1_comp_left' hT hT' L hcomp _
  · rw [MeasureTheory.setToFun_undef _ hf, MeasureTheory.setToFun_undef _ hf, map_zero]

end L1

section

variable (α E F G : Type*) [MeasurableSpace α]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- A vector measure together with a continuous bilinear pairing used to integrate vector-valued
functions against it. -/
structure VectorMeasureWithPairing where
  /-- The continuous bilinear pairing used to test the vector measure. -/
  pairing : E →L[ℝ] F →L[ℝ] G
  /-- The underlying vector measure. -/
  vectorMeasure : VectorMeasure α F

end

namespace VectorMeasureWithPairing

variable {α E F G : Type*} [MeasurableSpace α]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The `setToL1` extension of the pairing of an `L¹` function with a vector measure. -/
noncomputable def integral (Bμ : VectorMeasureWithPairing α E F G) :
    (α →₁[Bμ.vectorMeasure.variation] E) →L[ℝ] G :=
  L1.setToL1 (dominatedFinMeasAdditive_weightedVectorSMul Bμ.pairing Bμ.vectorMeasure)

@[simp]
lemma integral_apply (Bμ : VectorMeasureWithPairing α E F G)
    (f : α →₁[Bμ.vectorMeasure.variation] E) :
    Bμ.integral f
      = L1.setToL1 (dominatedFinMeasAdditive_weightedVectorSMul Bμ.pairing Bμ.vectorMeasure) f :=
  rfl

theorem integral_le (Bμ : VectorMeasureWithPairing α E F G)
    (f : α →₁[Bμ.vectorMeasure.variation] E) :
    ‖Bμ.integral f‖ ≤ ‖Bμ.pairing‖ * ‖f‖ := by
  simp only [integral_apply]
  exact L1.norm_setToL1_le_mul_norm
    (dominatedFinMeasAdditive_weightedVectorSMul Bμ.pairing Bμ.vectorMeasure)
    (norm_nonneg Bμ.pairing) f

theorem norm_integral_le_norm_pairing (Bμ : VectorMeasureWithPairing α E F G) :
    ‖Bμ.integral‖ ≤ ‖Bμ.pairing‖ :=
  (ContinuousLinearMap.opNorm_le_iff (norm_nonneg Bμ.pairing)).mpr (integral_le Bμ)

end VectorMeasureWithPairing

namespace ComplexMeasure

variable {α : Type*} [MeasurableSpace α]

/-- The multiplicative pairing used to integrate complex-valued `L¹` functions against a complex
measure. -/
noncomputable def withPairing (μ : ComplexMeasure α) :
    VectorMeasureWithPairing α ℂ ℂ ℂ where
  pairing := ContinuousLinearMap.mul ℝ ℂ
  vectorMeasure := μ

/-- The integral of complex-valued `L¹` functions against a complex measure, built from the general
vector-measure pairing integral. -/
noncomputable def integral (μ : ComplexMeasure α) :
    (α →₁[μ.variation] ℂ) →L[ℝ] ℂ :=
  μ.withPairing.integral

@[simp]
lemma integral_apply (μ : ComplexMeasure α) (f : α →₁[μ.variation] ℂ) :
    μ.integral f = μ.withPairing.integral f :=
  rfl

/-- The complex-measure integral is norm-bounded by the ambient `L¹` norm. -/
theorem norm_integral_le (μ : ComplexMeasure α) (f : α →₁[μ.variation] ℂ) :
    ‖μ.integral f‖ ≤ ‖f‖ := by
  calc
    ‖μ.integral f‖ ≤ ‖μ.withPairing.pairing‖ * ‖f‖ :=
      VectorMeasureWithPairing.integral_le μ.withPairing f
    _ ≤ (1 : ℝ) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (norm_nonneg f)
    _ = ‖f‖ := by ring

/-- The `L¹` norm of an integrable function represented in `toL1` is the `lintegral` of its
enorm. -/
theorem toL1_norm_eq_lintegral_enorm (μ : ComplexMeasure α) {f : α → ℂ}
    (hf : Integrable f (μ := μ.variation)) :
    ‖hf.toL1 f‖ = (∫⁻ a, ‖f a‖ₑ ∂μ.variation).toReal := by
  calc
    ‖hf.toL1 f‖ = (MeasureTheory.eLpNorm (⇑(hf.toL1 f)) 1 μ.variation).toReal := by
      rw [MeasureTheory.Lp.norm_def]
    _ = (MeasureTheory.eLpNorm f 1 μ.variation).toReal := by
      congr 1
      exact MeasureTheory.eLpNorm_congr_ae hf.coeFn_toL1
    _ = (∫⁻ a, ‖f a‖ₑ ∂μ.variation).toReal := by
      rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]

/-- A raw complex-measure integral is bounded by the `lintegral` of the integrand enorm against
the variation measure. -/
theorem norm_integral_toL1_le_lintegral_enorm (μ : ComplexMeasure α) {f : α → ℂ}
    (hf : Integrable f (μ := μ.variation)) :
    ‖μ.integral (hf.toL1 f)‖ ≤ (∫⁻ a, ‖f a‖ₑ ∂μ.variation).toReal := by
  calc
    ‖μ.integral (hf.toL1 f)‖ ≤ ‖hf.toL1 f‖ := μ.norm_integral_le (hf.toL1 f)
    _ = (∫⁻ a, ‖f a‖ₑ ∂μ.variation).toReal := μ.toL1_norm_eq_lintegral_enorm hf

/-- The complex-measure integral on an `L¹` representative agrees with the raw `setToFun`
presentation against the underlying set function. -/
theorem integral_eq_setToFun (μ : ComplexMeasure α) (f : α → ℂ) (hf : Integrable f μ.variation) :
    μ.integral (hf.toL1 f) =
      MeasureTheory.setToFun μ.variation
        (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) μ)
        (dominatedFinMeasAdditive_weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) μ) f := by
  exact (MeasureTheory.setToFun_eq
    (dominatedFinMeasAdditive_weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) μ) hf).symm

/-- The `L¹` integral is Mathlib's pairing integral: `μ.integral f = ∫ᵛ x, f x ∂[mul; μ]` for
the multiplication pairing `(z, w) ↦ z w`. Both are `setToFun` of the set function
`s ↦ (z ↦ z μ(s))` (`integral_eq_setToFun`, `VectorMeasure.integral_eq_setToFun`). -/
theorem integral_toL1_eq_integral (μ : ComplexMeasure α) {f : α → ℂ}
    (hf : Integrable f μ.variation) :
    μ.integral (hf.toL1 f) = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [integral_eq_setToFun μ f hf, VectorMeasure.integral_eq_setToFun]
  exact setToFun_congr_left _ _ (funext fun s => ContinuousLinearMap.ext fun x => rfl) f

/-- Integrating a constant against a finite complex measure multiplies the total mass by that
constant. -/
theorem integral_const (μ : ComplexMeasure α) [MeasureTheory.IsFiniteMeasure μ.variation]
    (c : ℂ) :
    μ.integral
        (((MeasureTheory.integrable_const_iff (μ := μ.variation) (c := c)).2
            (Or.inr inferInstance)).toL1 (fun _ => c)) =
      c * μ Set.univ := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := MeasureTheory.dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hc : Integrable (fun _ : α => c) μ.variation :=
    (MeasureTheory.integrable_const_iff (μ := μ.variation) (c := c)).2 (Or.inr inferInstance)
  calc
    μ.integral (hc.toL1 (fun _ => c))
      = MeasureTheory.setToFun μ.variation (MeasureTheory.weightedVectorSMul B μ) hT
          (fun _ => c) := by
            exact MeasureTheory.ComplexMeasure.integral_eq_setToFun μ (fun _ => c) hc
    _ = (MeasureTheory.weightedVectorSMul B μ Set.univ) c := by
          exact MeasureTheory.setToFun_const hT c
    _ = c * μ Set.univ := by
          simp [MeasureTheory.weightedVectorSMul, B]

/-- Integration against complex measures is additive, provided the integrand is integrable against
the common dominating measure `μ.variation + ν.variation`. -/
theorem integral_add_of_integrable (μ ν : ComplexMeasure α) (f : α → ℂ)
    (hf : Integrable f (μ.variation + ν.variation)) :
    (μ + ν).integral
        ((hf.of_measure_le_smul (c := 1) ENNReal.one_ne_top
            (by simpa using (VectorMeasure.variation_add_le))).toL1 f) =
      μ.integral (hf.left_of_add_measure.toL1 f) +
        ν.integral (hf.right_of_add_measure.toL1 f) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hTμ := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hTν := dominatedFinMeasAdditive_weightedVectorSMul B ν
  let hTμν := dominatedFinMeasAdditive_weightedVectorSMul B (μ + ν)
  let hTμ_add :=
    DominatedFinMeasAdditive.add_measure_right μ.variation ν.variation hTμ (norm_nonneg B)
  let hTν_add :=
    DominatedFinMeasAdditive.add_measure_left μ.variation ν.variation hTν (norm_nonneg B)
  let hTμν_add :=
    DominatedFinMeasAdditive.of_measure_le (VectorMeasure.variation_add_le) hTμν
      (norm_nonneg B)
  have h_add :
      ∀ s, MeasurableSet s → (μ.variation + ν.variation) s < ∞ →
        weightedVectorSMul B (μ + ν) s = weightedVectorSMul B μ s + weightedVectorSMul B ν s := by
    intro s hs hfin
    ext z
    simp [B, weightedVectorSMul_apply, map_add]
  calc
    (μ + ν).integral
        ((hf.of_measure_le_smul (c := 1) ENNReal.one_ne_top
            (by simpa using (VectorMeasure.variation_add_le))).toL1 f)
      =
        MeasureTheory.setToFun (μ + ν).variation
          (weightedVectorSMul B (μ + ν)) hTμν f := by
            exact integral_eq_setToFun (μ + ν) f
              (hf.of_measure_le_smul (c := 1) ENNReal.one_ne_top
                (by simpa using (VectorMeasure.variation_add_le)))
    _ =
        MeasureTheory.setToFun (μ.variation + ν.variation)
          (weightedVectorSMul B (μ + ν)) hTμν_add f := by
            symm
            exact MeasureTheory.setToFun_congr_measure_of_integrable 1 ENNReal.one_ne_top
              (by simpa [one_smul] using (VectorMeasure.variation_add_le))
              hTμν_add hTμν f hf
    _ =
        MeasureTheory.setToFun (μ.variation + ν.variation)
          (weightedVectorSMul B μ) hTμ_add f +
        MeasureTheory.setToFun (μ.variation + ν.variation)
          (weightedVectorSMul B ν) hTν_add f := by
            exact MeasureTheory.setToFun_add_left' hTμ_add hTν_add hTμν_add h_add f
    _ = MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hTμ f +
          MeasureTheory.setToFun ν.variation (weightedVectorSMul B ν) hTν f := by
            rw [MeasureTheory.setToFun_congr_measure_of_add_right hTμ_add hTμ f hf,
              MeasureTheory.setToFun_congr_measure_of_add_left hTν_add hTν f hf]
    _ = μ.integral (hf.left_of_add_measure.toL1 f) +
          ν.integral (hf.right_of_add_measure.toL1 f) := by
            rw [integral_eq_setToFun μ f hf.left_of_add_measure,
              integral_eq_setToFun ν f hf.right_of_add_measure]

/-- Integration against complex measures commutes with
complex scalar multiplication of the measure. -/
theorem integral_smul_of_integrable (μ : ComplexMeasure α) (c : ℂ) (f : α → ℂ)
    (hf : Integrable f μ.variation) :
    (c • μ).integral
        ((hf.of_measure_le_smul (c := ENNReal.ofReal ‖c‖) ENNReal.ofReal_ne_top
            (VectorMeasure.variation_smul_le c μ)).toL1 f) =
      c * μ.integral (hf.toL1 f) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hc : ℝ≥0∞ := ENNReal.ofReal ‖c‖
  let domMeasure : Measure α := μ.variation + hc • μ.variation
  let hTμ := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hTcμ := dominatedFinMeasAdditive_weightedVectorSMul B (c • μ)
  let hTμ_add :=
    DominatedFinMeasAdditive.add_measure_right μ.variation (hc • μ.variation) hTμ (norm_nonneg B)
  let hTcμ_add : DominatedFinMeasAdditive domMeasure (weightedVectorSMul B (c • μ)) ‖B‖ :=
    DominatedFinMeasAdditive.of_measure_le
      ((VectorMeasure.variation_smul_le c μ).trans (by
        change hc • μ.variation ≤ domMeasure
        simpa [domMeasure] using (Measure.le_add_left (le_refl (hc • μ.variation)) :
          hc • μ.variation ≤ μ.variation + hc • μ.variation))) hTcμ
      (norm_nonneg B)
  let Lc : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  let h_add_measure : Integrable f domMeasure :=
    hf.add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
  have hcomp :
      ∀ s, MeasurableSet s → domMeasure s < ∞ →
        weightedVectorSMul B (c • μ) s = Lc.comp (weightedVectorSMul B μ s) := by
    intro s hs hfin
    ext z
    simp [B, Lc, weightedVectorSMul_apply,
      ContinuousLinearMap.mul_apply', mul_left_comm]
  calc
    (c • μ).integral
        ((hf.of_measure_le_smul (c := ENNReal.ofReal ‖c‖) ENNReal.ofReal_ne_top
            (VectorMeasure.variation_smul_le c μ)).toL1 f)
      = MeasureTheory.setToFun (c • μ).variation (weightedVectorSMul B (c • μ)) hTcμ f := by
          exact integral_eq_setToFun (c • μ) f
            (hf.of_measure_le_smul (c := ENNReal.ofReal ‖c‖) ENNReal.ofReal_ne_top
              (VectorMeasure.variation_smul_le c μ))
    _ = MeasureTheory.setToFun (μ.variation + hc • μ.variation)
          (weightedVectorSMul B (c • μ)) hTcμ_add f := by
          symm
          exact MeasureTheory.setToFun_congr_measure_of_integrable 1 ENNReal.one_ne_top
            (by
              simpa [one_smul] using
                ((VectorMeasure.variation_smul_le c μ).trans (by
                  change hc • μ.variation ≤ domMeasure
                  simpa [domMeasure] using (Measure.le_add_left (le_refl (hc • μ.variation)) :
                    hc • μ.variation ≤ μ.variation + hc • μ.variation))))
            hTcμ_add hTcμ f h_add_measure
    _ = Lc (MeasureTheory.setToFun (μ.variation + hc • μ.variation)
          (weightedVectorSMul B μ) hTμ_add f) := by
            exact L1.setToFun_comp_left' hTμ_add hTcμ_add Lc hcomp f
    _ = Lc (MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hTμ f) := by
          rw [MeasureTheory.setToFun_congr_measure_of_add_right hTμ_add hTμ f h_add_measure]
    _ = c * μ.integral (hf.toL1 f) := by
          rw [← integral_eq_setToFun μ f hf]
          simp [Lc, ContinuousLinearMap.mul_apply']

/-- For a simple function, the abstract `ComplexMeasure.integral` on `toL1` agrees with the finitary
`SimpleFunc.setToSimpleFunc` built from scalar multiplication against the measure of fibers. -/
theorem integral_toL1_eq_setToSimpleFunc (μ : ComplexMeasure α) (f : SimpleFunc α ℂ)
    (hf : Integrable f μ.variation) :
    μ.integral (hf.toL1 f) =
      SimpleFunc.setToSimpleFunc (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) μ) f := by
  let ν := μ.variation
  let hT := dominatedFinMeasAdditive_weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) μ
  have hEq : μ.integral = (L1.setToL1 hT) := rfl
  rw [hEq]
  have hmem := memLp_one_iff_integrable.2 hf
  let fs : α →₁ₛ[ν] ℂ := SimpleFunc.toLp f hmem
  rw [← L1.SimpleFunc.toLp_one_eq_toL1 f hf]
  have hce : (↑fs : α →₁[ν] ℂ) =
      Lp.simpleFunc.coeToLp (α := α) (E := ℂ) (p := 1) (μ := ν) (𝕜 := ℝ) fs := rfl
  rw [hce, L1.setToL1_apply_coeToLp hT fs]
  rw [show (L1.SimpleFunc.setToL1SCLM α ℂ ν hT) fs =
      L1.SimpleFunc.setToL1S (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) μ) fs from rfl,
    L1.SimpleFunc.setToL1S_eq_setToSimpleFunc]
  refine SimpleFunc.setToSimpleFunc_congr (μ := ν) _ ?_ hT.1 (L1.SimpleFunc.integrable fs) ?_
  · intro s hs hνs
    exact DominatedFinMeasAdditive.eq_zero_of_measure_zero hT hs hνs
  · exact Lp.simpleFunc.toSimpleFunc_toLp f hmem

/-- Change of variables for the complex-measure integral
under pushforward along a measurable map. -/
theorem integral_map_eq_integral_comp
    {β : Type*} [MeasurableSpace β] (μ : ComplexMeasure α) (g : α → β) (hg : Measurable g)
    {f : β → ℂ}
    (fmeas : Measurable f) (hf : Integrable f (μ.map g).variation)
    (hfcomp : Integrable (f ∘ g) μ.variation) :
    ComplexMeasure.integral (μ := (μ.map g : ComplexMeasure β))
      (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f) hf) =
      μ.integral (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f ∘ g) hfcomp) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let s : Set ℂ := Set.range f ∪ {0}
  let sf : ℕ → SimpleFunc β ℂ := fun n ↦ SimpleFunc.approxOn f fmeas s 0 (by simp [s]) n
  let sfComp : ℕ → SimpleFunc α ℂ :=
    fun n ↦ SimpleFunc.approxOn (f ∘ g) (fmeas.comp hg) s 0 (by simp [s]) n
  have hsfInt : ∀ n, Integrable (sf n) (μ.map g).variation := by
    intro n
    dsimp [sf]
    exact SimpleFunc.integrable_approxOn fmeas hf (by simp only [s]; exact Or.inr rfl)
      (integrable_zero _ _ _) n
  have hsfCompInt : ∀ n, Integrable (sfComp n) μ.variation := by
    intro n
    dsimp [sfComp]
    exact
      SimpleFunc.integrable_approxOn (fmeas.comp hg) hfcomp (by simp only [s]; exact Or.inr rfl)
        (integrable_zero _ _ _) n
  have hsComp : Set.range (f ∘ g) ∪ {0} ⊆ s := by
    intro z hz
    rcases hz with hz | hz
    · rcases hz with ⟨x, rfl⟩
      exact Or.inl ⟨g x, rfl⟩
    · exact Or.inr hz
  let hTmap := dominatedFinMeasAdditive_weightedVectorSMul B (μ.map g)
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  have hleft_base :
      Filter.Tendsto (fun n ↦ MeasureTheory.setToFun (μ.map g).variation
          (weightedVectorSMul B (μ.map g)) hTmap (sf n)) Filter.atTop
        (nhds (MeasureTheory.setToFun (μ.map g).variation
          (weightedVectorSMul B (μ.map g)) hTmap f)) := by
    exact
      MeasureTheory.tendsto_setToFun_approxOn_of_measurable_of_range_subset hTmap fmeas hf s
        (by simp [s])
  have hright_base :
      Filter.Tendsto (fun n ↦ MeasureTheory.setToFun μ.variation
          (weightedVectorSMul B μ) hT (sfComp n)) Filter.atTop
        (nhds (MeasureTheory.setToFun μ.variation
          (weightedVectorSMul B μ) hT (f ∘ g))) := by
    exact
      MeasureTheory.tendsto_setToFun_approxOn_of_measurable_of_range_subset hT (fmeas.comp hg)
        hfcomp s hsComp
  have hleft :
      Filter.Tendsto
        (fun n ↦ ComplexMeasure.integral (μ := (μ.map g : ComplexMeasure β))
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : β → ℂ)) (hsfInt n)))
        Filter.atTop
        (nhds (ComplexMeasure.integral (μ := (μ.map g : ComplexMeasure β))
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f) hf))) := by
    rw [show ComplexMeasure.integral (μ := (μ.map g : ComplexMeasure β))
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f) hf) =
        MeasureTheory.setToFun (μ.map g).variation
          (weightedVectorSMul B (μ.map g)) hTmap f by
          exact ComplexMeasure.integral_eq_setToFun (μ := (μ.map g : ComplexMeasure β)) f hf]
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall ?_) hleft_base
    intro n
    symm
    exact ComplexMeasure.integral_eq_setToFun (μ := (μ.map g : ComplexMeasure β)) (sf n) (hsfInt n)
  have hright :
      Filter.Tendsto
        (fun n ↦ μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfComp n : α → ℂ)) (hsfCompInt n)))
        Filter.atTop
        (nhds (μ.integral (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f ∘ g) hfcomp))) := by
    rw [show μ.integral (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f ∘ g) hfcomp) =
        MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT (f ∘ g) by
          exact ComplexMeasure.integral_eq_setToFun μ (f ∘ g) hfcomp]
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall ?_) hright_base
    intro n
    symm
    exact ComplexMeasure.integral_eq_setToFun μ (sfComp n) (hsfCompInt n)
  have hseq :
      ∀ n,
        ComplexMeasure.integral (μ := (μ.map g : ComplexMeasure β))
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : β → ℂ)) (hsfInt n)) =
          μ.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfComp n : α → ℂ)) (hsfCompInt n)) := by
    intro n
    have hcompEq : sfComp n = (sf n).comp g hg := by
      ext x
      have h :=
        congrArg (fun t : SimpleFunc α ℂ => t x)
          (SimpleFunc.approxOn_comp fmeas hg (s := s) (y₀ := (0 : ℂ)) (by simp [s]) n)
      simpa using h
    have hcompInt : Integrable ((sf n).comp g hg) μ.variation := by
      rw [hcompEq.symm]
      exact hsfCompInt n
    calc
      ComplexMeasure.integral (μ := (μ.map g : ComplexMeasure β))
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : β → ℂ)) (hsfInt n))
        = SimpleFunc.setToSimpleFunc (weightedVectorSMul B (μ.map g)) (sf n) := by
            exact ComplexMeasure.integral_toL1_eq_setToSimpleFunc
              (μ := (μ.map g : ComplexMeasure β)) (sf n) (hsfInt n)
      _ = SimpleFunc.setToSimpleFunc (weightedVectorSMul B μ) ((sf n).comp g hg) := by
            exact SimpleFunc.setToSimpleFunc_weightedVectorSMul_map B μ g hg (sf n)
      _ = μ.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ)
              (f := ((sf n).comp g hg : α → ℂ)) hcompInt) := by
            symm
            exact ComplexMeasure.integral_toL1_eq_setToSimpleFunc μ ((sf n).comp g hg)
              hcompInt
      _ = μ.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfComp n : α → ℂ)) (hsfCompInt n)) := by
            simp [hcompEq]
  have hright' :
      Filter.Tendsto
        (fun n ↦ ComplexMeasure.integral (μ := (μ.map g : ComplexMeasure β))
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sf n : β → ℂ)) (hsfInt n)))
        Filter.atTop
        (nhds (μ.integral (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f ∘ g) hfcomp))) := by
    exact Filter.Tendsto.congr (fun n ↦ (hseq n).symm) hright
  exact tendsto_nhds_unique hleft hright'

/-- Dominated convergence for the abstract `ComplexMeasure.integral` defined through `setToFun`. -/
theorem tendsto_integral_of_dominated_convergence
    (μ : ComplexMeasure α) {fs : ℕ → α → ℂ} {f : α → ℂ} (bound : α → ℝ)
    (fs_measurable : ∀ n, AEStronglyMeasurable (fs n) μ.variation)
    (f_measurable : AEStronglyMeasurable f μ.variation)
    (bound_integrable : Integrable bound μ.variation)
    (h_bound_fs : ∀ n, ∀ᵐ a ∂μ.variation, ‖fs n a‖ ≤ bound a)
    (h_bound_f : ∀ᵐ a ∂μ.variation, ‖f a‖ ≤ bound a)
    (h_lim : ∀ᵐ a ∂μ.variation,
      Filter.Tendsto (fun n ↦ fs n a) Filter.atTop (nhds (f a))) :
    Filter.Tendsto
      (fun n ↦ μ.integral
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := fs n)
          (bound_integrable.mono' (fs_measurable n) (h_bound_fs n))))
      Filter.atTop
      (nhds (μ.integral
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f)
          (bound_integrable.mono' f_measurable h_bound_f)))) := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  let hfInt : Integrable f μ.variation := bound_integrable.mono' f_measurable h_bound_f
  have hset :
      Filter.Tendsto
        (fun n ↦ MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT (fs n))
        Filter.atTop
        (nhds (MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT f)) := by
    exact MeasureTheory.tendsto_setToFun_of_dominated_convergence hT bound fs_measurable
      bound_integrable h_bound_fs h_lim
  rw [show μ.integral
      (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f) hfInt) =
      MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT f by
        exact ComplexMeasure.integral_eq_setToFun μ f hfInt]
  refine Filter.Tendsto.congr' (Filter.Eventually.of_forall ?_) hset
  intro n
  have hfsInt : Integrable (fs n) μ.variation :=
    bound_integrable.mono' (fs_measurable n) (h_bound_fs n)
  symm
  exact ComplexMeasure.integral_eq_setToFun μ (fs n) hfsInt

/-- Integrating against the restriction of a complex measure to a measurable set is the same as
integrating the corresponding indicator-multiplied function against the original measure. -/
theorem integral_restrict_eq_integral_indicator
    (μ : ComplexMeasure α) {s : Set α} (hs : MeasurableSet s) {f : α → ℂ}
    (fmeas : Measurable f)
    (hf_restrict : Integrable f (μ.restrict s).variation)
    (hf_indicator : Integrable (s.indicator f) μ.variation) :
    ComplexMeasure.integral (μ := (μ.restrict s : ComplexMeasure α))
      (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f) hf_restrict) =
      μ.integral
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := s.indicator f) hf_indicator) := by
  let μs : ComplexMeasure α := μ.restrict s
  let g : α → ℂ := s.indicator f
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let S : Set ℂ := Set.range f ∪ {0}
  let sf : ℕ → SimpleFunc α ℂ := fun n ↦ SimpleFunc.approxOn f fmeas S 0 (by simp [S]) n
  let sfInd : ℕ → SimpleFunc α ℂ :=
    fun n ↦ SimpleFunc.approxOn g (Measurable.indicator fmeas hs) S 0 (by simp [S]) n
  let hTrestrict := dominatedFinMeasAdditive_weightedVectorSMul B μs
  let hT := dominatedFinMeasAdditive_weightedVectorSMul B μ
  have hfg_ae : (f : α → ℂ) =ᵐ[μs.variation] g := by
    change ∀ᵐ x ∂μs.variation, f x = g x
    rw [MeasureTheory.ae_iff]
    have hsub : {x | ¬f x = g x} ⊆ sᶜ := by
      intro x hx
      by_contra hxs
      have hxin : x ∈ s := by simpa [μs] using hxs
      have hEq : f x = g x := by simp [g, hxin]
      exact hx hEq
    exact MeasureTheory.measure_mono_null hsub
      (by
        simp only [μs, VectorMeasure.variation_restrict (μ := μ) hs,
          MeasureTheory.Measure.restrict_apply hs.compl, Set.compl_inter_self,
          MeasureTheory.measure_empty])
  have hg_restrict : Integrable g μs.variation :=
    hf_restrict.congr hfg_ae
  have hsIndRange : Set.range g ∪ {0} ⊆ S := by
    intro z hz
    rcases hz with hz | hz
    · rcases hz with ⟨x, rfl⟩
      by_cases hx : x ∈ s
      · exact Or.inl ⟨x, by simp [g, hx]⟩
      · exact Or.inr (by simp [g, hx])
    · exact Or.inr hz
  have hsfIndIntRestrict : ∀ n, Integrable (sfInd n) μs.variation := by
    intro n
    dsimp [sfInd]
    exact
      SimpleFunc.integrable_approxOn (Measurable.indicator fmeas hs) hg_restrict
        (by simp only [S]; exact Or.inr rfl) (integrable_zero _ _ _) n
  have hsfIndInt : ∀ n, Integrable (sfInd n) μ.variation := by
    intro n
    dsimp [sfInd]
    exact
      SimpleFunc.integrable_approxOn (Measurable.indicator fmeas hs) hf_indicator
        (by simp only [S]; exact Or.inr rfl) (integrable_zero _ _ _) n
  have hleft_base :
      Filter.Tendsto (fun n ↦ MeasureTheory.setToFun μs.variation
          (weightedVectorSMul B μs) hTrestrict (sfInd n)) Filter.atTop
        (nhds (MeasureTheory.setToFun μs.variation
          (weightedVectorSMul B μs) hTrestrict g)) := by
    exact
      MeasureTheory.tendsto_setToFun_approxOn_of_measurable_of_range_subset hTrestrict
        (Measurable.indicator fmeas hs) hg_restrict S hsIndRange
  have hright_base :
      Filter.Tendsto (fun n ↦ MeasureTheory.setToFun μ.variation
          (weightedVectorSMul B μ) hT (sfInd n)) Filter.atTop
        (nhds (MeasureTheory.setToFun μ.variation
          (weightedVectorSMul B μ) hT g)) := by
    exact
      MeasureTheory.tendsto_setToFun_approxOn_of_measurable_of_range_subset hT
        (Measurable.indicator fmeas hs) hf_indicator S hsIndRange
  have hleft :
      Filter.Tendsto
        (fun n ↦ ComplexMeasure.integral (μ := μs)
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfInd n : α → ℂ))
            (hsfIndIntRestrict n)))
        Filter.atTop
        (nhds (ComplexMeasure.integral (μ := μs)
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hg_restrict))) := by
    rw [show ComplexMeasure.integral (μ := μs)
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hg_restrict) =
        MeasureTheory.setToFun μs.variation (weightedVectorSMul B μs) hTrestrict g by
          exact ComplexMeasure.integral_eq_setToFun μs g hg_restrict]
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall ?_) hleft_base
    intro n
    symm
    exact ComplexMeasure.integral_eq_setToFun μs (sfInd n) (hsfIndIntRestrict n)
  have hright :
      Filter.Tendsto
        (fun n ↦ μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfInd n : α → ℂ)) (hsfIndInt n)))
        Filter.atTop
        (nhds (μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hf_indicator))) := by
    rw [show μ.integral
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hf_indicator) =
        MeasureTheory.setToFun μ.variation (weightedVectorSMul B μ) hT g by
          exact ComplexMeasure.integral_eq_setToFun μ g hf_indicator]
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall ?_) hright_base
    intro n
    symm
    exact ComplexMeasure.integral_eq_setToFun μ (sfInd n) (hsfIndInt n)
  have hseq :
      ∀ n,
        ComplexMeasure.integral (μ := μs)
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfInd n : α → ℂ))
              (hsfIndIntRestrict n)) =
          μ.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfInd n : α → ℂ))
              (hsfIndInt n)) := by
    intro n
    have hzero : ∀ x, x ∉ s → sfInd n x = 0 := by
      intro x hx
      have hEq :=
        congrArg (fun t : SimpleFunc α ℂ => t x)
          (SimpleFunc.approxOn_indicator (f := f) fmeas hs S (by simp [S]) n)
      simpa [g, sfInd, sf, hx] using hEq
    calc
      ComplexMeasure.integral (μ := μs)
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfInd n : α → ℂ))
            (hsfIndIntRestrict n))
        = SimpleFunc.setToSimpleFunc (weightedVectorSMul B μs) (sfInd n) := by
            exact ComplexMeasure.integral_toL1_eq_setToSimpleFunc μs (sfInd n)
              (hsfIndIntRestrict n)
      _ = SimpleFunc.setToSimpleFunc (weightedVectorSMul B μ) (sfInd n) := by
            exact SimpleFunc.setToSimpleFunc_weightedVectorSMul_restrict_of_eq_zero_outside
              B μ hs (sfInd n) hzero
      _ = μ.integral
            (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfInd n : α → ℂ))
              (hsfIndInt n)) := by
            symm
            exact ComplexMeasure.integral_toL1_eq_setToSimpleFunc μ (sfInd n) (hsfIndInt n)
  have hright' :
      Filter.Tendsto
        (fun n ↦ ComplexMeasure.integral (μ := μs)
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := (sfInd n : α → ℂ))
            (hsfIndIntRestrict n)))
        Filter.atTop
        (nhds (μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hf_indicator))) := by
    exact Filter.Tendsto.congr (fun n ↦ (hseq n).symm) hright
  have hgEq :
      ComplexMeasure.integral (μ := μs)
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hg_restrict) =
        μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hf_indicator) :=
    tendsto_nhds_unique hleft hright'
  calc
    ComplexMeasure.integral (μ := μs)
        (MeasureTheory.Integrable.toL1 (β := ℂ) (f := f) hf_restrict)
      = MeasureTheory.setToFun μs.variation (weightedVectorSMul B μs) hTrestrict f := by
          exact ComplexMeasure.integral_eq_setToFun μs f hf_restrict
    _ = MeasureTheory.setToFun μs.variation (weightedVectorSMul B μs) hTrestrict g := by
          exact MeasureTheory.setToFun_congr_ae hTrestrict hfg_ae
    _ = ComplexMeasure.integral (μ := μs)
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hg_restrict) := by
          symm
          exact ComplexMeasure.integral_eq_setToFun μs g hg_restrict
    _ = μ.integral
          (MeasureTheory.Integrable.toL1 (β := ℂ) (f := g) hf_indicator) := hgEq

end ComplexMeasure

end MeasureTheory
