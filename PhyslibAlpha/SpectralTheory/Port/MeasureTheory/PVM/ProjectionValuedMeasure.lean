/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Krystian Nowakowski
-/

module

public import PhyslibAlpha.SpectralTheory.Port.Algebra.Star.StarProjection
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.VectorMeasure.PointwiseConvergence
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.VectorMeasure.Order

/-!
# Projection-Valued Measures

Define strongly countably additive resolutions of the identity.

## i. Overview

A resolution of the identity is a vector measure in the strong operator topology
with orthogonal projection values and total mass equal to the identity. Mathlib
provides the pushforward of the underlying vector measure. Pairing with two
vectors gives a complex measure.

## ii. Key results

- `ResolutionOfIdentity` bundles a normalized vector measure with projection values.
- `ResolutionOfIdentity.scalarMeasure` gives the positive measure of a vector.
- `ResolutionOfIdentity.ext_of_scalarMeasure` recovers the resolution from those measures.

## iii. Table of contents

- A. Resolutions of the identity
- B. Scalar measures and their pushforwards

## iv. References

Ported from or4nge19/lgt-ym at `0671122046fa`,
`EuclideanQFT/ToMathlib/MeasureTheory/PVM/ProjectionValuedMeasure.lean`, with the author's
permission.
-/

@[expose] public noncomputable section
/-! ## A. Resolutions of the identity -/

namespace MeasureTheory

open MeasureTheory
open ContinuousLinearMap (toUniformConvergenceCLM)
open scoped BigOperators Function InnerProductSpace ENNReal MeasureTheory

variable {α : Type*} [MeasurableSpace α]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A resolution of the identity on a measurable space `α`: a projection-valued measure.

Countable additivity is the countable additivity of a `MeasureTheory.VectorMeasure` valued in the
operators on `H` carried by the topology of pointwise convergence, `H →Lₚₜ[ℂ] H` -- that is, in the
strong operator topology, which is the topology in which a projection-valued measure is additive.
Nothing about the measure-theoretic side is restated here.

Only two conditions are imposed on top of that: the values on measurable sets are orthogonal
projections and the total mass is `1`.  Everything else usually taken as an axiom is a theorem:
`ResolutionOfIdentity.mul_eq_zero_of_disjoint` (disjoint sets get orthogonal projections),
`ResolutionOfIdentity.inter` (multiplicativity) and `ResolutionOfIdentity.compl`. -/
structure ResolutionOfIdentity (α : Type*) [MeasurableSpace α] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends VectorMeasure α (H →Lₚₜ[ℂ] H) where
  /-- Measurable sets are sent to orthogonal projections. -/
  isStarProjection' : ∀ s, MeasurableSet s →
    IsStarProjection ((toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm (measureOf' s))
  /-- The whole space is sent to the identity. -/
  univ' : (toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm (measureOf' Set.univ) = 1

/-- The projection attached to a set. -/
def ResolutionOfIdentity.toFun (E : ResolutionOfIdentity α H) (s : Set α) : H →L[ℂ] H :=
  (toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm (E.toVectorMeasure s)

/-- The projection attached to a set is the value of the underlying vector measure.

Not a `simp` lemma: `E s` is the normal form downstream and the underlying vector measure should
surface only where the measure-theoretic API is actually being used. -/
lemma ResolutionOfIdentity.toFun_eq (E : ResolutionOfIdentity α H) (s : Set α) :
    E.toFun s = (toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm (E.toVectorMeasure s) :=
  rfl

instance : CoeFun (ResolutionOfIdentity α H) (fun _ => Set α → H →L[ℂ] H) :=
  ⟨ResolutionOfIdentity.toFun⟩

lemma ResolutionOfIdentity.isStarProjection (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) :
    IsStarProjection (E s) :=
  E.isStarProjection' s hs

lemma ResolutionOfIdentity.selfAdjoint (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) :
    IsSelfAdjoint (E s) :=
  (E.isStarProjection s hs).isSelfAdjoint

lemma ResolutionOfIdentity.empty (E : ResolutionOfIdentity α H) :
    E ∅ = 0 := by
  rw [E.toFun_eq, E.toVectorMeasure.empty]
  rfl

lemma ResolutionOfIdentity.not_measurable (E : ResolutionOfIdentity α H) {s : Set α}
    (hs : ¬MeasurableSet s) :
    E s = 0 := by
  rw [E.toFun_eq, E.toVectorMeasure.not_measurable hs]
  rfl

lemma ResolutionOfIdentity.univ (E : ResolutionOfIdentity α H) :
    E Set.univ = 1 :=
  E.univ'

/-- A resolution of the identity is finitely additive on disjoint measurable sets. -/
lemma ResolutionOfIdentity.union_of_disjoint (E : ResolutionOfIdentity α H) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    E (s ∪ t) = E s + E t := by
  rw [E.toFun_eq, E.toVectorMeasure.of_union hst hs ht]
  rfl

/-- Disjoint sets are sent to orthogonal projections.

This is not an axiom.  If `s` and `t` are disjoint then `E s + E t = E (s ∪ t)` is itself a
projection and a sum of star projections is a star projection exactly when the two are
orthogonal (`IsStarProjection.add_iff_mul_eq_zero`). -/
lemma ResolutionOfIdentity.mul_eq_zero_of_disjoint (E : ResolutionOfIdentity α H)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    E s * E t = 0 := by
  have : HasUniqueDiv (H →L[ℂ] H) := .of_isTorsionFree ℂ _
  exact (IsStarProjection.add_iff_mul_eq_zero
      (E.isStarProjection _ hs) (E.isStarProjection _ ht)).mp
    (E.union_of_disjoint hs ht hst ▸ E.isStarProjection _ (hs.union ht))

/-- Multiplicativity is a theorem, not an axiom.

Splitting `s` and `t` along `s ∩ t` and expanding, every cross term pairs two disjoint sets and
so vanishes by `ResolutionOfIdentity.mul_eq_zero_of_disjoint`. -/
lemma ResolutionOfIdentity.inter (E : ResolutionOfIdentity α H) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E (s ∩ t) = E s * E t := by
  have hs' : E s = E (s ∩ t) + E (s \ t) := by
    rw [← E.union_of_disjoint (hs.inter ht) (hs.diff ht) (by
      simp only [Set.disjoint_left, Set.mem_inter_iff, Set.mem_sdiff, not_and, not_not]
      tauto), Set.inter_union_sdiff]
  have ht' : E t = E (s ∩ t) + E (t \ s) := by
    rw [← E.union_of_disjoint (hs.inter ht) (ht.diff hs) (by
      simp only [Set.disjoint_left, Set.mem_inter_iff, Set.mem_sdiff, not_and, not_not]
      tauto), Set.inter_comm, Set.inter_union_sdiff]
  rw [hs', ht', add_mul, mul_add, mul_add,
    (E.isStarProjection _ (hs.inter ht)).isIdempotentElem.eq,
    E.mul_eq_zero_of_disjoint (hs.inter ht) (ht.diff hs) (by
      simp only [Set.disjoint_left, Set.mem_inter_iff, Set.mem_sdiff, not_and, not_not]; tauto),
    E.mul_eq_zero_of_disjoint (hs.diff ht) (hs.inter ht) (by
      simp only [Set.disjoint_left, Set.mem_sdiff, Set.mem_inter_iff, not_and]; tauto),
    E.mul_eq_zero_of_disjoint (hs.diff ht) (ht.diff hs) (by
      simp only [Set.disjoint_left, Set.mem_sdiff, not_and, not_not]; tauto)]
  abel

lemma ResolutionOfIdentity.iUnion_apply (E : ResolutionOfIdentity α H) (s : ℕ → Set α)
    (hs : ∀ n, MeasurableSet (s n)) (hdisj : Pairwise (Disjoint on s))
    (x : H) :
    HasSum (fun n => E (s n) x) (E (⋃ n, s n) x) :=
  PointwiseConvergenceCLM.hasSum_iff.mp
    (E.toVectorMeasure.hasSum_of_disjoint_iUnion hs hdisj) x

namespace ResolutionOfIdentity

variable {β : Type*} [MeasurableSpace β]

/-- Construct a resolution from its values on measurable sets. -/
noncomputable def ofMeasurable
    (P : Set α → H →L[ℂ] H)
    (hProjection : ∀ s, MeasurableSet s → IsStarProjection (P s))
    (hEmpty : P ∅ = 0) (hUniv : P Set.univ = 1)
    (hSum : ∀ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) → Pairwise (Disjoint on s) →
      ∀ x : H, HasSum (fun n ↦ P (s n) x) (P (⋃ n, s n) x)) :
    ResolutionOfIdentity α H := by
  classical
  let Q : Set α → H →L[ℂ] H := fun s ↦ if MeasurableSet s then P s else 0
  have hQ s (hs : MeasurableSet s) : Q s = P s := ite_eq_left hs
  refine ⟨VectorMeasure.ofPointwiseCLM Q ?_ ?_ ?_, ?_, ?_⟩
  · exact (hQ _ MeasurableSet.empty).trans hEmpty
  · intro s hs
    exact ite_eq_right hs
  · intro s hs hd x
    simpa only [hQ _ (hs _), hQ _ (MeasurableSet.iUnion hs)] using hSum s hs hd x
  · intro s hs
    change IsStarProjection (Q s)
    rw [hQ s hs]
    exact hProjection s hs
  · change Q Set.univ = 1
    exact (hQ _ MeasurableSet.univ).trans hUniv

@[simp]
lemma ofMeasurable_apply {P : Set α → H →L[ℂ] H} {hProjection hEmpty hUniv hSum}
    {s : Set α} (hs : MeasurableSet s) :
    ofMeasurable P hProjection hEmpty hUniv hSum s = P s := by
  classical
  change (if MeasurableSet s then P s else 0) = P s
  exact ite_eq_left hs

/-- Push forward a resolution of the identity along a measurable map. -/
noncomputable def map (E : ResolutionOfIdentity α H) (f : α → β)
    (hf : Measurable f) : ResolutionOfIdentity β H where
  __ := E.toVectorMeasure.map f
  isStarProjection' s hs := by
    change IsStarProjection ((toUniformConvergenceCLM _ _ _).symm
      (E.toVectorMeasure.map f s))
    rw [VectorMeasure.map_apply _ hf hs]
    exact E.isStarProjection _ (hf hs)
  univ' := by
    change (toUniformConvergenceCLM _ _ _).symm
      (E.toVectorMeasure.map f Set.univ) = 1
    rw [VectorMeasure.map_apply _ hf MeasurableSet.univ, Set.preimage_univ]
    exact E.univ

@[simp]
lemma map_apply (E : ResolutionOfIdentity α H) (f : α → β) (hf : Measurable f)
    (s : Set β) (hs : MeasurableSet s) :
    E.map f hf s = E (f ⁻¹' s) := by
  rw [toFun_eq, toFun_eq]
  exact congrArg (toUniformConvergenceCLM _ _ _).symm
    (VectorMeasure.map_apply _ hf hs)

end ResolutionOfIdentity

lemma ResolutionOfIdentity.inner_apply_eq_inner_apply_apply (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) (x y : H) :
    ⟪x, E s y⟫_ℂ = ⟪E s x, E s y⟫_ℂ := by
  have hp := E.isStarProjection s hs
  have hidem : E s (E s y) = E s y := by
    simpa [mul_apply_eq_comp] using
      congrArg (fun T : H →L[ℂ] H => T y) hp.isIdempotentElem.eq
  calc
    ⟪x, E s y⟫_ℂ = ⟪x, E s (E s y)⟫_ℂ := by rw [hidem]
    _ = ⟪x, star (E s) (E s y)⟫_ℂ := by rw [hp.isSelfAdjoint.star_eq]
    _ = ⟪E s x, E s y⟫_ℂ := by
      exact ContinuousLinearMap.star_inner_right (E s) x (E s y)

/-- The complex measure obtained by pairing a resolution of the identity with two vectors. -/
noncomputable def ResolutionOfIdentity.toComplexMeasure (E : ResolutionOfIdentity α H) (x y : H) :
    MeasureTheory.ComplexMeasure α :=
  E.toVectorMeasure.mapRange
    ((innerSL ℂ x).comp (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H y) : _ →+ ℂ)
    ((innerSL ℂ x).comp (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H y)).continuous

@[simp]
lemma ResolutionOfIdentity.toComplexMeasure_apply (E : ResolutionOfIdentity α H) (x y : H)
    (s : Set α) :
    E.toComplexMeasure x y s = ⟪x, E s y⟫_ℂ :=
  rfl

lemma ResolutionOfIdentity.toComplexMeasure_self_apply (E : ResolutionOfIdentity α H)
    (x : H) (s : Set α) :
    E.toComplexMeasure x x s = Complex.ofReal (‖E s x‖ ^ 2) := by
  by_cases hs : MeasurableSet s
  · rw [ResolutionOfIdentity.toComplexMeasure_apply]
    calc
      ⟪x, E s x⟫_ℂ = ⟪E s x, E s x⟫_ℂ := by
            exact E.inner_apply_eq_inner_apply_apply s hs x x
      _ = Complex.ofReal (‖E s x‖ ^ 2) := by
            rw [inner_self_eq_norm_sq_to_K]
            simp
  · rw [ResolutionOfIdentity.toComplexMeasure_apply, E.not_measurable hs]
    simp

lemma ResolutionOfIdentity.toComplexMeasure_self_variation_apply
    (E : ResolutionOfIdentity α H) (x : H) (s : Set α) (hs : MeasurableSet s) :
    MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x) s =
      ENNReal.ofReal (‖E s x‖ ^ 2) := by
  let μ := E.toComplexMeasure x x
  have hre (t : Set α) : μ.re t = ‖E t x‖ ^ 2 := by
    change (E.toComplexMeasure x x t).re = _
    rw [E.toComplexMeasure_self_apply, Complex.ofReal_re]
  have hpos : 0 ≤[Set.univ] μ.re := by
    refine (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).2 ?_
    intro t _ _
    rw [zero_apply, hre]
    exact sq_nonneg _
  let ν := μ.re.toMeasureOfZeroLE Set.univ MeasurableSet.univ hpos
  have hν (t : Set α) (ht : MeasurableSet t) : ν t = ENNReal.ofReal (‖E t x‖ ^ 2) := by
    rw [SignedMeasure.toMeasureOfZeroLE_apply _ hpos MeasurableSet.univ ht,
      ← ENNReal.ofReal_eq_coe_nnreal, Set.univ_inter, hre]
  have hnorm (t : Set α) : ‖μ t‖ₑ = ENNReal.ofReal (‖E t x‖ ^ 2) := by
    change ‖E.toComplexMeasure x x t‖ₑ = _
    rw [E.toComplexMeasure_self_apply, ← ofReal_norm]
    simp [Complex.norm_real]
  apply le_antisymm
  · rw [← hν s hs]
    exact (VectorMeasure.variation_le_of_forall_eNorm_le
      (μ := μ) (fun t ht ↦ (hnorm t).le.trans (hν t ht).ge)) s
  · rw [← hnorm s]
    exact VectorMeasure.eNorm_measure_le_variation μ s

namespace ResolutionOfIdentity

/-- The projected vectors from two disjoint measurable sets are orthogonal. -/
lemma inner_projection_eq_zero_of_disjoint (E : ResolutionOfIdentity α H) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) (x y : H) :
    ⟪E s x, E t y⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.star_inner_right, (E.selfAdjoint s hs).star_eq,
    ← mul_apply_eq_comp, E.mul_eq_zero_of_disjoint hs ht hst]
  simp

/-- Two resolutions of the identity that agree on measurable sets are equal. -/
lemma ext {E F : ResolutionOfIdentity α H} (h : ∀ s, MeasurableSet s → E s = F s) : E = F := by
  rcases E with ⟨E, hE₁, hE₂⟩
  rcases F with ⟨F, hF₁, hF₂⟩
  congr 1
  refine VectorMeasure.ext fun s hs ↦ ?_
  exact (toUniformConvergenceCLM _ _ {t | Set.Finite t}).symm.injective (h s hs)

lemma map_map {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (E : ResolutionOfIdentity α H)
    {f : α → β} (hf : Measurable f) {g : β → γ} (hg : Measurable g) :
    (E.map f hf).map g hg = E.map (g ∘ f) (hg.comp hf) :=
  ext fun s hs => by rw [map_apply _ _ _ s hs, map_apply _ _ _ _ (hg hs), map_apply _ _ _ s hs]; rfl

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## B. Scalar measures and their pushforwards -/

/-- The scalar spectral measure of a vector for a resolution of the identity. -/
noncomputable def scalarMeasure (E : ResolutionOfIdentity X H) (x : H) : Measure X :=
  VectorMeasure.variation (E.toComplexMeasure x x)

lemma scalarMeasure_apply (E : ResolutionOfIdentity X H) (x : H)
    {s : Set X} (hs : MeasurableSet s) :
    E.scalarMeasure x s = ENNReal.ofReal (‖E s x‖ ^ 2) :=
  E.toComplexMeasure_self_variation_apply x s hs

/-- The scalar spectral measure of a vector has finite total mass. -/
instance isFiniteMeasure_scalarMeasure (E : ResolutionOfIdentity X H) (x : H) :
    IsFiniteMeasure (E.scalarMeasure x) :=
  ⟨by rw [E.scalarMeasure_apply x MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

/-- Projecting the vector onto a spectral set restricts its scalar measure to that set. -/
lemma scalarMeasure_projection (E : ResolutionOfIdentity X H) {s : Set X}
    (hs : MeasurableSet s) (x : H) :
    E.scalarMeasure (E s x) = (E.scalarMeasure x).restrict s := by
  ext t ht
  rw [E.scalarMeasure_apply _ ht, ← mul_apply_eq_comp, ← E.inter ht hs, Measure.restrict_apply ht,
    E.scalarMeasure_apply _ (ht.inter hs)]

lemma scalarMeasure_map (E : ResolutionOfIdentity X H) {f : X → Y}
    (hf : Measurable f) (x : H) :
    (E.map f hf).scalarMeasure x = (E.scalarMeasure x).map f := by
  ext s hs
  rw [scalarMeasure_apply _ _ hs, Measure.map_apply hf hs,
    scalarMeasure_apply _ _ (hf hs), map_apply E f hf s hs]

/-- The scalar measures of all vectors determine the orthogonal projections. -/
lemma ext_of_scalarMeasure {E F : ResolutionOfIdentity X H}
    (h : ∀ x, E.scalarMeasure x = F.scalarMeasure x) : E = F := by
  apply ResolutionOfIdentity.ext
  intro s hs
  have he (P : ResolutionOfIdentity X H) (x : H) :
      inner ℂ (P s x) x = (‖P s x‖ ^ 2 : ℝ) := by
    calc
      inner ℂ (P s x) x = inner ℂ x (P s x) := by
        simpa only [(P.selfAdjoint s hs).star_eq] using
          (ContinuousLinearMap.star_inner_right (P s) x x).symm
      _ = inner ℂ (P s x) (P s x) := P.inner_apply_eq_inner_apply_apply s hs x x
      _ = _ := by
        apply Complex.ext
        · exact inner_self_eq_norm_sq (𝕜 := ℂ) _
        · exact inner_self_im (𝕜 := ℂ) _
  have hop : (E s).toLinearMap = (F s).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    have hm := congrArg (· s) (h x)
    rw [scalarMeasure_apply _ _ hs, scalarMeasure_apply _ _ hs] at hm
    have hn := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at hn
    change inner ℂ (E s x) x = inner ℂ (F s x) x
    rw [he E x, he F x, hn]
  exact ContinuousLinearMap.ext (LinearMap.congr_fun hop)

end ResolutionOfIdentity

end MeasureTheory
