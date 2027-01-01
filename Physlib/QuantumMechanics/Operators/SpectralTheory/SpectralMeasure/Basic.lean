/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem, Gregory J. Loges
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Physlib.Mathematics.ForMathlib.HilbertSpace.HilbertBasis
public import Physlib.Meta.TODO.Basic
/-!

# Spectral measures

The projections that diagonalize an observable.

## i. Overview

A Hamiltonian with energy levels `Eₙ` and eigenvectors `|n⟩` is the sum `H = ∑ₙ Eₙ |n⟩⟨n|`.
Position and the energy of a free particle have no eigenvectors in the Hilbert space, so this sum
does not exist for them. The integral `H = ∫ λ dμS(λ)` against a spectral measure `μS` takes its
place. The value `λ` plays the role of the energy `Eₙ` and `dμS(λ)` the role of the projection
`|n⟩⟨n|`. By the spectral theorem every self-adjoint operator has exactly one such `μS`. It replaces
the diagonalization of a matrix.

The projection `μS A` keeps the part of a state with energy in `A`. For a normalized state `x` the
probability to measure an energy in `A` is `‖μS A x‖²`.

For a Hilbert basis `|n⟩` the projection onto the levels in `A` is `μS A = ∑_{n ∈ A} |n⟩⟨n|`.

## ii. Key results

- `SpectralMeasure` : A star projection-valued measure.
- `comp_eq_of_inter` : For a spectral measure `μS` and measurable sets `A` and `B`,
    the composition `μS A ∘ μS B = μS (A ∩ B)`.
- `measure` : The probability to measure a value in a set `A` in a given state.
- `ofHilbertBasis` : The spectral measure of a Hilbert basis.

## iii. Table of contents

- A. Definition
- B. Composition
- C. The measure of a vector
- D. The spectral measure of a Hilbert basis

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Definition 7.10 and Section 10.1.
  [ref: hall2013quantum]
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open Function
open MeasureTheory
open Set
open scoped InnerProductSpace

instance (H : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] :
    HasUniqueDiv (H →L[ℂ] H) where
  nsmul_right_injective n hn := by
    refine Function.HasLeftInverse.injective ⟨fun f ↦ (n : ℂ)⁻¹ • f, fun x ↦ ?_⟩
    simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_ne_zero (R := ℂ), hn]

/-!
## A. Definition
-/

/-- A _spectral measure_ on a measurable space `α` is a strongly σ-additive function
  `Set α → H →L[ℂ] H` such that each set is mapped to a star projection on `H`, the empty set and
  non-measurable sets are mapped to zero, and `univ` is mapped to the identity. -/
structure SpectralMeasure
    (α : Type*) [MeasurableSpace α]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    extends VectorMeasure α (H →Lₚₜ[ℂ] H) where
  isStarProjection' : ∀ A, IsStarProjection ((toUniformConvergenceCLM _ _ _).symm (measureOf' A))
  univ' : (toUniformConvergenceCLM _ _ _).symm (measureOf' univ) = 1

namespace SpectralMeasure

variable {α : Type*} [MeasurableSpace α]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable (μS : SpectralMeasure α H)

attribute [coe] toVectorMeasure

instance instCoeVectorMeasure : Coe (SpectralMeasure α H) (VectorMeasure α (H →Lₚₜ[ℂ] H)) :=
  ⟨toVectorMeasure⟩

/-- The projection of a set. -/
def toFun (A : Set α) : H →L[ℂ] H := (toUniformConvergenceCLM _ _ _).symm (μS.toVectorMeasure A)

instance instCoeFun : CoeFun (SpectralMeasure α H) fun _ ↦ Set α → H →L[ℂ] H := ⟨toFun⟩

/-- Spectral measures with the same projections of measurable sets are equal. -/
@[ext]
lemma ext {μS νS : SpectralMeasure α H} (h : ∀ A, MeasurableSet A → μS A = νS A) : μS = νS := by
  have h' : μS.toVectorMeasure = νS.toVectorMeasure := VectorMeasure.ext h
  cases μS
  cases νS
  cases h'
  rfl

lemma isStarProjection (A : Set α) : IsStarProjection (μS A) := μS.isStarProjection' A

@[simp]
lemma univ : μS univ = 1 := μS.univ'

@[simp]
lemma empty : μS ∅ = 0 := by simp [toFun]

lemma not_measurable {A : Set α} (hA : ¬MeasurableSet A) : μS A = 0 := by
  simp [toFun, VectorMeasure.not_measurable _ hA]

lemma of_union {A B : Set α} (h : Disjoint A B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μS (A ∪ B) = μS A + μS B := by
  simp [toFun, VectorMeasure.of_union h hA hB]

/-- The projections of disjoint sets add up at every vector. -/
lemma hasSum_apply {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n)) (h : Pairwise (Disjoint on A))
    (x : H) : HasSum (fun n ↦ μS (A n) x) (μS (⋃ n, A n) x) :=
  (μS.m_iUnion hA h).mapL (PointwiseConvergenceCLM.evalCLM _ H x)

/-- The probability of an outcome in `B` is the expectation value of the projection `μS B`. -/
lemma norm_sq_apply (B : Set α) (x : H) : ‖μS B x‖ ^ 2 = RCLike.re ⟪x, μS B x⟫_ℂ := by
  simp [apply_norm_sq_eq_inner_adjoint_right, ← star_eq_adjoint, ← mul_def,
    (μS.isStarProjection B).isSelfAdjoint.star_eq, (μS.isStarProjection B).isIdempotentElem.eq]

/-- The probabilities `‖μS A x‖²` of disjoint sets add up. -/
lemma hasSum_norm_sq (x : H) {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n))
    (h : Pairwise (Disjoint on A)) :
    HasSum (fun n ↦ ‖μS (A n) x‖ ^ 2) (‖μS (⋃ n, A n) x‖ ^ 2) := by
  simpa [norm_sq_apply] using ((μS.hasSum_apply hA h x).mapL (innerSL ℂ x)).mapL RCLike.reCLM

/-!
## B. Composition
-/

@[simp]
lemma comp_self (A : Set α) : μS A ∘L μS A = μS A := (μS.isStarProjection A).isIdempotentElem

lemma comp_of_disjoint
    {A B : Set α} (h : Disjoint A B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μS A ∘L μS B = 0 := by
  suffices μS A ∘L μS (A ∪ B) = μS A by simp_all [μS.of_union]
  refine (IsStarProjection.sub_iff_mul_eq_left (μS.isStarProjection A)
    (μS.isStarProjection (A ∪ B))).mp ?_
  simpa [μS.of_union h hA hB] using μS.isStarProjection B

lemma comp_eq_of_inter {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μS A ∘L μS B = μS (A ∩ B) := by
  nth_rw 1 [← inter_union_sdiff B A, ← inter_union_sdiff A B]
  simp only [μS.of_union, hA.inter hB, hB.inter hA, hA.diff hB, hB.diff hA,
    disjoint_sdiff_inter.symm, add_comp, comp_add]
  rw [inter_comm B A, μS.comp_of_disjoint disjoint_sdiff_inter (hA.diff hB) (hA.inter hB),
    inter_comm A B, μS.comp_of_disjoint disjoint_sdiff_inter.symm (hB.inter hA) (hB.diff hA)]
  simp [μS.comp_of_disjoint disjoint_sdiff_sdiff (hA.diff hB) (hB.diff hA)]

lemma commute (A B : Set α) : Commute (μS A) (μS B) := by
  by_cases hAB : MeasurableSet A ∧ MeasurableSet B
  · simp [commute_iff_eq, mul_def, comp_eq_of_inter, hAB, inter_comm]
  · rcases not_and_or.mp hAB with hA | hB <;> simp [μS.not_measurable, *]

/-!
## C. The measure of a vector
-/

/-- The probability `‖μS A x‖²` to measure a value in `A` in the normalized state `x`. -/
def measure (x : H) : Measure α :=
  Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (‖μS A x‖ ^ 2)) (by simp) (by
    intro A hA h
    rw [← (μS.hasSum_norm_sq x hA h).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (by intro; positivity) (μS.hasSum_norm_sq x hA h).summable])

@[simp]
lemma measure_apply (x : H) {A : Set α} (hA : MeasurableSet A) :
    μS.measure x A = ENNReal.ofReal (‖μS A x‖ ^ 2) :=
  Measure.ofMeasurable_apply _ hA

instance (x : H) : IsFiniteMeasure (μS.measure x) :=
  ⟨by simp⟩

@[simp]
lemma measure_real_apply (x : H) {A : Set α} (hA : MeasurableSet A) :
    (μS.measure x).real A = ‖μS A x‖ ^ 2 := by
  simp [measureReal_def, hA]

/-- The measure of `x` has total mass `‖x‖²`. -/
lemma measure_real_univ (x : H) : (μS.measure x).real Set.univ = ‖x‖ ^ 2 := by
  simp

/-- The measure of a unit vector is a probability measure. -/
lemma isProbabilityMeasure_measure {x : H} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (μS.measure x) := by
  simp [isProbabilityMeasure_iff_real, hx]

/-!
## D. The spectral measure of a Hilbert basis
-/

/-- The spectral measure `A ↦ ∑_{i ∈ A} |bᵢ⟩⟨bᵢ|` of a Hilbert basis `bᵢ`. The projection of `A` is
  the projection onto the closed span of the `bᵢ` with `i ∈ A`. -/
def ofHilbertBasis (b : HilbertBasis ι ℂ H) : SpectralMeasure ι H where
  measureOf' A := toUniformConvergenceCLM _ _ _
    (Submodule.span ℂ (b '' A)).topologicalClosure.starProjection
  empty' := by simp
  not_measurable' A hA := (hA (.of_discrete)).elim
  m_iUnion' A _ h := by
    refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr ?_
    intro x
    simp only [sum_apply]
    exact ((Set.unionEqSigmaOfDisjoint h).symm.hasSum_iff.mpr
      (b.hasSum_starProjection (⋃ n, A n) x)).sigma (by intro n; exact b.hasSum_starProjection _ x)
  isStarProjection' A := by simp
  univ' := by simp [b.dense_span, Submodule.starProjection_top']

/-- A single index projects onto the basis vector `bᵢ`. -/
@[simp]
lemma ofHilbertBasis_singleton_apply (b : HilbertBasis ι ℂ H) (i : ι) (x : H) :
    ofHilbertBasis b {i} x = ⟪b i, x⟫_ℂ • b i :=
  ((b.hasSum_starProjection {i} x).unique (hasSum_fintype _)).trans (by simp)

/-- The measure of `x` gives `{i}` the mass `|⟪bᵢ, x⟫|²`. -/
lemma measure_ofHilbertBasis_singleton (b : HilbertBasis ι ℂ H) (i : ι) (x : H) :
    ((ofHilbertBasis b).measure x).real {i} = ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  simp [norm_smul, b.orthonormal.1 i]

TODO "Construct the self-adjoint operator `∫ λ dμS(λ)` of a spectral measure `μS` on `ℝ`."

TODO "Prove the spectral theorem: every self-adjoint operator is `∫ λ dμS(λ)` for exactly one
  `SpectralMeasure` `μS` on `ℝ`."

end SpectralMeasure

end
