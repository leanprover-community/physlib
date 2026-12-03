/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Krystian Nowakowski
-/

module

public import PhyslibAlpha.SpectralTheory.Port.Algebra.Star.StarProjection
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.Adjoint
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.ExtInner
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.PVM.VectorMeasureIntegral
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.VectorMeasure.PointwiseConvergence
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.PreVariation
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Bornology.Basic

/-!
# Projection-Valued Measures

This file defines resolutions of the identity on a measurable space, the associated scalar complex
measures obtained by pairing with vectors and the simple-function spectral calculus.

## Main definitions

- `MeasureTheory.ResolutionOfIdentity`
- `MeasureTheory.ProjectionValuedMeasure`
- `ResolutionOfIdentity.toComplexMeasure`
- `ResolutionOfIdentity.simpleFuncCalculus`
- `ResolutionOfIdentity.simpleFuncKernel`

## Main statements

- `ResolutionOfIdentity.apply_eq_zero_of_subset`, `ResolutionOfIdentity.apply_union_eq_zero`,
  `ResolutionOfIdentity.apply_diff_of_apply_eq_zero`: null sets of a resolution of the identity
  are hereditary, closed under unions and can be cut away.

## References

This file is adapted from the `SpectralThm` development of Oliver Butterley and Yoh Tanimoto.

## Pin `v4.34.1`

The null-set lemmas `apply_eq_zero_of_subset`, `apply_union_eq_zero` and
`apply_diff_of_apply_eq_zero` are additions of the pin, from or4nge19/DeSitterObservers.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/MeasureTheory/PVM/ProjectionValuedMeasure.lean`, with the author's permission.
-/

@[expose] public noncomputable section
namespace MeasureTheory

open MeasureTheory
open scoped BigOperators Function InnerProductSpace ENNReal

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
    IsStarProjection ((ContinuousLinearMap.toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm (measureOf' s))
  /-- The whole space is sent to the identity. -/
  univ' : (ContinuousLinearMap.toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm (measureOf' Set.univ) = 1

/-- The projection attached to a set. -/
def ResolutionOfIdentity.toFun (E : ResolutionOfIdentity α H) (s : Set α) : H →L[ℂ] H :=
  (ContinuousLinearMap.toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm (E.toVectorMeasure s)

/-- The projection attached to a set is the value of the underlying vector measure.

Not a `simp` lemma: `E s` is the normal form downstream and the underlying vector measure should
surface only where the measure-theoretic API is actually being used. -/
theorem ResolutionOfIdentity.toFun_eq (E : ResolutionOfIdentity α H) (s : Set α) :
    E.toFun s = (ContinuousLinearMap.toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm (E.toVectorMeasure s) :=
  rfl

instance : CoeFun (ResolutionOfIdentity α H) (fun _ => Set α → H →L[ℂ] H) :=
  ⟨ResolutionOfIdentity.toFun⟩

theorem ResolutionOfIdentity.isStarProjection (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) :
    IsStarProjection (E s) :=
  E.isStarProjection' s hs

theorem ResolutionOfIdentity.selfAdjoint (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) :
    IsSelfAdjoint (E s) :=
  (E.isStarProjection s hs).isSelfAdjoint

theorem ResolutionOfIdentity.empty (E : ResolutionOfIdentity α H) :
    E ∅ = 0 := by
  rw [E.toFun_eq, E.toVectorMeasure.empty]
  rfl

theorem ResolutionOfIdentity.not_measurable (E : ResolutionOfIdentity α H) {s : Set α}
    (hs : ¬MeasurableSet s) :
    E s = 0 := by
  rw [E.toFun_eq, E.toVectorMeasure.not_measurable hs]
  rfl

theorem ResolutionOfIdentity.univ (E : ResolutionOfIdentity α H) :
    E Set.univ = 1 :=
  E.univ'

/-- A resolution of the identity is finitely additive on disjoint measurable sets. -/
theorem ResolutionOfIdentity.union_of_disjoint (E : ResolutionOfIdentity α H) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    E (s ∪ t) = E s + E t := by
  rw [E.toFun_eq, E.toVectorMeasure.of_union hst hs ht]
  rfl

/-- Disjoint sets are sent to orthogonal projections.

This is not an axiom.  If `s` and `t` are disjoint then `E s + E t = E (s ∪ t)` is itself a
projection and a sum of star projections is a star projection exactly when the two are
orthogonal (`IsStarProjection.add_iff_mul_eq_zero`). -/
theorem ResolutionOfIdentity.mul_eq_zero_of_disjoint (E : ResolutionOfIdentity α H)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    E s * E t = 0 := by
  have : HasUniqueDiv (H →L[ℂ] H) := .of_isTorsionFree ℂ _
  exact (IsStarProjection.add_iff_mul_eq_zero
      (E.isStarProjection _ hs) (E.isStarProjection _ ht)).mp
    (E.union_of_disjoint hs ht hst ▸ E.isStarProjection _ (hs.union ht))

/-- Multiplicativity is a theorem, not an axiom.

Splitting `s` and `t` along `s ∩ t` and expanding, every cross term pairs two disjoint sets and
so vanishes by `ResolutionOfIdentity.mul_eq_zero_of_disjoint`. -/
theorem ResolutionOfIdentity.inter (E : ResolutionOfIdentity α H) {s t : Set α}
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

/-- Complementation is a theorem, not an axiom, given only that the total mass is `1`. -/
theorem ResolutionOfIdentity.compl (E : ResolutionOfIdentity α H) (s : Set α)
    (hs : MeasurableSet s) :
    E sᶜ = 1 - E s := by
  have h := E.union_of_disjoint hs hs.compl disjoint_compl_right
  rw [Set.union_compl_self, E.univ] at h
  rw [h]; abel

theorem ResolutionOfIdentity.union (E : ResolutionOfIdentity α H) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    E (s ∪ t) = E s + E t - E (s ∩ t) := by
  calc
    E (s ∪ t) = 1 - E ((s ∪ t)ᶜ) := by
      rw [E.compl (s ∪ t) (hs.union ht)]
      abel
    _ = 1 - E (sᶜ ∩ tᶜ) := by simp
    _ = 1 - (E sᶜ * E tᶜ) := by rw [E.inter (hs.compl) (ht.compl)]
    _ = 1 - ((1 - E s) * (1 - E t)) := by rw [E.compl s hs, E.compl t ht]
    _ = E s + E t - E s * E t := by noncomm_ring
    _ = E s + E t - E (s ∩ t) := by rw [E.inter hs ht]

theorem ResolutionOfIdentity.mul_eq_left_of_subset (E : ResolutionOfIdentity α H)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    E s * E t = E s := by
  calc
    E s * E t = E (s ∩ t) := by rw [E.inter hs ht]
    _ = E s := by simp [Set.inter_eq_left.mpr hst]

/-- Subsets of null sets are null: `E(s) = E(s) E(N) = 0`. -/
theorem ResolutionOfIdentity.apply_eq_zero_of_subset (E : ResolutionOfIdentity α H)
    {s N : Set α} (hs : MeasurableSet s) (hN : MeasurableSet N) (hsN : s ⊆ N) (hEN : E N = 0) :
    E s = 0 := by
  rw [← E.mul_eq_left_of_subset hs hN hsN, hEN, mul_zero]

/-- Unions of null sets are null: `E(s ∪ t) = E(s) + E(t) - E(s) E(t)`. -/
theorem ResolutionOfIdentity.apply_union_eq_zero (E : ResolutionOfIdentity α H) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hEs : E s = 0) (hEt : E t = 0) :
    E (s ∪ t) = 0 := by
  rw [E.union hs ht, E.inter hs ht, hEs, hEt, zero_mul, sub_zero, add_zero]

/-- Null sets can be cut away: if `E(N) = 0`, then `E(s \ N) = E(s)`, since
`E(s) = E(s \ N) + E(s) E(N)`. -/
theorem ResolutionOfIdentity.apply_diff_of_apply_eq_zero (E : ResolutionOfIdentity α H)
    {s N : Set α} (hs : MeasurableSet s) (hN : MeasurableSet N) (hEN : E N = 0) :
    E (s \ N) = E s := by
  have h := E.union_of_disjoint (hs.diff hN) (hs.inter hN)
    (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right)
  rw [Set.sdiff_union_inter, E.inter hs hN, hEN, mul_zero, add_zero] at h
  exact h.symm

theorem ResolutionOfIdentity.iUnion_apply (E : ResolutionOfIdentity α H) (s : ℕ → Set α)
    (hs : ∀ n, MeasurableSet (s n)) (hdisj : Pairwise (Disjoint on s))
    (x : H) :
    HasSum (fun n => E (s n) x) (E (⋃ n, s n) x) :=
  PointwiseConvergenceCLM.hasSum_iff.mp
    (E.toVectorMeasure.hasSum_of_disjoint_iUnion hs hdisj) x


/-- A resolution of the identity indexed by measurable sets. It extends to all sets by sending
nonmeasurable sets to `0`. -/
structure MeasurableResolutionOfIdentity (α : Type*) [MeasurableSpace α] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The projection attached to a measurable set. -/
  toFun : {s : Set α // MeasurableSet s} → H →L[ℂ] H
  /-- Measurable sets are sent to orthogonal projections. -/
  isStarProjection' : ∀ s, IsStarProjection (toFun s)
  /-- The empty set is sent to the zero projection. -/
  empty' : toFun ⟨∅, MeasurableSet.empty⟩ = 0
  /-- The whole space is sent to the identity. -/
  univ' : toFun ⟨Set.univ, MeasurableSet.univ⟩ = 1
  /-- Countable disjoint unions are sent to strongly summable series of projections. -/
  iUnion_apply' : ∀ s : ℕ → {s : Set α // MeasurableSet s},
    Pairwise (Disjoint on fun n ↦ (s n).1) →
      ∀ x : H,
        HasSum (fun n => toFun (s n) x)
          (toFun ⟨⋃ n, (s n).1, MeasurableSet.iUnion fun n ↦ (s n).2⟩ x)

instance : CoeFun (MeasurableResolutionOfIdentity α H)
    (fun _ => {s : Set α // MeasurableSet s} → H →L[ℂ] H) :=
  ⟨MeasurableResolutionOfIdentity.toFun⟩

/-- Extend a measurable-set-indexed resolution of the identity to all sets by sending
nonmeasurable sets to `0`. -/
noncomputable def MeasurableResolutionOfIdentity.toResolutionOfIdentity
    (E : MeasurableResolutionOfIdentity α H) :
    ResolutionOfIdentity α H where
  __ := open Classical in
    MeasureTheory.VectorMeasure.ofPointwiseCLM
      (fun s => if hs : MeasurableSet s then E ⟨s, hs⟩ else 0)
      (by simpa using E.empty')
      (fun s hs => by simp [hs])
      (fun s hs hdisj x => by
        have := E.iUnion_apply' (fun n ↦ ⟨s n, hs n⟩) hdisj x
        simpa [hs, MeasurableSet.iUnion hs] using this)
  isStarProjection' s hs := by
    classical
    simpa [hs] using E.isStarProjection' ⟨s, hs⟩
  univ' := by
    classical
    simpa using E.univ'

open Classical in
/-- The extension of a measurable-set-indexed resolution of the identity, unfolded. -/
@[simp]
theorem MeasurableResolutionOfIdentity.toResolutionOfIdentity_toFun
    (E : MeasurableResolutionOfIdentity α H) (s : Set α) :
    E.toResolutionOfIdentity.toFun s = if hs : MeasurableSet s then E ⟨s, hs⟩ else 0 :=
  rfl

/-- Restrict a resolution of the identity to measurable sets. -/
abbrev ResolutionOfIdentity.toMeasurable
    (E : ResolutionOfIdentity α H) :
    MeasurableResolutionOfIdentity α H where
  toFun s := E.toFun s.1
  isStarProjection' s := E.isStarProjection' s.1 s.2
  empty' := E.empty
  univ' := E.univ
  iUnion_apply' s hdisj x := by
    simpa using E.iUnion_apply (fun n ↦ (s n).1) (fun n ↦ (s n).2) hdisj x

theorem MeasurableResolutionOfIdentity.toResolutionOfIdentity_apply
    (E : MeasurableResolutionOfIdentity α H) (s : Set α) (hs : MeasurableSet s) :
    E.toResolutionOfIdentity.toFun s = E ⟨s, hs⟩ := by
  classical
  simp [hs]

@[simp]
lemma ResolutionOfIdentity.toMeasurable_apply
    (E : ResolutionOfIdentity α H) (s : {s : Set α // MeasurableSet s}) :
    E.toMeasurable s = E.toFun s.1 :=
  rfl

@[ext]
theorem MeasurableResolutionOfIdentity.ext
    {E F : MeasurableResolutionOfIdentity α H}
    (h : ∀ s, E s = F s) : E = F := by
  cases E; cases F
  simp only [mk.injEq]
  exact funext h

theorem MeasurableResolutionOfIdentity.toResolutionOfIdentity_toMeasurable_apply
    (E : MeasurableResolutionOfIdentity α H) (s : {s : Set α // MeasurableSet s}) :
    E.toResolutionOfIdentity.toMeasurable s = E s := by
  simpa using E.toResolutionOfIdentity_apply s.1 s.2

@[simp]
theorem MeasurableResolutionOfIdentity.toResolutionOfIdentity_toMeasurable
    (E : MeasurableResolutionOfIdentity α H) :
    E.toResolutionOfIdentity.toMeasurable = E := by
  apply MeasurableResolutionOfIdentity.ext
  intro s
  exact E.toResolutionOfIdentity_toMeasurable_apply s

theorem ResolutionOfIdentity.toMeasurable_toResolutionOfIdentity_apply
    (E : ResolutionOfIdentity α H) (s : Set α) :
    E.toMeasurable.toResolutionOfIdentity.toFun s = E.toFun s := by
  by_cases hs : MeasurableSet s
  · simpa using MeasurableResolutionOfIdentity.toResolutionOfIdentity_apply E.toMeasurable s hs
  · classical
    simp [hs, E.not_measurable hs]

/-- A projection-valued measure, expressed as a resolution of the identity. -/
abbrev ProjectionValuedMeasure (α : Type*) [MeasurableSpace α] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  ResolutionOfIdentity α H


namespace MeasurableResolutionOfIdentity

variable {β : Type*} [MeasurableSpace β]

/-- Push forward a measurable-set-indexed resolution of the identity along a measurable map. -/
noncomputable def map (E : MeasurableResolutionOfIdentity α H) (f : α → β)
    (hf : Measurable f) : MeasurableResolutionOfIdentity β H where
  toFun s := E ⟨f ⁻¹' s.1, hf s.2⟩
  isStarProjection' s := E.isStarProjection' ⟨f ⁻¹' s.1, hf s.2⟩
  empty' := by
    simpa using E.empty'
  univ' := by
    simpa using E.univ'
  iUnion_apply' s hdisj x := by
    let s' : ℕ → {s : Set α // MeasurableSet s} := fun n ↦ ⟨f ⁻¹' (s n).1, hf (s n).2⟩
    have hdisj' : Pairwise (Disjoint on fun n ↦ (s' n).1) := by
      intro i j hij
      exact (hdisj hij).preimage f
    simpa [s', Set.preimage_iUnion] using E.iUnion_apply' s' hdisj' x

@[simp]
lemma map_apply (E : MeasurableResolutionOfIdentity α H) (f : α → β)
    (hf : Measurable f) (s : {s : Set β // MeasurableSet s}) :
    E.map f hf s = E ⟨f ⁻¹' s.1, hf s.2⟩ :=
  rfl

end MeasurableResolutionOfIdentity

namespace ResolutionOfIdentity

variable {β : Type*} [MeasurableSpace β]

/-- Push forward a resolution of the identity along a measurable map. -/
noncomputable def map (E : ResolutionOfIdentity α H) (f : α → β)
    (hf : Measurable f) : ResolutionOfIdentity β H :=
  (E.toMeasurable.map f hf).toResolutionOfIdentity

@[simp]
theorem map_apply (E : ResolutionOfIdentity α H) (f : α → β) (hf : Measurable f)
    (s : Set β) (hs : MeasurableSet s) :
    E.map f hf s = E (f ⁻¹' s) := by
  simpa [ResolutionOfIdentity.map] using
    MeasurableResolutionOfIdentity.toResolutionOfIdentity_apply (E.toMeasurable.map f hf) s hs

theorem map_apply_of_not_measurable (E : ResolutionOfIdentity α H) (f : α → β) (hf : Measurable f)
    {s : Set β} (hs : ¬MeasurableSet s) :
    E.map f hf s = 0 := by
  simp [ResolutionOfIdentity.map, hs]

end ResolutionOfIdentity

theorem ResolutionOfIdentity.iUnion_inner_hasSum (E : ResolutionOfIdentity α H)
    (s : ℕ → Set α) (hs : ∀ n, MeasurableSet (s n)) (hdisj : Pairwise (Disjoint on s))
    (x y : H) :
    HasSum (fun n => ⟪x, E (s n) y⟫_ℂ) (⟪x, E (⋃ n, s n) y⟫_ℂ) := by
  simpa [innerSL_apply_apply] using (E.iUnion_apply s hs hdisj y).mapL (innerSL ℂ x)

theorem ResolutionOfIdentity.finset_sum_apply (E : ResolutionOfIdentity α H)
    {ι : Type*} (s : ι → Set α) (t : Finset ι)
    (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hdisj : Set.PairwiseDisjoint (↑t : Set ι) s) (x : H) :
    (∑ i ∈ t, E (s i)) x = E (⋃ i ∈ t, s i) x := by
  classical
  revert hs hdisj
  refine Finset.induction_on t ?_ ?_
  · intro hs hdisj
    simp [E.empty]
  · intro a t ha hrec hs hdisj
    have hsa : MeasurableSet (s a) := hs a (by simp)
    have hst : ∀ i ∈ t, MeasurableSet (s i) := fun i hi ↦ hs i (by simp [hi])
    have hdisjt : Set.PairwiseDisjoint (↑t : Set ι) s := by
      intro i hit j hjt hij
      exact hdisj (by simp [hit]) (by simp [hjt]) hij
    have hmeasUnion : MeasurableSet (⋃ i ∈ t, s i) :=
      Finset.measurableSet_biUnion t hst
    have hdisjUnion : Disjoint (s a) (⋃ i ∈ t, s i) := by
      refine Set.disjoint_iUnion_right.2 ?_
      intro i
      refine Set.disjoint_iUnion_right.2 ?_
      intro hit
      exact hdisj (by simp) (by simp [hit]) (by
        intro h
        exact ha (h ▸ hit))
    calc
      (∑ i ∈ insert a t, E (s i)) x
        = (E (s a) + ∑ i ∈ t, E (s i)) x := by simp [ha]
      _ = (E (s a) + E (⋃ i ∈ t, s i)) x := by
        simpa [add_apply] using
          congrArg (fun z : H => E (s a) x + z) (hrec hst hdisjt)
      _ = E (s a ∪ ⋃ i ∈ t, s i) x := by
        rw [(E.union_of_disjoint hsa hmeasUnion hdisjUnion).symm]
      _ = E (⋃ i ∈ insert a t, s i) x := by simp

theorem ResolutionOfIdentity.norm_apply_le (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) (x : H) :
    ‖E s x‖ ≤ ‖x‖ := by
  obtain ⟨_, hp⟩ := isStarProjection_iff_eq_starProjection_range.mp (E.isStarProjection s hs)
  rw [hp]
  exact Submodule.norm_starProjection_apply_le _ _

theorem ResolutionOfIdentity.re_inner_apply_eq_norm_sq (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) (x : H) :
    RCLike.re ⟪x, E s x⟫_ℂ = ‖E s x‖ ^ 2 := by
  let T : H →L[ℂ] H := E s
  have hT : T.IsSymmetricProjection :=
    ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp (E.isStarProjection s hs)
  calc
    RCLike.re ⟪x, T x⟫_ℂ = RCLike.re ⟪x, star T x⟫_ℂ := by
      rw [(E.selfAdjoint s hs).star_eq]
    _ = RCLike.re ⟪T x, x⟫_ℂ := by
      exact congrArg RCLike.re (ContinuousLinearMap.star_inner_right T x x)
    _ = ‖T x‖ ^ 2 := by
      have hidem : T (T x) = T x := by
        simpa [mul_apply_eq_comp] using congrArg (fun S : H →ₗ[ℂ] H => S x)
          hT.isIdempotentElem.eq
      calc
        RCLike.re ⟪T x, x⟫_ℂ = RCLike.re ⟪T (T x), x⟫_ℂ := by rw [hidem]
        _ = RCLike.re ⟪T x, T x⟫_ℂ := by
          simpa using congrArg RCLike.re (hT.isSymmetric (T x) x)
        _ = ‖T x‖ ^ 2 := inner_self_eq_norm_sq _

theorem ResolutionOfIdentity.inner_apply_eq_inner_apply_apply (E : ResolutionOfIdentity α H)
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

theorem ResolutionOfIdentity.finpartition_norm_sq_sum_eq (E : ResolutionOfIdentity α H)
    {s : Set α} (hs : MeasurableSet s)
    (P : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet)) (x : H) :
    ∑ p ∈ P.parts, ‖E p x‖ ^ 2 = ‖E s x‖ ^ 2 := by
  have hdisj :
      Set.PairwiseDisjoint (↑P.parts : Set {t : Set α // MeasurableSet t})
        (fun p => (p : Set α)) := by
    intro p hp q hq hpq
    have hpq' : Disjoint p q := P.disjoint hp hq hpq
    change Disjoint (↑p : Set α) ↑q
    rw [Set.disjoint_iff_inter_eq_empty]
    simpa using congrArg Subtype.val hpq'.eq_bot
  have hsum :
      (∑ p ∈ P.parts, E (p : Set α)) x = E s x := by
    calc
      (∑ p ∈ P.parts, E (p : Set α)) x
        = E (⋃ p ∈ P.parts, (p : Set α)) x :=
          E.finset_sum_apply (fun p : {t : Set α // MeasurableSet t} => (p : Set α))
            P.parts (fun p _ => p.2) hdisj x
      _ = E s x := by
        have hBiUnion :
            (((P.parts.sup fun p : {t : Set α // MeasurableSet t} => p : Subtype MeasurableSet) :
              Subtype MeasurableSet) : Set α) = ⋃ p ∈ P.parts, (p : Set α) := by
          classical
          refine P.parts.induction_on (by simp) ?_
          intro a t ha h
          simp [Finset.sup_insert, ← h]
        have hUnion : s = ⋃ p ∈ P.parts, (p : Set α) := by
          calc
            s = ↑(P.parts.sup id) := by
              simpa using congrArg Subtype.val P.sup_parts.symm
            _ = ⋃ p ∈ P.parts, (p : Set α) := hBiUnion
        exact congrArg (fun t : Set α => E t x) hUnion.symm
  have hinner :
      ∑ p ∈ P.parts, ⟪x, E (p : Set α) x⟫_ℂ = ⟪x, E s x⟫_ℂ := by
    rw [← inner_sum]
    simpa using congrArg (fun z : H => ⟪x, z⟫_ℂ) hsum
  have hre := congrArg (RCLike.reCLM : ℂ →L[ℝ] ℝ) hinner
  have hterm : ∀ p : {t : Set α // MeasurableSet t}, RCLike.re ⟪x, E p x⟫_ℂ = ‖E p x‖ ^ 2 := by
    intro p
    simpa using E.re_inner_apply_eq_norm_sq (p : Set α) p.2 x
  calc
    ∑ p ∈ P.parts, ‖E p x‖ ^ 2 = ∑ p ∈ P.parts, RCLike.re ⟪x, E p x⟫_ℂ := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      exact (hterm p).symm
    _ = RCLike.reCLM (∑ p ∈ P.parts, ⟪x, E p x⟫_ℂ) := by simp
    _ = RCLike.re ⟪x, E s x⟫_ℂ := by simpa using hre
    _ = ‖E s x‖ ^ 2 := E.re_inner_apply_eq_norm_sq s hs x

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

/-- A spectral projection is determined by all scalar complex measures on that event. -/
theorem ResolutionOfIdentity.apply_eq_of_forall_toComplexMeasure_apply
    {E F : ResolutionOfIdentity α H} {s : Set α}
    (h : ∀ x y : H, E.toComplexMeasure x y s = F.toComplexMeasure x y s) :
    E s = F s := by
  apply ContinuousLinearMap.ext_inner
  intro x y
  simpa [ResolutionOfIdentity.toComplexMeasure_apply] using h x y

theorem ResolutionOfIdentity.star_toComplexMeasure_apply (E : ResolutionOfIdentity α H)
    (x y : H) (s : Set α) :
    star (E.toComplexMeasure x y s) = E.toComplexMeasure y x s := by
  by_cases hs : MeasurableSet s
  · rw [ResolutionOfIdentity.toComplexMeasure_apply, ResolutionOfIdentity.toComplexMeasure_apply]
    calc
      star ⟪x, E s y⟫_ℂ = ⟪E s y, x⟫_ℂ := inner_conj_symm _ _
      _ = ⟪y, star (E s) x⟫_ℂ := by
            exact (ContinuousLinearMap.star_inner_right (E s) y x).symm
      _ = ⟪y, E s x⟫_ℂ := by
            rw [(E.selfAdjoint s hs).star_eq]
  · rw [ResolutionOfIdentity.toComplexMeasure_apply, ResolutionOfIdentity.toComplexMeasure_apply,
      E.not_measurable hs]
    simp

theorem ResolutionOfIdentity.toComplexMeasure_self_apply (E : ResolutionOfIdentity α H)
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

theorem ResolutionOfIdentity.toComplexMeasure_map_apply {β : Type*} [MeasurableSpace β]
    (E : ResolutionOfIdentity α H) (f : α → β) (hf : Measurable f) (x y : H)
    (s : Set β) (hs : MeasurableSet s) :
    (E.map f hf).toComplexMeasure x y s = E.toComplexMeasure x y (f ⁻¹' s) := by
  simp [ResolutionOfIdentity.toComplexMeasure_apply, ResolutionOfIdentity.map_apply, hs]

theorem ResolutionOfIdentity.toComplexMeasure_add_left (E : ResolutionOfIdentity α H)
    (x₁ x₂ y : H) :
    E.toComplexMeasure (x₁ + x₂) y = E.toComplexMeasure x₁ y + E.toComplexMeasure x₂ y := by
  ext s hs
  simp [ResolutionOfIdentity.toComplexMeasure_apply, inner_add_left]

theorem ResolutionOfIdentity.toComplexMeasure_add_right (E : ResolutionOfIdentity α H)
    (x y₁ y₂ : H) :
    E.toComplexMeasure x (y₁ + y₂) = E.toComplexMeasure x y₁ + E.toComplexMeasure x y₂ := by
  ext s hs
  simp [ResolutionOfIdentity.toComplexMeasure_apply, inner_add_right]

theorem ResolutionOfIdentity.toComplexMeasure_smul_left (E : ResolutionOfIdentity α H)
    (c : ℂ) (x y : H) :
    E.toComplexMeasure (c • x) y = starRingEnd ℂ c • E.toComplexMeasure x y := by
  ext s hs
  simp [ResolutionOfIdentity.toComplexMeasure_apply, inner_smul_left]

theorem ResolutionOfIdentity.toComplexMeasure_smul_right (E : ResolutionOfIdentity α H)
    (c : ℂ) (x y : H) :
    E.toComplexMeasure x (c • y) = c • E.toComplexMeasure x y := by
  ext s hs
  simp [ResolutionOfIdentity.toComplexMeasure_apply, inner_smul_right]

theorem ResolutionOfIdentity.toComplexMeasure_apply_eventProjection_left
    (E : ResolutionOfIdentity α H) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (x y : H) :
    E.toComplexMeasure (E s x) y t = E.toComplexMeasure x y (s ∩ t) := by
  have hp := E.isStarProjection s hs
  calc
    E.toComplexMeasure (E s x) y t = ⟪E s x, E t y⟫_ℂ := by
      rw [ResolutionOfIdentity.toComplexMeasure_apply]
    _ = ⟪x, star (E s) (E t y)⟫_ℂ := by
          exact (ContinuousLinearMap.star_inner_right (E s) x (E t y)).symm
    _ = ⟪x, E s (E t y)⟫_ℂ := by rw [hp.isSelfAdjoint.star_eq]
    _ = ⟪x, E (s ∩ t) y⟫_ℂ := by
          rw [← mul_apply_eq_comp, E.inter hs ht]
    _ = E.toComplexMeasure x y (s ∩ t) := by
          rw [ResolutionOfIdentity.toComplexMeasure_apply]

theorem ResolutionOfIdentity.toComplexMeasure_apply_eventProjection_right
    (E : ResolutionOfIdentity α H) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (x y : H) :
    E.toComplexMeasure x (E s y) t = E.toComplexMeasure x y (t ∩ s) := by
  calc
    E.toComplexMeasure x (E s y) t = ⟪x, E t (E s y)⟫_ℂ := by
      rw [ResolutionOfIdentity.toComplexMeasure_apply]
    _ = ⟪x, E (t ∩ s) y⟫_ℂ := by
      rw [← mul_apply_eq_comp, E.inter ht hs]
    _ = E.toComplexMeasure x y (t ∩ s) := by
      rw [ResolutionOfIdentity.toComplexMeasure_apply]

theorem ResolutionOfIdentity.toComplexMeasure_eventProjection_left
    (E : ResolutionOfIdentity α H) {s : Set α} (hs : MeasurableSet s) (x y : H) :
    E.toComplexMeasure (E s x) y = (E.toComplexMeasure x y).restrict s := by
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht,
    E.toComplexMeasure_apply_eventProjection_left hs ht]
  simp [Set.inter_comm]

theorem ResolutionOfIdentity.toComplexMeasure_eventProjection_right
    (E : ResolutionOfIdentity α H) {s : Set α} (hs : MeasurableSet s) (x y : H) :
    E.toComplexMeasure x (E s y) = (E.toComplexMeasure x y).restrict s := by
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht,
    E.toComplexMeasure_apply_eventProjection_right hs ht]

theorem ResolutionOfIdentity.toComplexMeasure_self_variation_apply
    (E : ResolutionOfIdentity α H) (x : H) (s : Set α) (hs : MeasurableSet s) :
    MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x) s =
      ENNReal.ofReal (‖E s x‖ ^ 2) := by
  apply le_antisymm
  · rw [MeasureTheory.VectorMeasure.variation, MeasureTheory.preVariation,
      MeasureTheory.VectorMeasure.ennrealToMeasure_apply hs]
    change
      MeasureTheory.preVariationFun
        (fun t : Set α ↦ ‖E.toComplexMeasure x x t‖ₑ) s ≤
        ENNReal.ofReal (‖E s x‖ ^ 2)
    unfold MeasureTheory.preVariationFun
    rw [dite_eq_left hs]
    refine iSup_le ?_
    intro P
    calc
      ∑ p ∈ P.parts, ‖E.toComplexMeasure x x p‖ₑ
        = ∑ p ∈ P.parts, ENNReal.ofReal (‖E p x‖ ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            rw [E.toComplexMeasure_self_apply]
            calc
              ‖(Complex.ofReal (‖E p x‖ ^ 2) : ℂ)‖ₑ
                = ENNReal.ofReal ‖(Complex.ofReal (‖E p x‖ ^ 2) : ℂ)‖ := by
                    rw [(ofReal_norm _).symm]
              _ = ENNReal.ofReal (‖E p x‖ ^ 2) := by
                    simp [Complex.norm_real]
      _ = ENNReal.ofReal (∑ p ∈ P.parts, ‖E p x‖ ^ 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg]
            intro p hp
            exact sq_nonneg _
      _ = ENNReal.ofReal (‖E s x‖ ^ 2) := by
            simp [E.finpartition_norm_sq_sum_eq hs P x]
      _ ≤ ENNReal.ofReal (‖E s x‖ ^ 2) := le_rfl
  · have hnorm :=
      MeasureTheory.VectorMeasure.eNorm_measure_le_variation (E.toComplexMeasure x x) s
    calc
      ENNReal.ofReal (‖E s x‖ ^ 2)
        = ENNReal.ofReal ‖(Complex.ofReal (‖E s x‖ ^ 2) : ℂ)‖ := by
            simp [Complex.norm_real]
      _ = ‖(Complex.ofReal (‖E s x‖ ^ 2) : ℂ)‖ₑ := by
            rw [ofReal_norm]
      _ = ‖E.toComplexMeasure x x s‖ₑ := by rw [E.toComplexMeasure_self_apply]
      _ ≤ MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x) s := hnorm

theorem ResolutionOfIdentity.toComplexMeasure_self_variation_univ
    (E : ResolutionOfIdentity α H) (x : H) :
    MeasureTheory.VectorMeasure.variation (E.toComplexMeasure x x) Set.univ =
      ENNReal.ofReal (‖x‖ ^ 2) := by
  simpa [E.univ] using
    E.toComplexMeasure_self_variation_apply x Set.univ MeasurableSet.univ

theorem ResolutionOfIdentity.finpartition_toComplexMeasure_sum_norm_le
    (E : ResolutionOfIdentity α H) {s : Set α} (hs : MeasurableSet s)
    (P : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet)) (x y : H) :
    ∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖ ≤ ‖E s x‖ * ‖E s y‖ := by
  have hterm :
      ∀ p ∈ P.parts, ‖E.toComplexMeasure x y p‖ ≤ ‖E p x‖ * ‖E p y‖ := by
    intro p hp
    rw [E.toComplexMeasure_apply, E.inner_apply_eq_inner_apply_apply p p.2 x y]
    exact norm_inner_le_norm _ _
  have hsq :
      (∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖) ^ 2
        ≤ (‖E s x‖ * ‖E s y‖) ^ 2 := by
    calc
      (∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖) ^ 2
        ≤ (∑ p ∈ P.parts, ‖E p x‖ * ‖E p y‖) ^ 2 := by
          gcongr with p hp
          exact hterm p hp
      _ ≤ (∑ p ∈ P.parts, ‖E p x‖ ^ 2) * ∑ p ∈ P.parts, ‖E p y‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq P.parts (fun p => ‖E p x‖) (fun p => ‖E p y‖)
      _ = (‖E s x‖ * ‖E s y‖) ^ 2 := by
        rw [E.finpartition_norm_sq_sum_eq hs P x, E.finpartition_norm_sq_sum_eq hs P y]
        ring
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem ResolutionOfIdentity.toComplexMeasure_variation_apply_le
    (E : ResolutionOfIdentity α H) {s : Set α} (hs : MeasurableSet s) (x y : H) :
    (VectorMeasure.variation (E.toComplexMeasure x y)) s
      ≤ ENNReal.ofReal (‖E s x‖ * ‖E s y‖) := by
  rw [VectorMeasure.variation, MeasureTheory.preVariation,
    VectorMeasure.ennrealToMeasure_apply hs]
  change MeasureTheory.preVariationFun (fun t : Set α ↦ ‖E.toComplexMeasure x y t‖ₑ) s
      ≤ ENNReal.ofReal (‖E s x‖ * ‖E s y‖)
  unfold MeasureTheory.preVariationFun
  rw [dite_eq_left hs]
  refine iSup_le ?_
  intro P
  have hP := E.finpartition_toComplexMeasure_sum_norm_le hs P x y
  calc
    ∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖ₑ
      = ENNReal.ofReal (∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖) := by
          calc
            ∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖ₑ
              = ∑ p ∈ P.parts, ENNReal.ofReal ‖E.toComplexMeasure x y p‖ := by
                  refine Finset.sum_congr rfl ?_
                  intro p hp
                  exact (ofReal_norm (E.toComplexMeasure x y p)).symm
            _ = ENNReal.ofReal (∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖) := by
                  rw [ENNReal.ofReal_sum_of_nonneg]
                  intro p hp
                  exact norm_nonneg _
    _ ≤ ENNReal.ofReal (‖E s x‖ * ‖E s y‖) :=
      ENNReal.ofReal_le_ofReal hP

theorem ResolutionOfIdentity.toComplexMeasure_variation_le_self_add_self
    (E : ResolutionOfIdentity α H) (x y : H) :
    VectorMeasure.variation (E.toComplexMeasure x y) ≤
      VectorMeasure.variation (E.toComplexMeasure x x) +
        VectorMeasure.variation (E.toComplexMeasure y y) := by
  rw [MeasureTheory.Measure.le_iff]
  intro s hs
  have hmul : ‖E s x‖ * ‖E s y‖ ≤ ‖E s x‖ ^ 2 + ‖E s y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖E s x‖ - ‖E s y‖),
      norm_nonneg (E s x), norm_nonneg (E s y)]
  calc
    (VectorMeasure.variation (E.toComplexMeasure x y)) s
        ≤ ENNReal.ofReal (‖E s x‖ * ‖E s y‖) :=
          E.toComplexMeasure_variation_apply_le hs x y
    _ ≤ ENNReal.ofReal (‖E s x‖ ^ 2 + ‖E s y‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hmul
    _ = (VectorMeasure.variation (E.toComplexMeasure x x) +
          VectorMeasure.variation (E.toComplexMeasure y y)) s := by
        rw [add_apply,
          E.toComplexMeasure_self_variation_apply x s hs,
          E.toComplexMeasure_self_variation_apply y s hs]
        rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

theorem ResolutionOfIdentity.toComplexMeasure_variation_apply_eq_zero_of_left
    (E : ResolutionOfIdentity α H) {s : Set α} (hs : MeasurableSet s) {x y : H}
    (hx : (VectorMeasure.variation (E.toComplexMeasure x x)) s = 0) :
    (VectorMeasure.variation (E.toComplexMeasure x y)) s = 0 := by
  have hxnorm : ‖E s x‖ = 0 := by
    have hxofReal : ENNReal.ofReal (‖E s x‖ ^ 2) = 0 := by
      simpa [E.toComplexMeasure_self_variation_apply x s hs] using hx
    have hxnonpos : ‖E s x‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hxofReal
    have hxnonneg : 0 ≤ ‖E s x‖ := norm_nonneg _
    nlinarith
  apply le_antisymm
  · calc
      (VectorMeasure.variation (E.toComplexMeasure x y)) s
        ≤ ENNReal.ofReal (‖E s x‖ * ‖E s y‖) :=
          E.toComplexMeasure_variation_apply_le hs x y
      _ = 0 := by simp [hxnorm]
  · exact bot_le

theorem ResolutionOfIdentity.toComplexMeasure_variation_apply_eq_zero_of_right
    (E : ResolutionOfIdentity α H) {s : Set α} (hs : MeasurableSet s) {x y : H}
    (hy : (VectorMeasure.variation (E.toComplexMeasure y y)) s = 0) :
    (VectorMeasure.variation (E.toComplexMeasure x y)) s = 0 := by
  have hynorm : ‖E s y‖ = 0 := by
    have hyofReal : ENNReal.ofReal (‖E s y‖ ^ 2) = 0 := by
      simpa [E.toComplexMeasure_self_variation_apply y s hs] using hy
    have hynonpos : ‖E s y‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hyofReal
    have hynonneg : 0 ≤ ‖E s y‖ := norm_nonneg _
    nlinarith
  apply le_antisymm
  · calc
      (VectorMeasure.variation (E.toComplexMeasure x y)) s
        ≤ ENNReal.ofReal (‖E s x‖ * ‖E s y‖) :=
          E.toComplexMeasure_variation_apply_le hs x y
      _ = 0 := by simp [hynorm]
  · exact bot_le

theorem ResolutionOfIdentity.toComplexMeasure_variation_absolutelyContinuous_left
    (E : ResolutionOfIdentity α H) (x y : H) :
    VectorMeasure.variation (E.toComplexMeasure x y) ≪
      VectorMeasure.variation (E.toComplexMeasure x x) := by
  exact MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs hxs ↦
    E.toComplexMeasure_variation_apply_eq_zero_of_left hs hxs

theorem ResolutionOfIdentity.toComplexMeasure_variation_absolutelyContinuous_right
    (E : ResolutionOfIdentity α H) (x y : H) :
    VectorMeasure.variation (E.toComplexMeasure x y) ≪
      VectorMeasure.variation (E.toComplexMeasure y y) := by
  exact MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs hys ↦
    E.toComplexMeasure_variation_apply_eq_zero_of_right hs hys

theorem ResolutionOfIdentity.toComplexMeasure_variation_univ_le
    (E : ResolutionOfIdentity α H) (x y : H) :
    (VectorMeasure.variation (E.toComplexMeasure x y)) Set.univ
      ≤ ENNReal.ofReal (‖x‖ * ‖y‖) := by
  rw [VectorMeasure.variation, MeasureTheory.preVariation,
    VectorMeasure.ennrealToMeasure_apply MeasurableSet.univ]
  change MeasureTheory.preVariationFun (fun s : Set α ↦ ‖E.toComplexMeasure x y s‖ₑ) Set.univ
      ≤ ENNReal.ofReal (‖x‖ * ‖y‖)
  unfold MeasureTheory.preVariationFun
  rw [dite_eq_left MeasurableSet.univ]
  refine iSup_le ?_
  intro P
  have hP :=
    E.finpartition_toComplexMeasure_sum_norm_le MeasurableSet.univ P x y
  calc
    ∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖ₑ
      = ENNReal.ofReal (∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖) := by
          calc
            ∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖ₑ
              = ∑ p ∈ P.parts, ENNReal.ofReal ‖E.toComplexMeasure x y p‖ := by
                  refine Finset.sum_congr rfl ?_
                  intro p hp
                  exact (ofReal_norm (E.toComplexMeasure x y p)).symm
            _ = ENNReal.ofReal (∑ p ∈ P.parts, ‖E.toComplexMeasure x y p‖) := by
                  rw [ENNReal.ofReal_sum_of_nonneg]
                  intro p hp
                  exact norm_nonneg _
    _ ≤ ENNReal.ofReal (‖E Set.univ x‖ * ‖E Set.univ y‖) :=
      ENNReal.ofReal_le_ofReal hP
    _ = ENNReal.ofReal (‖x‖ * ‖y‖) := by simp [E.univ]

theorem ResolutionOfIdentity.toComplexMeasure_variation_univ_lt_top
    (E : ResolutionOfIdentity α H) (x y : H) :
    (VectorMeasure.variation (E.toComplexMeasure x y)) Set.univ < ⊤ := by
  exact lt_of_le_of_lt (E.toComplexMeasure_variation_univ_le x y) ENNReal.ofReal_lt_top

/-- The total variation of `E.toComplexMeasure x y` is finite. -/
noncomputable instance ResolutionOfIdentity.instIsFiniteMeasure_variation_toComplexMeasure
    (E : ResolutionOfIdentity α H) (x y : H) :
    IsFiniteMeasure (VectorMeasure.variation (E.toComplexMeasure x y)) :=
  ⟨E.toComplexMeasure_variation_univ_lt_top x y⟩

/-- A bounded measurable function is integrable against the variation of
`E.toComplexMeasure x y`. -/
theorem ResolutionOfIdentity.integrable_of_bounded_measurable
    {α : Type*} [MeasurableSpace α]
    (f : α → ℂ) (hfm : Measurable f) (hfb : Bornology.IsBounded (Set.range f))
    (E : ResolutionOfIdentity α H) (x y : H) :
    Integrable f (VectorMeasure.variation (E.toComplexMeasure x y)) := by
  obtain ⟨C, hC⟩ := hfb.exists_norm_le
  exact Integrable.of_bound hfm.aestronglyMeasurable C
    (ae_of_all _ fun ω => hC (f ω) (Set.mem_range_self ω))

/-- The spectral projection associated to a measurable event. -/
abbrev ResolutionOfIdentity.eventProjection (E : ResolutionOfIdentity α H) (s : Set α) :
    H →L[ℂ] H :=
  E s

/-- The simple-function spectral calculus associated to a resolution of the identity. -/
noncomputable def ResolutionOfIdentity.simpleFuncCalculus (E : ResolutionOfIdentity α H)
    (f : SimpleFunc α ℂ) : H →L[ℂ] H :=
  Finset.sum f.range fun y ↦ y • E (f ⁻¹' {y})

/-- The scalar kernel of `simpleFuncCalculus`, regarded as a continuous sesquilinear form. -/
noncomputable def ResolutionOfIdentity.simpleFuncKernel (E : ResolutionOfIdentity α H)
    (f : SimpleFunc α ℂ) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  Finset.sum f.range fun z ↦ z • ContinuousLinearMap.toSesqForm (E (f ⁻¹' {z}))

/-- The operator reconstructed from the simple-function scalar kernel via Fréchet-Riesz. -/
noncomputable def ResolutionOfIdentity.simpleFuncCalculusFromKernel (E : ResolutionOfIdentity α H)
    (f : SimpleFunc α ℂ) : H →L[ℂ] H :=
  star (InnerProductSpace.continuousLinearMapOfBilin (E.simpleFuncKernel f))

theorem ResolutionOfIdentity.simpleFuncCalculus_zero (E : ResolutionOfIdentity α H) :
    E.simpleFuncCalculus (SimpleFunc.const α 0) = 0 := by
  rw [ResolutionOfIdentity.simpleFuncCalculus]
  refine Finset.sum_eq_zero ?_
  intro y hy
  have hy0 : y = 0 := by
    have hy' : y ∈ ({0} : Finset ℂ) := (SimpleFunc.range_const_subset α 0) hy
    simpa using hy'
  simp [hy0]

theorem ResolutionOfIdentity.simpleFuncCalculus_const [Nonempty α]
    (E : ResolutionOfIdentity α H) (c : ℂ) :
    E.simpleFuncCalculus (SimpleFunc.const α c) = c • (1 : H →L[ℂ] H) := by
  rw [ResolutionOfIdentity.simpleFuncCalculus, SimpleFunc.range_const]
  have hpre : (Function.const α c) ⁻¹' ({c} : Set ℂ) = Set.univ := by
    ext x
    simp
  simp [hpre, E.univ]

theorem ResolutionOfIdentity.simpleFuncCalculus_indicator (E : ResolutionOfIdentity α H)
    (s : Set α) (hs : MeasurableSet s) :
    E.simpleFuncCalculus
      (SimpleFunc.piecewise s hs (SimpleFunc.const α 1) (SimpleFunc.const α 0)) = E s := by
  by_cases hse : s = ∅
  · subst hse
    simpa [SimpleFunc.piecewise_empty, E.empty] using E.simpleFuncCalculus_zero
  · by_cases hsu : s = Set.univ
    · subst hsu
      have hα : Nonempty α := by
        by_contra hα
        apply hse
        ext x
        exact False.elim (hα ⟨x⟩)
      let := hα
      simpa [SimpleFunc.piecewise_univ, E.univ] using
        (E.simpleFuncCalculus_const (c := (1 : ℂ)))
    · have hs_nonempty : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hse
      have hind1 : s.indicator (1 : α → ℂ) ⁻¹' ({1} : Set ℂ) = s := by
        ext x
        by_cases hx : x ∈ s
        · simp [Set.indicator_of_mem, hx]
        · simp [Set.indicator_of_notMem, hx]
      have hind0 : s.indicator (1 : α → ℂ) ⁻¹' ({0} : Set ℂ) = sᶜ := by
        ext x
        by_cases hx : x ∈ s
        · simp [Set.indicator_of_mem, hx]
        · simp [Set.indicator_of_notMem, hx]
      rw [ResolutionOfIdentity.simpleFuncCalculus,
        SimpleFunc.range_indicator hs hs_nonempty hsu (1 : ℂ) 0]
      simp [hind1, hind0]

theorem ResolutionOfIdentity.simpleFuncCalculus_map
    {β : Type*} [MeasurableSpace β] (E : ResolutionOfIdentity α H)
    (g : α → β) (hg : Measurable g) (f : SimpleFunc β ℂ) :
    (E.map g hg).simpleFuncCalculus f = E.simpleFuncCalculus (f.comp g hg) := by
  rw [ResolutionOfIdentity.simpleFuncCalculus, ResolutionOfIdentity.simpleFuncCalculus]
  calc
    Finset.sum f.range (fun z ↦ z • (E.map g hg) (f ⁻¹' {z}))
      = Finset.sum f.range (fun z ↦ z • E ((f.comp g hg) ⁻¹' {z})) := by
          refine Finset.sum_congr rfl ?_
          intro z hz
          rw [ResolutionOfIdentity.map_apply _ _ _ _ (f.measurableSet_fiber z)]
          rfl
    _ = Finset.sum (f.comp g hg).range
          (fun z ↦ z • E ((f.comp g hg) ⁻¹' {z})) := by
          rw [Finset.sum_subset (f.range_comp_subset_range hg)]
          intro z hz hznot
          have hempty : (f.comp g hg) ⁻¹' ({z} : Set ℂ) = ∅ := by
            ext x
            constructor
            · intro hx
              have hzmem : z ∈ (f.comp g hg).range := by
                rw [SimpleFunc.mem_range]
                exact ⟨x, by simpa using hx⟩
              exact False.elim (hznot hzmem)
            · intro hx
              exact False.elim hx
          change z • E ((f.comp g hg) ⁻¹' ({z} : Set ℂ)) = 0
          rw [hempty, E.empty]
          simp

theorem ResolutionOfIdentity.simpleFuncKernel_apply (E : ResolutionOfIdentity α H)
    (f : SimpleFunc α ℂ) (x y : H) :
    E.simpleFuncKernel f x y =
      SimpleFunc.setToSimpleFunc
        (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) (E.toComplexMeasure x y)) f := by
  simp [ResolutionOfIdentity.simpleFuncKernel, SimpleFunc.setToSimpleFunc,
    ContinuousLinearMap.toSesqForm_apply_coe, weightedVectorSMul_apply,
    ResolutionOfIdentity.toComplexMeasure_apply]

/-- The operator reconstructed from `simpleFuncKernel` has the expected scalar kernel. -/
theorem ResolutionOfIdentity.inner_simpleFuncCalculusFromKernel_apply (E : ResolutionOfIdentity α H)
    (f : SimpleFunc α ℂ) (x y : H) :
    ⟪x, (E.simpleFuncCalculusFromKernel f) y⟫_ℂ = E.simpleFuncKernel f x y := by
  calc
    ⟪x, (E.simpleFuncCalculusFromKernel f) y⟫_ℂ =
        ⟪InnerProductSpace.continuousLinearMapOfBilin (E.simpleFuncKernel f) x, y⟫_ℂ := by
          simpa [ResolutionOfIdentity.simpleFuncCalculusFromKernel] using
            ContinuousLinearMap.star_inner_right
              (InnerProductSpace.continuousLinearMapOfBilin (E.simpleFuncKernel f)) x y
    _ = E.simpleFuncKernel f x y := by
      exact InnerProductSpace.continuousLinearMapOfBilin_apply (B := E.simpleFuncKernel f) x y

/-- Pairing the simple-function spectral calculus with vectors produces the scalar simple-function
integral against the complex measure `s ↦ ⟪x, E s y⟫`. -/
theorem ResolutionOfIdentity.inner_simpleFuncCalculus_apply (E : ResolutionOfIdentity α H)
    (f : SimpleFunc α ℂ) (x y : H) :
    ⟪x, (E.simpleFuncCalculus f) y⟫_ℂ =
      SimpleFunc.setToSimpleFunc
        (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) (E.toComplexMeasure x y)) f := by
  rw [ResolutionOfIdentity.simpleFuncCalculus, SimpleFunc.setToSimpleFunc,
    sum_apply, inner_sum]
  refine Finset.sum_congr rfl ?_
  intro z _hz
  rw [smul_apply, inner_smul_right,
    ← ResolutionOfIdentity.toComplexMeasure_apply E x y (f ⁻¹' {z}),
    weightedVectorSMul_apply, ContinuousLinearMap.mul_apply']

/-- The simple-function operator obtained from the scalar kernel coincides with the direct finite
projection sum. -/
theorem ResolutionOfIdentity.simpleFuncCalculusFromKernel_eq_simpleFuncCalculus
    (E : ResolutionOfIdentity α H) (f : SimpleFunc α ℂ) :
    E.simpleFuncCalculusFromKernel f = E.simpleFuncCalculus f := by
  apply ContinuousLinearMap.ext_inner
  intro x y
  calc
    ⟪x, (E.simpleFuncCalculusFromKernel f) y⟫_ℂ = E.simpleFuncKernel f x y :=
      E.inner_simpleFuncCalculusFromKernel_apply f x y
    _ =
        SimpleFunc.setToSimpleFunc
          (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) (E.toComplexMeasure x y)) f :=
      E.simpleFuncKernel_apply f x y
    _ = ⟪x, (E.simpleFuncCalculus f) y⟫_ℂ :=
      (E.inner_simpleFuncCalculus_apply f x y).symm

/-- The simple-function spectral calculus is uniquely characterized by its scalar pairings against
all vectors. -/
theorem ResolutionOfIdentity.simpleFuncCalculus_eq_of_forall_inner_eq
    (E : ResolutionOfIdentity α H) (f : SimpleFunc α ℂ) {A : H →L[ℂ] H}
    (hA : ∀ x y,
      ⟪x, A y⟫_ℂ =
        SimpleFunc.setToSimpleFunc
          (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) (E.toComplexMeasure x y)) f) :
    A = E.simpleFuncCalculus f := by
  apply ContinuousLinearMap.ext_inner
  intro x y
  calc
    ⟪x, A y⟫_ℂ =
        SimpleFunc.setToSimpleFunc
          (weightedVectorSMul (ContinuousLinearMap.mul ℝ ℂ) (E.toComplexMeasure x y)) f :=
      hA x y
    _ = ⟪x, (E.simpleFuncCalculus f) y⟫_ℂ :=
      (E.inner_simpleFuncCalculus_apply f x y).symm

end MeasureTheory
