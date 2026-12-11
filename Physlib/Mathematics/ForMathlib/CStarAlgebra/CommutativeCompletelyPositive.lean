/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Complete positivity and commutative C⋆-algebras

A positive map is completely positive as soon as its source or its target is commutative.

## i. Overview

A commutative C⋆-algebra `B` is the algebra of continuous functions on its characters. A matrix `M`
over `B` is thus a continuous family of scalar matrices `M.map χ`, one for each character `χ`. It is
positive exactly when every scalar matrix in the family is positive.

For a positive map `f` into `B` every `χ ∘ f` is a positive functional. A positive functional sends
a positive matrix `star N * N` to a sum of Gram matrices. So every `(M.map f).map χ` is positive
whenever `M` is.

For a positive map `f` out of `B` a positive matrix `M` is a limit of finite sums of positive
scalar matrices times positive elements of `B`. The map `f` keeps each such sum positive. The
positive matrices form a closed set, so `M.map f` is positive as well.

## ii. Key results

- `CStarMatrix.nonneg_of_forall_map_nonneg` : a self-adjoint matrix over a commutative
  C⋆-algebra is positive when every character sends it to a positive scalar matrix.
- `PositiveLinearMap.isCompletelyPositive_of_commutative_target` : a positive map into a
  commutative C⋆-algebra is completely positive.
- `PositiveLinearMap.isCompletelyPositive_of_commutative_source` : a positive map out of a
  commutative C⋆-algebra is completely positive.

## iii. Table of contents

- A. Positivity through the norm
- B. Approximation by partitions of unity
- C. Positive scalar matrices
- D. Matrices over a commutative C⋆-algebra
- E. Positive maps into a commutative C⋆-algebra
- F. Positive maps out of a commutative C⋆-algebra
- G. Complete positivity

## iv. References

-/

@[expose] public section

open WeakDual
open scoped CStarAlgebra ComplexOrder NNReal

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : Type*} [CommCStarAlgebra B] {n : Type*} [Fintype n]

/-! ## A. Positivity through the norm -/

/-- A self-adjoint element `a` with `‖a‖ ≤ t` is positive exactly when it lies within distance `t`
of the scalar `t`. -/
lemma nonneg_iff_norm_algebraMap_sub_le {a : A} (ha : IsSelfAdjoint a) {t : ℝ}
    (ht : ‖a‖ ≤ t) : 0 ≤ a ↔ ‖algebraMap ℝ A t - a‖ ≤ t := by
  lift t to ℝ≥0 using (norm_nonneg a).trans ht
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) a ha, ← SpectrumRestricts.nnreal_iff,
    SpectrumRestricts.nnReal_iff_nnNorm ha ht]
  rfl

/-! ## B. Approximation by partitions of unity -/

/-- A continuous map on a compact space is approximated by finite sums of its sampled values
weighted by nonnegative continuous functions. -/
lemma ContinuousMap.exists_sum_smul_approx {X E : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] (F : C(X, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (w : X → C(X, ℝ)), (∀ i x, 0 ≤ w i x) ∧
      ∀ x, dist (∑ i ∈ s, w i x • F i) (F x) < ε := by
  classical
  let U (i : X) := F ⁻¹' Metric.ball (F i) ε
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun _ ↦ Metric.isOpen_ball.preimage F.continuous)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩)
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  refine ⟨hfin.toFinset, ρ, ρ.nonneg, fun x ↦ ?_⟩
  rw [← Metric.mem_ball, ← finsum_eq_sum_of_support_subset (fun i ↦ ρ i x • F i)
    ((Function.support_smul_subset_left _ F).trans fun i hi ↦ hfin.mem_toFinset.mpr ⟨x, hi⟩)]
  exact ρ.finsum_smul_mem_convex (g := fun i _ ↦ F i) (Set.mem_univ x)
    (fun i hi ↦ Metric.mem_ball_comm.mp (hρ i (subset_closure hi))) (convex_ball _ _)

namespace CStarMatrix

/-! ## C. Positive scalar matrices -/

/-- A scalar matrix is positive exactly when it is positive semidefinite. -/
lemma nonneg_iff_posSemidef {M : CStarMatrix n n ℂ} :
    0 ≤ M ↔ (ofMatrix.symm M).PosSemidef := by
  open scoped MatrixOrder in
  rw [← Matrix.nonneg_iff_posSemidef, StarOrderedRing.nonneg_iff, StarOrderedRing.nonneg_iff]
  rfl

/-- A positive functional keeps positive matrices positive. It sends `star N * N` to the sum
over the rows of `N` of the Gram matrices of their entries. -/
lemma map_nonneg_of_positiveLinearMap (ω : A →ₚ[ℂ] ℂ) {M : CStarMatrix n n A} (hM : 0 ≤ M) :
    0 ≤ M.map ω := by
  change 0 ≤ mapₗ ω.toLinearMap M
  rw [StarOrderedRing.nonneg_iff] at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem M hM =>
    obtain ⟨N, rfl⟩ := hM
    rw [nonneg_iff_posSemidef]
    convert Matrix.posSemidef_sum Finset.univ fun l _ ↦
      Matrix.posSemidef_gram ℂ (fun i ↦ ω.toPreGNS (N l i)) using 1
    ext i j
    simp [Matrix.gram, map_apply, mul_apply, star_apply, PositiveLinearMap.preGNS_inner_def,
      map_sum]
  | zero => rw [map_zero]
  | add M N _ _ hM hN =>
    rw [map_add]
    exact add_nonneg hM hN

/-- Multiplying every entry of a positive scalar matrix by the same positive element preserves
positivity. -/
lemma map_smul_nonneg {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) {a : A} (ha : 0 ≤ a) :
    0 ≤ M.map (· • a) := by
  classical
  open scoped MatrixOrder in
  obtain ⟨N, hN⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr (nonneg_iff_posSemidef.mp hM))
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [show M = star (ofMatrix N) * ofMatrix N from hN]
  convert star_mul_self_nonneg ((ofMatrix N).map (· • b)) using 1
  ext i j
  simp [mul_apply, star_apply, star_smul, Finset.sum_smul, smul_smul, mul_comm]

/-! ## D. Matrices over a commutative C⋆-algebra -/

/-- The Gelfand transform of matrices sends a matrix to the continuous family of the scalar
matrices of its characters. -/
noncomputable def gelfandTransform :
    CStarMatrix n n B →⋆ₙₐ[ℂ] C(characterSpace ℂ B, CStarMatrix n n ℂ) where
  toFun N := ⟨fun χ ↦ N.map χ, continuous_pi fun i ↦ continuous_pi fun j ↦
    (WeakDual.gelfandTransform ℂ B (N i j)).continuous⟩
  map_smul' c N := by ext χ i j; exact map_smul χ c (N i j)
  map_zero' := by ext χ i j; exact map_zero χ
  map_add' N N' := by ext χ i j; exact map_add χ (N i j) (N' i j)
  map_mul' N N' := by
    ext χ i j
    show χ (∑ k, N i k * N' k j) = ∑ k, χ (N i k) * χ (N' k j)
    simp [map_sum, map_mul]
  map_star' N := by ext χ i j; exact map_star χ (N j i)

/-- A matrix over a commutative C⋆-algebra is determined by its character images. -/
lemma gelfandTransform_injective :
    Function.Injective (gelfandTransform (B := B) (n := n)) :=
  fun _ _ h ↦ ext fun i j ↦ (gelfandTransform_isometry B).injective
    (ContinuousMap.ext fun χ ↦ congrFun (congrFun (DFunLike.congr_fun h χ) i) j)

/-- A self-adjoint matrix over a commutative C⋆-algebra is positive when every character sends it
to a positive scalar matrix. -/
lemma nonneg_of_forall_map_nonneg [PartialOrder B] [StarOrderedRing B]
    {N : CStarMatrix n n B} (hN : IsSelfAdjoint N)
    (h : ∀ χ : characterSpace ℂ B, 0 ≤ N.map χ) : 0 ≤ N := by
  classical
  have hinj := gelfandTransform_injective (B := B) (n := n)
  have hχ (χ : characterSpace ℂ B) : ‖N.map χ‖ ≤ ‖N‖ :=
    NonUnitalStarAlgHom.norm_map _ hinj N ▸ (gelfandTransform N).norm_coe_le_norm χ
  rw [nonneg_iff_norm_algebraMap_sub_le hN le_rfl, ← NonUnitalStarAlgHom.norm_map _ hinj,
    ContinuousMap.norm_le _ (norm_nonneg N)]
  intro χ
  convert (nonneg_iff_norm_algebraMap_sub_le (h χ).isSelfAdjoint (hχ χ)).mp (h χ) using 2
  ext i j
  show χ (algebraMap ℝ (CStarMatrix n n B) _ i j - N i j) =
    algebraMap ℝ (CStarMatrix n n ℂ) _ i j - χ (N i j)
  rw [map_sub, algebraMap_apply, algebraMap_apply, apply_ite χ, map_zero,
    IsScalarTower.algebraMap_apply ℝ ℂ B, AlgHomClass.commutes, Algebra.algebraMap_self_apply]

/-! ## E. Positive maps into a commutative C⋆-algebra -/

/-- A positive map into a commutative C⋆-algebra keeps positive matrices positive. Every
character turns it into a positive functional. -/
lemma map_nonneg_of_commutative_target [PartialOrder B] [StarOrderedRing B]
    (f : A →ₚ[ℂ] B) {M : CStarMatrix n n A} (hM : 0 ≤ M) : 0 ≤ M.map f := by
  refine nonneg_of_forall_map_nonneg ?_ fun χ ↦
    map_nonneg_of_positiveLinearMap ((PositiveLinearMap.ofClass χ).comp f) hM
  ext i j
  simpa [star_apply, map_apply, ← map_star f] using
    congrArg f (congrFun (congrFun hM.isSelfAdjoint.star_eq i) j)

/-! ## F. Positive maps out of a commutative C⋆-algebra -/

/-- Matrices over a commutative algebra are approximated by finite sums of their character
images weighted by nonnegative elements of the algebra. -/
lemma exists_sum_smul_approx [PartialOrder B] [StarOrderedRing B]
    (M : CStarMatrix n n B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (characterSpace ℂ B)) (a : characterSpace ℂ B → B), (∀ χ, 0 ≤ a χ) ∧
      dist M (∑ χ ∈ s, (M.map χ).map (· • a χ)) < ε := by
  classical
  let G := gelfandTransform (B := B) (n := n)
  obtain ⟨s, w, hw, hdist⟩ := (G M).exists_sum_smul_approx (half_pos hε)
  let e := gelfandStarTransform B
  let a (χ : characterSpace ℂ B) : B :=
    e.symm ⟨Complex.ofReal ∘ w χ, Complex.continuous_ofReal.comp (w χ).continuous⟩
  refine ⟨s, a, fun χ ↦ map_nonneg e.symm (fun η ↦ Complex.zero_le_real.mpr (hw χ η)), ?_⟩
  let N := ∑ χ ∈ s, (M.map χ).map (· • a χ)
  change dist M N < ε
  have hG : Isometry G := NonUnitalStarAlgHom.isometry G gelfandTransform_injective
  rw [← hG.dist_eq M N]
  refine ((ContinuousMap.dist_le (half_pos hε).le).mpr fun χ ↦ ?_).trans_lt (half_lt_self hε)
  have heval : G N χ = ∑ i ∈ s, w i χ • G M i := by
    have ha (i : characterSpace ℂ B) : χ (a i) = (w i χ : ℂ) :=
      DFunLike.congr_fun (e.apply_symm_apply _) χ
    simp only [N, map_sum, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext j k
    change χ (G M i j k • a i) = (w i χ • G M i) j k
    rw [map_smul, ha]
    simp [Complex.real_smul, mul_comm]
  rw [heval, dist_comm]
  exact (hdist χ).le

/-- A positive map out of a commutative C⋆-algebra keeps positive matrices positive. -/
lemma map_nonneg_of_commutative_source [PartialOrder B] [StarOrderedRing B]
    (f : B →ₚ[ℂ] A) {M : CStarMatrix n n B} (hM : 0 ≤ M) : 0 ≤ M.map f := by
  let T : Set (CStarMatrix n n B) := {N | 0 ≤ N.map f}
  have hclosed : IsClosed T := isClosed_le continuous_const
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      (map_continuous f).comp ((continuous_apply j).comp (continuous_apply i)))
  change M ∈ T
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, a, ha, hdist⟩ := M.exists_sum_smul_approx hε
  refine ⟨_, ?_, hdist⟩
  change 0 ≤ mapₗ f.toLinearMap (∑ χ ∈ s, (M.map χ).map (· • a χ))
  rw [map_sum]
  refine Finset.sum_nonneg fun χ _ ↦ ?_
  have hχ : 0 ≤ M.map χ := map_nonneg
    (mapₙₐ (R := ℂ) (StarAlgHom.ofClass χ).toNonUnitalStarAlgHom) hM
  convert map_smul_nonneg hχ (map_nonneg f (ha χ)) using 1
  ext j k
  exact map_smul f _ _

end CStarMatrix

/-! ## G. Complete positivity -/

namespace PositiveLinearMap

variable [PartialOrder B] [StarOrderedRing B]

/-- A positive map into a commutative C⋆-algebra is completely positive. -/
lemma isCompletelyPositive_of_commutative_target (f : A →ₚ[ℂ] B) :
    f.toLinearMap.IsCompletelyPositive := by
  intro k M hM
  exact CStarMatrix.map_nonneg_of_commutative_target f hM

/-- A positive map out of a commutative C⋆-algebra is completely positive. -/
lemma isCompletelyPositive_of_commutative_source (f : B →ₚ[ℂ] A) :
    f.toLinearMap.IsCompletelyPositive := by
  intro k M hM
  exact CStarMatrix.map_nonneg_of_commutative_source f hM

end PositiveLinearMap
