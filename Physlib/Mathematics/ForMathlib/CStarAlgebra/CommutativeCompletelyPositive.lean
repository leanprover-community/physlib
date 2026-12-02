/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Complete positivity and commutative C⋆-algebras

A positive map keeps positive matrices positive if either algebra is commutative.

## i. Overview

Every character of a commutative C⋆-algebra turns a matrix over it into a scalar matrix. A matrix
is positive when all these scalar matrices are positive. A positive functional sends a positive
matrix to a positive scalar matrix. Composing a positive map with a character gives a positive
functional, so the map is completely positive.

For a map out of a commutative algebra, the Gelfand transform represents a positive matrix as a
continuous family of positive scalar matrices. A partition of unity approximates this family by
weighted sums of its values. Applying the map entrywise preserves each positive summand and
positivity passes to the limit.

## ii. Key results

- `CStarMatrix.map_nonneg_of_positiveLinearMap` : a positive functional keeps positive matrices
  positive.
- `CStarMatrix.nonneg_of_forall_map_nonneg` : a self-adjoint matrix over a commutative
  C⋆-algebra is positive when every character sends it to a positive scalar matrix.
- `PositiveLinearMap.toCompletelyPositiveMap` : a positive map into a commutative C⋆-algebra is
  completely positive.
- `CStarMatrix.map_nonneg_of_commCStarAlgebra` : a positive map out of a commutative
  C⋆-algebra keeps positive matrices positive.

## iii. Table of contents

- A. The matrix Gelfand transform
- B. Positivity on scalar matrices
- C. Positive maps into commutative C⋆-algebras are completely positive
- D. Positive maps out of commutative C⋆-algebras are completely positive

## iv. References

* None.

-/

@[expose] public section

open WeakDual
open scoped CStarAlgebra ComplexOrder

/-! ## A. The matrix Gelfand transform -/

namespace CStarMatrix

variable {B : Type*} [CommCStarAlgebra B] {n : Type*} [Fintype n]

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
  fun _ _ h ↦ CStarMatrix.ext fun i j ↦ (gelfandTransform_isometry B).injective
    (ContinuousMap.ext fun χ ↦ congrFun (congrFun (DFunLike.congr_fun h χ) i) j)

end CStarMatrix

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : Type*} [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {n : Type*} [Fintype n]

/-! ## B. Positivity on scalar matrices -/

/-- A scalar matrix is positive exactly when it is positive semidefinite. -/
lemma CStarMatrix.nonneg_iff_posSemidef {M : CStarMatrix n n ℂ} :
    0 ≤ M ↔ (CStarMatrix.ofMatrix.symm M).PosSemidef := by
  open scoped MatrixOrder in
  rw [← Matrix.nonneg_iff_posSemidef, StarOrderedRing.nonneg_iff, StarOrderedRing.nonneg_iff]
  rfl

/-- A positive functional keeps positive matrices positive. -/
lemma CStarMatrix.map_nonneg_of_positiveLinearMap (ω : A →ₚ[ℂ] ℂ) {M : CStarMatrix n n A}
    (hM : 0 ≤ M) : 0 ≤ M.map ω := by
  rw [StarOrderedRing.nonneg_iff] at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem M hM =>
    obtain ⟨N, rfl⟩ := hM
    rw [CStarMatrix.nonneg_iff_posSemidef]
    convert Matrix.posSemidef_sum Finset.univ fun l _ ↦
      Matrix.posSemidef_gram ℂ (fun i ↦ ω.toPreGNS (N l i)) using 1
    ext i j
    simp [Matrix.gram, CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      PositiveLinearMap.preGNS_inner_def, map_sum]
  | zero =>
    have : (0 : CStarMatrix n n A).map ω = 0 := by ext; simp [CStarMatrix.map_apply]
    rw [this]
  | add M N _ _ hM hN =>
    have : (M + N).map ω = M.map ω + N.map ω := by ext i j; simp [CStarMatrix.map_apply]
    rw [this]
    exact add_nonneg hM hN

/-- Multiplying every scalar entry of a positive matrix by the same positive operator preserves
positivity. -/
lemma CStarMatrix.map_smul_nonneg {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) {a : A} (ha : 0 ≤ a) :
    0 ≤ M.map (· • a) := by
  classical
  open scoped MatrixOrder in
  obtain ⟨N, hN⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr (CStarMatrix.nonneg_iff_posSemidef.mp hM))
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have h : M = star (CStarMatrix.ofMatrix N) * CStarMatrix.ofMatrix N := hN
  rw [h]
  convert star_mul_self_nonneg ((CStarMatrix.ofMatrix N).map (· • b)) using 1
  ext i j
  simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, star_smul, Finset.sum_smul,
    smul_smul, mul_comm]

/-! ## C. Positive maps into commutative C⋆-algebras are completely positive -/

/-- A self-adjoint element within distance `r` of the scalar `r` is positive. -/
lemma nonneg_of_norm_algebraMap_sub_le {a : A} (ha : IsSelfAdjoint a) {r : ℝ}
    (h : ‖algebraMap ℝ A r - a‖ ≤ r) : 0 ≤ a :=
  sub_le_self_iff _ |>.mp
    ((((IsSelfAdjoint.algebraMap A (.all r)).sub ha).le_algebraMap_norm_self).trans
      (algebraMap_mono A h))

/-- An element between `0` and the scalar `r` stays within distance `r` of `r`. -/
lemma norm_algebraMap_sub_le {a : A} (ha : 0 ≤ a) {r : ℝ} (h : ‖a‖ ≤ r) :
    ‖algebraMap ℝ A r - a‖ ≤ r := by
  have hr := (norm_nonneg a).trans h
  have ha' := (CStarAlgebra.mem_Icc_algebraMap_iff_norm_le hr).mpr ⟨ha, h⟩
  exact ((CStarAlgebra.mem_Icc_algebraMap_iff_norm_le hr).mp
    ⟨sub_nonneg.mpr ha'.2, sub_le_self _ ha⟩).2

/-- A self-adjoint matrix over a commutative C⋆-algebra is positive when every character sends it
to a positive scalar matrix. -/
lemma CStarMatrix.nonneg_of_forall_map_nonneg {N : CStarMatrix n n B} (hN : IsSelfAdjoint N)
    (h : ∀ χ : characterSpace ℂ B, 0 ≤ N.map χ) : 0 ≤ N := by
  classical
  apply nonneg_of_norm_algebraMap_sub_le hN (r := ‖N‖)
  have hinj := CStarMatrix.gelfandTransform_injective (B := B) (n := n)
  rw [← NonUnitalStarAlgHom.norm_map _ hinj, ← NonUnitalStarAlgHom.norm_map _ hinj N,
    ContinuousMap.norm_le _ (norm_nonneg (CStarMatrix.gelfandTransform N))]
  intro χ
  convert norm_algebraMap_sub_le (h χ)
    (ContinuousMap.norm_coe_le_norm (CStarMatrix.gelfandTransform N) χ) using 2
  ext i j
  show χ (algebraMap ℝ (CStarMatrix n n B) _ i j - N i j) =
    algebraMap ℝ (CStarMatrix n n ℂ) _ i j - χ (N i j)
  rw [map_sub, CStarMatrix.algebraMap_apply, CStarMatrix.algebraMap_apply, apply_ite χ, map_zero,
    IsScalarTower.algebraMap_apply ℝ ℂ B, AlgHomClass.commutes, Algebra.algebraMap_self_apply]

/-- A positive map into a commutative C⋆-algebra is completely positive. -/
noncomputable def PositiveLinearMap.toCompletelyPositiveMap (f : A →ₚ[ℂ] B) : A →CP B where
  toLinearMap := f.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    apply CStarMatrix.nonneg_of_forall_map_nonneg
    · ext i j
      show star (f (M j i)) = f (M i j)
      rw [← map_star f]
      exact congrArg f (congrFun (congrFun hM.isSelfAdjoint.star_eq i) j)
    · intro χ
      exact CStarMatrix.map_nonneg_of_positiveLinearMap ((PositiveLinearMap.ofClass χ).comp f) hM

/-! ## D. Positive maps out of commutative C⋆-algebras are completely positive -/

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
  let s := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  refine ⟨s, ρ, ρ.nonneg, fun x ↦ ?_⟩
  have hs : Function.support (ρ · x) ⊆ s := fun i hi ↦
    (ρ.locallyFinite.finite_nonempty_of_compact.mem_toFinset).mpr ⟨x, hi⟩
  have hsum : (∑ᶠ i, ρ i x • F i) ∈ Metric.ball (F x) ε :=
    ρ.finsum_smul_mem_convex (g := fun i _ ↦ F i) (Set.mem_univ x)
      (fun i hi ↦ by
        have hx := hρ i (subset_closure hi)
        exact Metric.mem_ball.mpr (dist_comm (F i) (F x) ▸ Metric.mem_ball.mp hx))
      (convex_ball _ _)
  have hsupport : Function.support (fun i ↦ ρ i x • F i) ⊆ s :=
    (Function.support_smul_subset_left _ _).trans hs
  rw [finsum_eq_sum_of_support_subset _ hsupport] at hsum
  exact hsum

/-- Matrices over a commutative algebra are approximated by finite sums of their character
images weighted by nonnegative elements of the algebra. -/
lemma CStarMatrix.exists_sum_smul_approx (M : CStarMatrix n n B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (characterSpace ℂ B)) (a : characterSpace ℂ B → B), (∀ χ, 0 ≤ a χ) ∧
      dist M (∑ χ ∈ s, (M.map χ).map (· • a χ)) < ε := by
  classical
  let G := CStarMatrix.gelfandTransform (B := B) (n := n)
  obtain ⟨s, w, hw, hdist⟩ := (G M).exists_sum_smul_approx (half_pos hε)
  let e := gelfandStarTransform B
  let a (χ : characterSpace ℂ B) : B :=
    e.symm ⟨Complex.ofReal ∘ w χ, Complex.continuous_ofReal.comp (w χ).continuous⟩
  refine ⟨s, a, fun χ ↦ map_nonneg e.symm (fun η ↦ Complex.zero_le_real.mpr (hw χ η)), ?_⟩
  let N := ∑ χ ∈ s, (M.map χ).map (· • a χ)
  change dist M N < ε
  have hG : Isometry G := NonUnitalStarAlgHom.isometry G CStarMatrix.gelfandTransform_injective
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
lemma CStarMatrix.map_nonneg_of_commCStarAlgebra (f : B →ₚ[ℂ] A) {M : CStarMatrix n n B}
    (hM : 0 ≤ M) : 0 ≤ M.map f := by
  let T : Set (CStarMatrix n n B) := {N | 0 ≤ N.map f}
  have hclosed : IsClosed T := isClosed_le continuous_const
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      (map_continuous f).comp ((continuous_apply j).comp (continuous_apply i)))
  change M ∈ T
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, a, ha, hdist⟩ := M.exists_sum_smul_approx hε
  refine ⟨_, ?_, hdist⟩
  change 0 ≤ CStarMatrix.mapₗ f.toLinearMap (∑ χ ∈ s, (M.map χ).map (· • a χ))
  rw [map_sum]
  refine Finset.sum_nonneg fun χ _ ↦ ?_
  have hχ : 0 ≤ M.map χ := map_nonneg
    (CStarMatrix.mapₙₐ (R := ℂ) (StarAlgHom.ofClass χ).toNonUnitalStarAlgHom) hM
  convert CStarMatrix.map_smul_nonneg hχ (map_nonneg f (ha χ)) using 1
  ext j k
  exact map_smul f _ _
