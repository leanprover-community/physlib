/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Physlib.Mathematics.ForMathlib.HilbertSpace.Parseval

/-!
# Trace-class operators

The sums of rank-one operators that have a trace.

## i. Overview

The rank-one operator `|x⟩⟨y|` maps a vector `v` to `⟪y, v⟫ x` and has trace `⟪y, x⟫`. A sum of
rank-one operators `T = ∑ |xₙ⟩⟨yₙ|` should therefore have the trace `∑ ⟪yₙ, xₙ⟫`. This sum is
finite if `x` and `y` have finite `ℓ²` norm, so if `∑ ‖xₙ‖²` and `∑ ‖yₙ‖²` are finite. Such an
operator `T` is called trace class. Its diagonal entries sum to `∑ ⟪yₙ, xₙ⟫` in every Hilbert
basis.

## ii. Key results

- `ContinuousLinearMap.HasRankOneSum` : the sum `T = ∑ |xₙ⟩⟨yₙ|` with finite `ℓ²` norms.
- `ContinuousLinearMap.IsTraceClass` : the trace-class operators.
- `ContinuousLinearMap.HasRankOneSum.hasSum_inner` : the diagonal sum is the same in every basis.
- `ContinuousLinearMap.IsTraceClass.add` : the sum of two trace-class operators is trace class.
- `ContinuousLinearMap.isTraceClass_mul` : a condition for a product to be trace class.

## iii. Table of contents

- A. Trace-class operators
- B. The diagonal sum does not depend on the basis
- C. Sums of rank-one operators are trace class
- D. Products with bounded operators and adjoints
- E. The diagonal of a trace-class operator
- F. Constructing trace-class operators

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Trace-class operators -/

/-- The operator `T` is the sum `∑ |xₙ⟩⟨yₙ|` and both `∑ ‖xₙ‖²` and `∑ ‖yₙ‖²` are finite. -/
structure HasRankOneSum (x y : κ → H) (T : H →L[ℂ] H) : Prop where
  /-- The sum `∑ ‖xₙ‖²` is finite. -/
  left : Summable fun n ↦ ‖x n‖ ^ 2
  /-- The sum `∑ ‖yₙ‖²` is finite. -/
  right : Summable fun n ↦ ‖y n‖ ^ 2
  /-- The operator `T` is the sum `∑ |xₙ⟩⟨yₙ|`. -/
  hasSum : HasSum (fun n ↦ rankOne ℂ (x n) (y n)) T

/-- An operator is trace class if it is a sum `∑ |xₙ⟩⟨yₙ|` with finite `∑ ‖xₙ‖²` and
`∑ ‖yₙ‖²`. -/
def IsTraceClass (T : H →L[ℂ] H) : Prop := ∃ x y : ℕ → H, HasRankOneSum x y T

namespace HasRankOneSum

variable {x y : κ → H} {T : H →L[ℂ] H}

/-! ## B. The diagonal sum does not depend on the basis -/

/-- The double series of the diagonal entries converges absolutely. -/
lemma summable_inner_mul_inner (h : HasRankOneSum x y T) (b : HilbertBasis ι ℂ H) :
    Summable fun p : κ × ι ↦ ⟪y p.1, b p.2⟫_ℂ * ⟪b p.2, x p.1⟫_ℂ := by
  refine .of_norm_bounded
    ((b.summable_norm_sq_inner h.right).add (b.summable_norm_sq_inner h.left)) fun p ↦ ?_
  rw [norm_mul, norm_inner_symm]
  nlinarith [sq_nonneg (‖⟪b p.2, y p.1⟫_ℂ‖ - ‖⟪b p.2, x p.1⟫_ℂ‖)]

/-- The sum of the diagonal entries `⟪bᵢ, T bᵢ⟫` is `∑ ⟪yₙ, xₙ⟫` in every Hilbert basis. -/
lemma hasSum_inner (h : HasRankOneSum x y T) (b : HilbertBasis ι ℂ H) :
    HasSum (fun i ↦ ⟪b i, T (b i)⟫_ℂ) (∑' n, ⟪y n, x n⟫_ℂ) := by
  have hs := (h.summable_inner_mul_inner b).hasSum
  rw [(hs.prod_fiberwise fun n ↦ b.hasSum_inner_mul_inner (y n) (x n)).tsum_eq]
  refine ((Equiv.prodComm ι κ).hasSum_iff.mpr hs).prod_fiberwise fun i ↦ ?_
  simpa [inner_smul_right] using h.hasSum.mapL ((innerSL ℂ (b i)).comp (apply ℂ H (b i)))

/-! ## C. Sums of rank-one operators are trace class -/

/-- A sum `∑ |xₖ⟩⟨yₖ|` with finite `∑ ‖xₖ‖²` and `∑ ‖yₖ‖²` is trace class, even if there are
uncountably many `k`. Only countably many `xₖ` are nonzero. -/
lemma isTraceClass (h : HasRankOneSum x y T) : T.IsTraceClass := by
  have := h.left.countable_support.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat (Function.support fun k ↦ ‖x k‖ ^ 2)
  have hi := Subtype.val_injective (p := (· ∈ Function.support fun k ↦ ‖x k‖ ^ 2))
  refine ⟨f.extend (x ∘ (↑)) 0, f.extend (y ∘ (↑)) 0, ?_, ?_, ?_⟩
  · simpa [Function.apply_extend (fun v : H ↦ ‖v‖ ^ 2), Function.comp_def, Pi.zero_def] using
      (summable_extend_zero hf).mpr (h.left.comp_injective hi)
  · simpa [Function.apply_extend (fun v : H ↦ ‖v‖ ^ 2), Function.comp_def, Pi.zero_def] using
      (summable_extend_zero hf).mpr (h.right.comp_injective hi)
  · refine (hf.hasSum_iff (by simp +contextual [Function.extend_apply'])).mp ?_
    simpa [Function.comp_def, hf.extend_apply] using
      (hi.hasSum_iff (f := fun k ↦ rankOne ℂ (x k) (y k)) (by simp +contextual)).mpr h.hasSum

/-! ## D. Products with bounded operators and adjoints -/

/-- The product `A T` is the sum of the rank-one operators `|A xₙ⟩⟨yₙ|`. -/
lemma mul_left (h : HasRankOneSum x y T) (A : H →L[ℂ] H) : HasRankOneSum (A ∘ x) y (A * T) where
  left := by
    refine .of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (h.left.mul_left (‖A‖ ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  right := h.right
  hasSum := by simpa only [mul_def, comp_rankOne, Function.comp_apply] using h.hasSum.mul_left A

variable [CompleteSpace H]

/-- The adjoint `T⋆` is the sum of the rank-one operators `|yₙ⟩⟨xₙ|`. -/
lemma star (h : HasRankOneSum x y T) : HasRankOneSum y x (star T) where
  left := h.right
  right := h.left
  hasSum := by simpa only [star_eq_adjoint, adjoint_rankOne] using h.hasSum.star

/-- The product `T A` is the sum of the rank-one operators `|xₙ⟩⟨A⋆ yₙ|`. -/
lemma mul_right (h : HasRankOneSum x y T) (A : H →L[ℂ] H) :
    HasRankOneSum x (A.adjoint ∘ y) (T * A) := by
  simpa only [star_mul, star_star, ← star_eq_adjoint] using (h.star.mul_left A.adjoint).star

end HasRankOneSum

/-- The rank-one operator `|x⟩⟨y|` is a sum of a single rank-one operator. -/
lemma hasRankOneSum_rankOne (x y : H) :
    HasRankOneSum (fun _ : Unit ↦ x) (fun _ ↦ y) (rankOne ℂ x y) := by
  refine ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable, ?_⟩
  simp

namespace IsTraceClass

variable {S T : H →L[ℂ] H}

/-! ## E. The diagonal of a trace-class operator -/

/-- The diagonal of a trace-class operator is summable in every Hilbert basis. -/
lemma summable_inner (hT : T.IsTraceClass) (b : HilbertBasis ι ℂ H) :
    Summable fun i ↦ ⟪b i, T (b i)⟫_ℂ := by
  obtain ⟨_, _, h⟩ := hT
  exact (h.hasSum_inner b).summable

/-! ## F. Constructing trace-class operators -/

/-- The sum of two trace-class operators is trace class. -/
lemma add (hS : S.IsTraceClass) (hT : T.IsTraceClass) : (S + T).IsTraceClass := by
  obtain ⟨x, y, hS⟩ := hS
  obtain ⟨x', y', hT⟩ := hT
  refine HasRankOneSum.isTraceClass (x := Sum.elim x x') (y := Sum.elim y y') ⟨?_, ?_, ?_⟩
  · exact (hS.left.hasSum.sum (f := fun k ↦ ‖Sum.elim x x' k‖ ^ 2) hT.left.hasSum).summable
  · exact (hS.right.hasSum.sum (f := fun k ↦ ‖Sum.elim y y' k‖ ^ 2) hT.right.hasSum).summable
  · exact hS.hasSum.sum hT.hasSum

end IsTraceClass

variable [CompleteSpace H] {T : H →L[ℂ] H}

/-- The adjoint of a trace-class operator is trace class. -/
lemma IsTraceClass.star (hT : T.IsTraceClass) : (star T).IsTraceClass := by
  obtain ⟨x, y, h⟩ := hT
  exact ⟨y, x, h.star⟩

/-- Inserting a Hilbert basis `bᵢ` writes the product `R S` as the sum of the rank-one operators
`|R bᵢ⟩⟨S⋆ bᵢ|` when `∑ ‖R bᵢ‖²` and `∑ ‖S⋆ bᵢ‖²` are finite. -/
lemma hasRankOneSum_mul {R S : H →L[ℂ] H} (b : HilbertBasis ι ℂ H)
    (hR : Summable fun i ↦ ‖R (b i)‖ ^ 2) (hS : Summable fun i ↦ ‖S.adjoint (b i)‖ ^ 2) :
    HasRankOneSum (R ∘ b) (S.adjoint ∘ b) (R * S) := by
  have h : Summable fun i ↦ rankOne ℂ (R (b i)) (S.adjoint (b i)) := by
    refine .of_norm_bounded (hR.add hS) fun i ↦ ?_
    rw [norm_rankOne]
    nlinarith [sq_nonneg (‖R (b i)‖ - ‖S.adjoint (b i)‖)]
  refine ⟨hR, hS, h.hasSum_iff.mpr (ContinuousLinearMap.ext fun v ↦ ?_)⟩
  refine (h.hasSum.mapL (apply ℂ H v)).unique ?_
  simpa [adjoint_inner_left, HilbertBasis.repr_apply_apply] using (b.hasSum_repr (S v)).mapL R

/-- The product `R S` is trace class if `∑ ‖R bᵢ‖²` and `∑ ‖S⋆ bᵢ‖²` are finite for a Hilbert
basis `bᵢ`. -/
lemma isTraceClass_mul {R S : H →L[ℂ] H} (b : HilbertBasis ι ℂ H)
    (hR : Summable fun i ↦ ‖R (b i)‖ ^ 2) (hS : Summable fun i ↦ ‖S.adjoint (b i)‖ ^ 2) :
    (R * S).IsTraceClass :=
  (hasRankOneSum_mul b hR hS).isTraceClass


end ContinuousLinearMap
