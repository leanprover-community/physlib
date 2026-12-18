/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Orthogonal frames, the discriminant, and critical points on a quadric

For a quadratic form `Q` over a commutative ring in which `2` is invertible, the Gram matrix of a
pairwise `Q`-orthogonal family `v` is diagonal, so in any basis `b` the norms satisfy
`∏ Q (v i) = (det_b v)² · discr_b Q`.

## i. Overview

The sign of the discriminant thus constrains the signs of the
norms of every orthogonal basis. In dimension `3` with `discr < 0` (as for `diag (-1, 1, 1)`; an
orthogonal basis through a positive `x` then has signature `(2, 1)`) this decides the sign of `Q`
on the tangent line of the plane section `{Q = Q x} ∩ y^⊥` at a positive `x`: a tangent `z` has
sign opposite to `Q y`, and when `y` is null the tangent line is `K ∙ y`. Independence of such
frames only needs all vectors but one nonzero vector to be anisotropic, for any sesquilinear
map.

For a left-separating bilinear map `B`, `ker (B x) ≤ ker (B y)` forces `y ∈ K ∙ x`. For
`B = associated Q` this locates the critical points of the polar functional `associated Q y` on
the unit quadric `{Q = 1}`: `y = c • x` with `c ^ 2 = Q y`.

## ii. Key results

* `LinearMap.SeparatingLeft.mem_span_singleton_of_ker_le`: kernel inclusion forces
  proportionality.
* `LinearMap.linearIndependent_of_isOrthoᵢ_of_ne_zero`: an orthogonal family with one nonzero,
  possibly isotropic, vector and all others anisotropic is independent.
* `QuadraticForm.prod_eq_det_sq_mul_discr`: norms of an orthogonal family and the discriminant.
* `QuadraticForm.discr_weightedSumSquares`: the discriminant of `∑ wᵢ xᵢ²` is `∏ wᵢ`.
* `QuadraticForm.toQuadraticMap_toBilin'_diagonal`, `QuadraticForm.associated_weightedSumSquares`:
  `∑ wᵢ xᵢ²` is the quadratic form of the diagonal matrix `diag w`, and its polar form is
  `x ⬝ᵥ diag w *ᵥ y`.
* `QuadraticForm.exists_eq_smul_of_discr_ne_zero`: in dimension `3`, the tangent line of a plane
  section `{Q = Q x} ∩ y^⊥` with `y` null is `K ∙ y`.
* `QuadraticForm.mul_mul_neg_of_discr_neg`: orthogonal triples have norms of negative product when
  `discr < 0` in dimension `3`.
* `QuadraticForm.mul_neg_of_discr_neg`: in dimension `3` with `discr < 0`, `Q` has opposite signs
  on `y` and on the tangent line of `{Q = Q x} ∩ y^⊥` at a positive `x`.
* `QuadraticForm.eq_smul_and_sq_eq_of_ker_le`: critical points of a polar functional on the unit
  quadric.

## iii. Table of contents

- A. Orthogonal frames, the discriminant, and critical points on a quadric

## iv. References

* `Mathlib.LinearAlgebra.QuadraticForm.Basic`
* `Mathlib.LinearAlgebra.Determinant`
* `Mathlib.LinearAlgebra.Dual.Lemmas`
-/

/-!
## A. Orthogonal frames, the discriminant, and critical points on a quadric
-/

public section

open Module Matrix QuadraticMap

/-- Kernel inclusion forces proportionality. For a left-separating bilinear map `B`, if
`B y` vanishes on the kernel of `B x`, then `y` is a multiple of `x`: `B y = c • B x` by
`mem_span_of_iInf_ker_le_ker` (no finite dimension needed), and separation lifts this to `y`. -/
lemma LinearMap.SeparatingLeft.mem_span_singleton_of_ker_le {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {B : M₁ →ₗ[K] M₂ →ₗ[K] K} (hB : B.SeparatingLeft) {x y : M₁}
    (h : LinearMap.ker (B x) ≤ LinearMap.ker (B y)) : y ∈ K ∙ x := by
  have h' : ⨅ _ : Unit, LinearMap.ker (B x) ≤ LinearMap.ker (B y) := by simpa using h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (mem_span_of_iInf_ker_le_ker h')
  refine Submodule.mem_span_singleton.2 ⟨c (), ?_⟩
  have : y - c () • x = 0 := hB _ fun z ↦ by
    have := LinearMap.congr_fun hc z
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      LinearMap.smul_apply, smul_eq_mul] at this
    simp [this]
  exact (sub_eq_zero.1 this).symm

/-- Orthogonal families with one isotropic vector. A `B`-orthogonal family is linearly
independent if one vector `v i₀` is nonzero and every other `v i` is anisotropic: pairing a
relation with `v i` kills its coefficient for `i ≠ i₀`, and then `v i₀ ≠ 0` kills the last one.
This extends `LinearMap.linearIndependent_of_isOrthoᵢ`, where every `v i` is anisotropic. -/
lemma LinearMap.linearIndependent_of_isOrthoᵢ_of_ne_zero {K K₁ V V₁ n : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Field K₁] [AddCommGroup V₁] [Module K₁ V₁]
    {I₁ I₁' : K₁ →+* K} {B : V₁ →ₛₗ[I₁] V₁ →ₛₗ[I₁'] V} {v : n → V₁} (hv₁ : B.IsOrthoᵢ v)
    {i₀ : n} (hv₀ : v i₀ ≠ 0) (hv₂ : ∀ i ≠ i₀, B (v i) (v i) ≠ 0) :
    LinearIndependent K₁ v := by
  classical
  rw [linearIndependent_iff']
  intro s w hs
  have hw : ∀ i ∈ s, i ≠ i₀ → w i = 0 := fun i hi hi₀ ↦ by
    have : B (∑ j ∈ s, w j • v j) (v i) = 0 := by rw [hs, map_zero, LinearMap.zero_apply]
    rw [B.map_sum₂, Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ by
      rw [map_smulₛₗ₂, isOrthoᵢ_def.1 hv₁ _ _ hji, smul_zero], map_smulₛₗ₂, smul_eq_zero,
      map_eq_zero] at this
    exact this.resolve_right (hv₂ i hi₀)
  intro i hi
  by_cases hi₀ : i = i₀
  · subst hi₀
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ by rw [hw j hj hji, zero_smul]] at hs
    exact (smul_eq_zero.1 hs).resolve_right hv₀
  · exact hw i hi hi₀

namespace QuadraticForm

section CommRing

variable {R V n : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  [Fintype n] [DecidableEq n]

/-- Orthogonal frames and the discriminant. For a pairwise `Q`-orthogonal family `v`, the
product of the norms `Q (v i)` is the discriminant of `Q` in the basis `b` times the square of
the determinant of `v` in `b`: the Gram matrix of `v` is diagonal and equals `Pᵀ (Q.toMatrix b) P`
for the coordinate matrix `P` of `v` (`QuadraticForm.discr_comp`). Over an ordered field this
reads signature off the discriminant, as in `QuadraticForm.mul_mul_neg_of_discr_neg`. -/
lemma prod_eq_det_sq_mul_discr (b : Basis n R V) (Q : QuadraticForm R V) {v : n → V}
    (hv : (associated Q).IsOrthoᵢ v) :
    ∏ i, Q (v i) = b.det v ^ 2 * Q.discr b := by
  have hd := discr_comp (b := b) b Q (b.constr ℕ v)
  have hM : QuadraticForm.toMatrix b (Q.comp (b.constr ℕ v)) =
      Matrix.diagonal fun i ↦ Q (v i) := by
    ext i j
    rw [toMatrix, LinearMap.toMatrix₂_apply, associated_comp, LinearMap.compl₁₂_apply,
      Basis.constr_basis, Basis.constr_basis]
    rcases eq_or_ne i j with rfl | hij
    · simp [associated_eq_self_apply]
    · simp [hv hij, hij]
  rw [discr, hM, det_diagonal, ← Basis.toMatrix_eq_toMatrix_constr, ← Basis.det_apply] at hd
  rw [hd, _root_.sq]

/-- The discriminant of a weighted sum of squares in the standard basis is the product of the
weights: the standard basis is orthogonal with norms `w i` (`QuadraticForm.prod_eq_det_sq_mul_discr`
with determinant `1`). So `diag (-1, 1, 1)` has discriminant `-1`. -/
lemma discr_weightedSumSquares (w : n → R) :
    QuadraticForm.discr (Pi.basisFun R n) (weightedSumSquares R w) = ∏ i, w i := by
  have := prod_eq_det_sq_mul_discr (Pi.basisFun R n) (weightedSumSquares R w)
    (v := Pi.basisFun R n) ?_
  · rw [Basis.det_self, one_pow, one_mul] at this
    simpa [Pi.single_apply] using this.symm
  · rw [LinearMap.isOrthoᵢ_def]
    intro i j hij
    rw [associated_apply, weightedSumSquares_apply,
      Fintype.sum_eq_add i j hij fun k hk ↦ by simp [hk.1, hk.2]]
    simp [weightedSumSquares_apply, Pi.single_apply, hij, hij.symm]

omit [Invertible (2 : R)] in
/-- `∑ wᵢ xᵢ²` is the quadratic form `x ⬝ᵥ diag w *ᵥ x` of the diagonal matrix `diag w`. -/
lemma toQuadraticMap_toBilin'_diagonal (w : n → R) :
    (Matrix.toBilin' (Matrix.diagonal w)).toQuadraticMap = weightedSumSquares R w := by
  ext x
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply', dotProduct,
    mulVec_diagonal, weightedSumSquares_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The polar form of `∑ wᵢ xᵢ²` is `x ⬝ᵥ diag w *ᵥ y`**: the symmetric bilinear form of the
diagonal matrix `diag w` (`QuadraticForm.toQuadraticMap_toBilin'_diagonal`,
`QuadraticMap.associated_left_inverse`). -/
lemma associated_weightedSumSquares (w : n → R) :
    associated (weightedSumSquares R w) = Matrix.toBilin' (Matrix.diagonal w) := by
  rw [← toQuadraticMap_toBilin'_diagonal]
  refine associated_left_inverse R fun x y ↦ ?_
  simp only [Matrix.toBilin'_apply', dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `QuadraticForm.prod_eq_det_sq_mul_discr` for three pairwise orthogonal vectors. -/
lemma mul_mul_eq_det_sq_mul_discr (b : Basis (Fin 3) R V) (Q : QuadraticForm R V) {x y z : V}
    (hxy : associated Q x y = 0) (hxz : associated Q x z = 0) (hyz : associated Q y z = 0) :
    Q x * Q y * Q z = b.det ![x, y, z] ^ 2 * Q.discr b := by
  have := prod_eq_det_sq_mul_discr b Q (v := ![x, y, z]) ?_
  · simpa [Fin.prod_univ_three, mul_assoc] using this
  · rw [LinearMap.isOrthoᵢ_def]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [isOrtho_comm]

end CommRing

section Field

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]

/-- Pairwise orthogonal `x, y, z` with `Q x ≠ 0`, `Q y ≠ 0` and `z ≠ 0` are linearly
independent, and `z` may be null: `LinearMap.linearIndependent_of_isOrthoᵢ_of_ne_zero` for
`associated Q`, whose diagonal is `Q`, with the possibly isotropic vector `z`. -/
lemma linearIndependent_of_associated_eq_zero {Q : QuadraticForm K V} {x y z : V}
    (hxy : associated Q x y = 0) (hxz : associated Q x z = 0) (hyz : associated Q y z = 0)
    (hx : Q x ≠ 0) (hy : Q y ≠ 0) (hz : z ≠ 0) : LinearIndependent K ![x, y, z] := by
  refine LinearMap.linearIndependent_of_isOrthoᵢ_of_ne_zero (B := associated Q) (i₀ := 2) ?_ hz
    fun i hi ↦ ?_
  · rw [LinearMap.isOrthoᵢ_def]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [isOrtho_comm]
  · fin_cases i <;> simp_all [associated_eq_self_apply]

/-- In dimension `3`, pairwise orthogonal `x, y, z` with `Q x ≠ 0`, `Q y ≠ 0` and `z ≠ 0` form a
basis (`QuadraticForm.linearIndependent_of_associated_eq_zero` and a dimension count), so their
determinant in any basis is nonzero. -/
lemma det_ne_zero_of_associated_eq_zero (b : Basis (Fin 3) K V) {Q : QuadraticForm K V}
    {x y z : V} (hxy : associated Q x y = 0) (hxz : associated Q x z = 0)
    (hyz : associated Q y z = 0) (hx : Q x ≠ 0) (hy : Q y ≠ 0) (hz : z ≠ 0) :
    b.det ![x, y, z] ≠ 0 := by
  have hli := linearIndependent_of_associated_eq_zero hxy hxz hyz hx hy hz
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_eq_card_basis b])
  exact ((b.is_basis_iff_det).1 ⟨hli, hsp⟩).ne_zero

/-- Null sections. In a nondegenerate `3`-dimensional space, if `y ≠ 0` is null and
orthogonal to a non-null `x`, every `z` orthogonal to both is a multiple of `y`: the tangent of
`{Q = Q x} ∩ y^⊥` at `x` is the null line `K ∙ y`. The triple product of norms vanishes, so by
`QuadraticForm.mul_mul_eq_det_sq_mul_discr` the vectors `x, y, z` are dependent, and pairing the
relation with `x` removes `x` from it. -/
lemma exists_eq_smul_of_discr_ne_zero (b : Basis (Fin 3) K V) {Q : QuadraticForm K V}
    (hQ : Q.discr b ≠ 0) {x y z : V} (hxy : associated Q x y = 0) (hxz : associated Q x z = 0)
    (hyz : associated Q y z = 0) (hx : Q x ≠ 0) (hy0 : y ≠ 0) (hy : Q y = 0) :
    ∃ c : K, z = c • y := by
  have h := mul_mul_eq_det_sq_mul_discr b Q hxy hxz hyz
  rw [hy, mul_zero, zero_mul, eq_comm, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at h
  have hdet : b.det ![x, y, z] = 0 := h.resolve_right hQ
  have hnli : ¬ LinearIndependent K ![x, y, z] := fun hli ↦ by
    have hsp := hli.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_eq_card_basis b])
    exact ((b.is_basis_iff_det).1 ⟨hli, hsp⟩).ne_zero hdet
  rw [Fintype.not_linearIndependent_iff] at hnli
  obtain ⟨g, hg, i, hi⟩ := hnli
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
  have h0 : g 0 = 0 := by
    have := congrArg (associated Q x) hg
    simpa [hxy, hxz, associated_eq_self_apply, hx] using this
  have h2 : g 2 ≠ 0 := by
    intro h2
    have h1 : g 1 ≠ 0 := by
      intro h1; fin_cases i <;> simp_all
    simp [h0, h2, h1, hy0] at hg
  refine ⟨-(g 2)⁻¹ * g 1, ?_⟩
  rw [h0, zero_smul, zero_add] at hg
  have hz : g 2 • z = -(g 1 • y) := eq_neg_of_add_eq_zero_right hg
  rw [← inv_smul_smul₀ h2 z, hz, smul_neg, smul_smul, neg_mul, neg_smul]

/-- Critical points of a polar functional. If `associated Q y` vanishes on the tangent
`ker (associated Q x)` of the unit quadric at `x` (`Q x = 1`), then `y = c • x` with critical
value `c = associated Q y x` and `c ^ 2 = Q y`: the critical values are the square roots of
`Q y` (`LinearMap.SeparatingLeft.mem_span_singleton_of_ker_le`). -/
lemma eq_smul_and_sq_eq_of_ker_le {Q : QuadraticForm K V}
    (hQ : (associated Q).SeparatingLeft) {x y : V} (hx : Q x = 1)
    (h : LinearMap.ker (associated Q x) ≤ LinearMap.ker (associated Q y)) :
    y = associated Q y x • x ∧ associated Q y x ^ 2 = Q y := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hQ.mem_span_singleton_of_ker_le h)
  have hc : associated Q (c • x) x = c := by
    rw [LinearMap.map_smul₂, associated_eq_self_apply, hx, smul_eq_mul, mul_one]
  rw [hc, QuadraticMap.map_smul, hx]
  simp [_root_.sq]

end Field

section LinearOrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]
  [AddCommGroup V] [Module K V]

/-- Orthogonal triples when `discr < 0`. In a `3`-dimensional space with `discr < 0`,
pairwise orthogonal `x, y, z` with `Q x ≠ 0`, `Q y ≠ 0` and `z ≠ 0` have norms of negative
product, so `z` is not null either: `Q x * Q y * Q z = det² * discr`
(`QuadraticForm.mul_mul_eq_det_sq_mul_discr`) with `det ≠ 0`
(`QuadraticForm.det_ne_zero_of_associated_eq_zero`). -/
lemma mul_mul_neg_of_discr_neg (b : Basis (Fin 3) K V) {Q : QuadraticForm K V}
    (hQ : Q.discr b < 0) {x y z : V} (hxy : associated Q x y = 0) (hxz : associated Q x z = 0)
    (hyz : associated Q y z = 0) (hx : Q x ≠ 0) (hy : Q y ≠ 0) (hz : z ≠ 0) :
    Q x * Q y * Q z < 0 := by
  rw [mul_mul_eq_det_sq_mul_discr b Q hxy hxz hyz]
  exact mul_neg_of_pos_of_neg
    (by positivity [det_ne_zero_of_associated_eq_zero b hxy hxz hyz hx hy hz]) hQ

/-- The sign of `Q` on a plane section. In a `3`-dimensional space with `discr < 0` (as for
`diag (-1, 1, 1)`), let `x` be positive and `y` orthogonal to it. Every nonzero `z` orthogonal to
both, i.e. tangent to `{Q = Q x} ∩ y^⊥` at `x`, has `Q z` of sign opposite to `Q y`. This is
`QuadraticForm.mul_mul_neg_of_discr_neg` divided by `Q x > 0`. -/
lemma mul_neg_of_discr_neg (b : Basis (Fin 3) K V) {Q : QuadraticForm K V}
    (hQ : Q.discr b < 0) {x y z : V} (hxy : associated Q x y = 0) (hxz : associated Q x z = 0)
    (hyz : associated Q y z = 0) (hx : 0 < Q x) (hy : Q y ≠ 0) (hz : z ≠ 0) : Q y * Q z < 0 := by
  have h := mul_mul_neg_of_discr_neg b hQ hxy hxz hyz hx.ne' hy hz
  rw [mul_assoc] at h
  exact neg_of_mul_neg_right h hx.le

end LinearOrderedField

end QuadraticForm
