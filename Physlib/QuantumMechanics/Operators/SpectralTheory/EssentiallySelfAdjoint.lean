/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint

/-!

# Spectral theory for essentially self-adjoint operators

## i. Overview

An operator `T` is essentially self-adjoint if its closure is self-adjoint. Many properties of
`T` follow from the corresponding results for the self-adjoint operator `T.closure`. In this
module we collect such properties.

For non-real `z` the operator `T.closure - z • 1` is surjective. Since `T` and `T.closure` have
the same defect numbers off the real axis, the defect numbers of `T` vanish there, and the range
of `T - z • 1` is dense.

When a symmetric operator `T` admits a `HilbertBasis` of eigenvectors lying in its domain, `T` is
essentially self-adjoint and the spectral properties of `T.closure` can be read off directly from
the basis eigenvalues: its point spectrum is the range of the eigenvalue family, its full spectrum
is the closure of that range, and any simple eigenvalue has a one-dimensional eigenspace spanned
by the corresponding basis vector.

## ii. Key results

- `IsEssentiallySelfAdjoint.mem_regularityDomain_of_im_ne_zero` : every non-real `z` lies in the
    regularity domain of an essentially self-adjoint operator.
- `IsEssentiallySelfAdjoint.defectNumber_eq_zero` : the defect numbers of an essentially
    self-adjoint operator vanish at every non-real `z`.
- `IsEssentiallySelfAdjoint.dense_range_sub_smul` : for an essentially self-adjoint operator the
    range of `T - z • 1` is dense for every non-real `z`.
- `IsSymmetric.isEssentiallySelfAdjoint_of_hilbertBasis` : a symmetric operator admitting a
    `HilbertBasis` of domain eigenvectors is essentially self-adjoint.
- `IsSymmetric.pointSpectrum_closure_eq_of_hilbertBasis` : the point spectrum of `T.closure` is
    `Set.range c`.
- `IsSymmetric.mem_ker_closure_sub_iff_mem_span_singleton_of_hilbertBasis` : a simple basis
    eigenvalue has one-dimensional eigenspace in `T.closure`.
- `IsSymmetric.spectrum_closure_eq_closure_range_of_hilbertBasis` : the spectrum of `T.closure` is
    `closure (Set.range c)`.

## iii. Table of contents

- A. Defect numbers and dense ranges
- B. Symmetric operators diagonalized by a Hilbert basis

## iv. References

* None.

-/

@[expose] public section

namespace LinearPMap

namespace IsEssentiallySelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hT : T.IsEssentiallySelfAdjoint)
include hT

/-!

## A. Defect numbers and dense ranges

-/

/-- Every non-real `z` lies in the regularity domain of an essentially self-adjoint operator. -/
lemma mem_regularityDomain_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∈ T.regularityDomain :=
  hT.isSymmetric.mem_regularityDomain_of_im_ne_zero hz

/-- The defect numbers of an essentially self-adjoint operator vanish at every non-real `z`:
`T.closure - z • 1` is surjective, and `T` has the same defect number as its closure. -/
lemma defectNumber_eq_zero {z : ℂ} (hz : z.im ≠ 0) : T.defectNumber z = 0 := by
  have hreg := hT.mem_regularityDomain_of_im_ne_zero hz
  rw [← defectNumber_closure hreg, hT.isClosable.closure_isClosed.defectNumber_eq_zero_iff
    (by rwa [regularityDomain_closure])]
  exact LinearMap.range_eq_top.mpr (IsSelfAdjoint.sub_smul_surjective hT hz)

/-- For an essentially self-adjoint operator the range of `T - z • 1` is dense for every
non-real `z`. -/
lemma dense_range_sub_smul {z : ℂ} (hz : z.im ≠ 0) :
    Dense ((T - z • 1).toFun.range : Set H) :=
  defectNumber_eq_zero_iff_dense.mp (hT.defectNumber_eq_zero hz)

end IsEssentiallySelfAdjoint

/-!

## B. Symmetric operators diagonalized by a Hilbert basis

-/

namespace IsSymmetric

open Complex ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hT : T.IsSymmetric)
include hT

omit [CompleteSpace H] hT in
/-- A symmetric operator admitting a `HilbertBasis` of domain vectors is densely defined. -/
lemma hasDenseDomain_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) :
    T.HasDenseDomain := by
  have hspan : Dense (Submodule.span ℂ (Set.range fun i => (v i : H)) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      show (Set.range fun i => (v i : H)) = Set.range b by ext; simp [hb]]
    exact b.dense_span
  exact hspan.mono (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i => (v i).2)

/-- A symmetric operator admitting a `HilbertBasis` of eigenvectors in its domain is
essentially self-adjoint. -/
lemma isEssentiallySelfAdjoint_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) :
    T.IsEssentiallySelfAdjoint := by
  refine hT.isEssentiallySelfAdjoint_of_dense_span_eigenvectors v hv ?_
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    show (Set.range fun i => (v i : H)) = Set.range b by ext; simp [hb]]
  exact b.dense_span

omit [CompleteSpace H] in
/-- Every eigenvalue attached to a `HilbertBasis` of domain eigenvectors of a symmetric operator is
real (`conj (c i) = c i`). -/
lemma conj_eigenvalue_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) (i : ι) :
    conj (c i) = c i := by
  have hnorm : ⟪(v i : H), (v i : H)⟫_ℂ = 1 := by
    rw [← hb i, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hsym := hT (v i) (v i)
  rw [hv i, inner_smul_left, inner_smul_right, hnorm, mul_one, mul_one] at hsym
  exact hsym

/-- If `b` is a `HilbertBasis` of eigenvectors of a symmetric operator `T` with eigenvalues `c`,
then `⟪b i, T.closure x⟫ = c i * ⟪b i, x⟫` for every `x` in the domain of `T.closure`. -/
lemma inner_hilbertBasis_closure_apply {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) (x : T.closure.domain) (i : ι) :
    ⟪b i, T.closure x⟫_ℂ = c i * ⟪b i, (x : H)⟫_ℂ := by
  have hdense := hasDenseDomain_of_hilbertBasis b hb
  let w : T.closure.domain := ⟨v i, T.le_closure.1 (v i).2⟩
  have hw_coe : (w : H) = b i := (hb i).symm
  have hw_apply : T.closure w = c i • b i := by
    have hle := @T.le_closure.2 (v i) w rfl
    rw [← hle, hv i, hb i]
  calc
    ⟪b i, T.closure x⟫_ℂ = ⟪(w : H), T.closure x⟫_ℂ := by rw [hw_coe]
    _ = ⟪T.closure w, (x : H)⟫_ℂ := ((hT.closure hdense) w x).symm
    _ = conj (c i) * ⟪b i, (x : H)⟫_ℂ := by rw [hw_apply, inner_smul_left]
    _ = c i * ⟪b i, (x : H)⟫_ℂ := by rw [hT.conj_eigenvalue_of_hilbertBasis b hb hv i]

/-- Coordinates of `(T.closure - z • 1) x` along a `HilbertBasis` of eigenvectors of `T`. -/
lemma inner_hilbertBasis_closure_sub_apply {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) {z : ℂ}
    (x : (T.closure - z • 1).domain) (i : ι) :
    ⟪b i, (T.closure - z • 1) x⟫_ℂ = (c i - z) * ⟪b i, (x : H)⟫_ℂ := by
  let x' : T.closure.domain := ⟨x, x.2.1⟩
  have hx : (T.closure - z • 1) x = T.closure x' - z • (x : H) := rfl
  rw [hx, inner_sub_right, inner_smul_right,
    hT.inner_hilbertBasis_closure_apply b hb hv x' i, sub_mul]

/-- A vector `x` lies in `ker (T.closure - z • 1)` if and only if `⟪b i, x⟫ = 0` for every
basis index `i` with `c i ≠ z`. -/
lemma mem_ker_closure_sub_iff_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) {z : ℂ}
    (x : (T.closure - z • 1).domain) :
    x ∈ (T.closure - z • 1).toFun.ker ↔ ∀ i, c i ≠ z → ⟪b i, (x : H)⟫_ℂ = 0 := by
  rw [LinearMap.mem_ker, toFun_eq_coe, ← b.repr.map_eq_zero_iff, lp.ext_iff]
  simp only [funext_iff, FunLike.coe_zero, Pi.zero_apply, b.repr_apply_apply,
    hT.inner_hilbertBasis_closure_sub_apply b hb hv x, mul_eq_zero, sub_eq_zero,
    or_iff_not_imp_left]

/-- If `b` is a `HilbertBasis` of domain eigenvectors of a symmetric operator `T` with eigenvalues
`c`, then the point spectrum of `T.closure` is `Set.range c`. -/
lemma pointSpectrum_closure_eq_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) :
    σᵖ T.closure = Set.range c := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    by_contra hz_not
    obtain ⟨x, hx_ker, hx_ne⟩ := (Submodule.ne_bot_iff _).mp hz
    have horth : ∀ i, ⟪b i, (x : H)⟫_ℂ = 0 := fun i =>
      (hT.mem_ker_closure_sub_iff_of_hilbertBasis b hb hv x).mp hx_ker i
        (fun h => hz_not ⟨i, h⟩)
    apply hx_ne
    apply Subtype.ext
    apply b.repr.injective
    ext i
    simp [b.repr_apply_apply, horth i]
  · rintro _ ⟨i, rfl⟩
    let w : T.closure.domain := ⟨v i, T.le_closure.1 (v i).2⟩
    refine IsEigenvector.mem_pointSpectrum (x := w) ⟨?_, ?_⟩
    · have hle := @T.le_closure.2 (v i) w rfl
      simpa [w] using hle.symm.trans (hv i)
    · intro h0
      have hnorm := b.orthonormal.1 i
      rw [hb i, show (v i : H) = (w : H) from rfl, h0, norm_zero] at hnorm
      exact zero_ne_one hnorm

/-- If `b` is a `HilbertBasis` of domain eigenvectors of a symmetric operator `T` with eigenvalues
`c`, then the point spectrum of `T` itself is also `Set.range c`. -/
lemma pointSpectrum_eq_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) :
    σᵖ T = Set.range c := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← hT.pointSpectrum_closure_eq_of_hilbertBasis b hb hv]
    intro z hz
    obtain ⟨x, hx_ker, hx_ne⟩ := (Submodule.ne_bot_iff _).mp hz
    refine (Submodule.ne_bot_iff _).mpr
      ⟨⟨x, T.le_closure.1 x.2.1, Submodule.mem_top⟩, ?_, fun h => hx_ne (Subtype.ext ?_)⟩
    · have hle := @T.le_closure.2 ⟨x, x.2.1⟩ ⟨x, T.le_closure.1 x.2.1⟩ rfl
      rw [LinearMap.mem_ker, toFun_eq_coe, sub_apply] at hx_ker ⊢
      exact hle ▸ hx_ker
    · simpa using congrArg Subtype.val h
  · rintro _ ⟨i, rfl⟩
    refine IsEigenvector.mem_pointSpectrum (x := v i) ⟨hv i, ?_⟩
    intro h0
    have hnorm := b.orthonormal.1 i
    rw [hb i, h0, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- If `c i₀` is a simple eigenvalue (`∀ j ≠ i₀, c j ≠ c i₀`) for a `HilbertBasis` of domain
eigenvectors of `T`, then `ker (T.closure - c i₀ • 1)` consists precisely of scalar multiples of
`b i₀`. -/
lemma mem_ker_closure_sub_iff_mem_span_singleton_of_hilbertBasis {ι : Type*}
    (b : HilbertBasis ι ℂ H) {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) {i₀ : ι} (hsimple : ∀ j, j ≠ i₀ → c j ≠ c i₀)
    (x : (T.closure - c i₀ • 1).domain) :
    x ∈ (T.closure - c i₀ • 1).toFun.ker ↔ (x : H) ∈ Submodule.span ℂ {b i₀} := by
  rw [hT.mem_ker_closure_sub_iff_of_hilbertBasis b hb hv x, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨⟪b i₀, (x : H)⟫_ℂ, ?_⟩
    apply b.repr.injective
    apply lp.ext
    funext j
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_smul_right]
    rcases eq_or_ne j i₀ with rfl | hj
    · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
      simp
    · rw [b.orthonormal.2 hj, mul_zero, hx j (hsimple j hj)]
  · rintro ⟨a, ha⟩ j hj
    have hj' : j ≠ i₀ := fun h => hj (h ▸ rfl)
    rw [← ha, inner_smul_right, b.orthonormal.2 hj', mul_zero]

/-- Lower bound on `T - z • 1` from a uniform lower bound `δ ≤ ‖c i - z‖` on the eigenvalues of a
`HilbertBasis` of domain eigenvectors. -/
lemma isLowerBound_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ i, δ ≤ ‖c i - z‖) :
    IsLowerBound T z δ := by
  intro x
  have hcoord (i : ι) :
      ‖((δ : ℂ) • b.repr (x : H)) i‖ ≤ ‖b.repr (T x - z • (x : H)) i‖ := by
    let x' : (T.closure - z • 1).domain := ⟨x, T.le_closure.1 x.2, Submodule.mem_top⟩
    have hx' : (T.closure - z • 1) x' = T x - z • (x : H) := by
      have hle := @T.le_closure.2 x ⟨x, T.le_closure.1 x.2⟩ rfl
      simpa [sub_apply, x'] using congrArg (· - z • (x : H)) hle.symm
    rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hδ, b.repr_apply_apply,
      b.repr_apply_apply, ← hx', hT.inner_hilbertBasis_closure_sub_apply b hb hv x' i, norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)
  have hlp := lp.norm_mono (by norm_num) hcoord
  rwa [norm_smul, Complex.norm_of_nonneg hδ, b.repr.norm_map, b.repr.norm_map] at hlp

/-- If `b` is a `HilbertBasis` of domain eigenvectors of a symmetric operator `T` with eigenvalues
`c`, then the spectrum of the self-adjoint closure `T.closure` is the closure of `Set.range c`. -/
lemma spectrum_closure_eq_closure_range_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) :
    σ T.closure = _root_.closure (Set.range c) := by
  have hesa : T.IsEssentiallySelfAdjoint := hT.isEssentiallySelfAdjoint_of_hilbertBasis b hb hv
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    by_contra hz_not
    apply hz
    rw [IsSelfAdjoint.resolventSet'_eq_regularityDomain hesa, T.regularityDomain_closure]
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine ⟨1, zero_lt_one, fun x => ?_⟩
      have hx0 : (x : H) = 0 := b.repr.injective (Subsingleton.elim _ _)
      simp [hx0]
    · refine ⟨Metric.infDist z (Set.range c),
        (Metric.infDist_pos_iff_notMem_closure (Set.range_nonempty c)).mp hz_not,
        hT.isLowerBound_of_hilbertBasis b hb hv Metric.infDist_nonneg fun i => ?_⟩
      rw [← dist_eq_norm, dist_comm]
      exact Metric.infDist_le_dist_of_mem ⟨i, rfl⟩
  · rw [← hT.pointSpectrum_closure_eq_of_hilbertBasis b hb hv]
    exact closure_minimal T.closure.pointSpectrum_subset_spectrum T.closure.spectrum_isClosed

/-- When `Set.range c` is closed in `ℂ`, the spectrum of `T.closure` equals `Set.range c`. -/
lemma spectrum_closure_eq_range_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {v : ι → T.domain} (hb : ∀ i, b i = (v i : H)) {c : ι → ℂ}
    (hv : ∀ i, T (v i) = c i • (v i : H)) (hcl : _root_.IsClosed (Set.range c)) :
    σ T.closure = Set.range c := by
  rw [hT.spectrum_closure_eq_closure_range_of_hilbertBasis b hb hv, hcl.closure_eq]

end IsSymmetric

end LinearPMap
