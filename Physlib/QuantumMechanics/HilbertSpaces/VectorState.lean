/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.QuantumMechanics.HilbertSpaces.Basic

/-!
# Vector states

The vector state of a ray of a Hilbert space.

## i. Overview

A vector `v` of the Hilbert space `H` defines the positive functional `A ↦ ⟪v, A v⟫` on the
bounded operators. Dividing by `‖v‖²` normalizes it to a state. This state only depends on the ray
through `v`. Different rays give different states.

The vector states determine the order of the observables. An observable `A` is smaller than an
observable `B` exactly when its expectation value is smaller in every vector state.

## ii. Key results

- `QuantumMechanics.vectorFunctional` : the vector functional `A ↦ ⟪v, A v⟫` of a vector.
- `QuantumMechanics.vectorState` : the vector state of a ray.
- `QuantumMechanics.extend_vectorState_mk` : the vector state of `v` sends `A` to
  `⟪v, A v⟫ / ‖v‖²`.
- `QuantumMechanics.vectorState_inj` : different rays give different vector states.
- `QuantumMechanics.vectorStateOrderEmbedding` : observables are ordered exactly as their
  expectation values in the vector states.

## iii. Table of contents

- A. Vector states
- B. Projections onto subspaces
- C. The order of the observables

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap Projectivization
open scoped ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Vector states -/

/-- The vector functional `A ↦ ⟪v, A v⟫` of a vector `v`. -/
noncomputable def vectorFunctional (v : H) : 𝓑(H) →ₚ[ℂ] ℂ :=
  .mk₀ ((innerSL ℂ v).comp (apply ℂ H v)).toLinearMap
    fun _ hA ↦ (nonneg_iff_isPositive.mp hA).inner_nonneg_right v

/-- The vector state of a ray `p`, the vector functional of a unit vector on `p`. -/
noncomputable def vectorState (p : ℙ ℂ H) : (quantum H).State :=
  (State.complexEquiv 𝓑(H)).symm ⟨vectorFunctional (((‖p.rep‖⁻¹ : ℝ) : ℂ) • p.rep), by
    change ⟪(((‖p.rep‖⁻¹ : ℝ) : ℂ) • p.rep), (1 : 𝓑(H)) (((‖p.rep‖⁻¹ : ℝ) : ℂ) • p.rep)⟫_ℂ = 1
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    simp [norm_smul, p.rep_ne_zero]⟩

TODO "Define the vector states of a representation of a C⋆-algebra on a Hilbert space."

/-- The vector state of the ray through `v` sends `A` to `⟪v, A v⟫ / ‖v‖²`. -/
lemma extend_vectorState_mk (v : H) (hv : v ≠ 0) (A : 𝓑(H)) :
    (vectorState (mk ℂ v hv)).extend A = ⟪v, A v⟫_ℂ / ‖v‖ ^ 2 := by
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℂ _ _ (rep_ne_zero _) hv).mp (mk_rep (mk ℂ v hv))
  have ht0 : t ≠ 0 := left_ne_zero_of_smul (ht ▸ rep_ne_zero (mk ℂ v hv))
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine (DFunLike.congr_fun
    (congrArg Subtype.val ((State.complexEquiv 𝓑(H)).apply_symm_apply _)) A).trans ?_
  change ⟪(((‖(mk ℂ v hv).rep‖⁻¹ : ℝ) : ℂ) • (mk ℂ v hv).rep),
    A ((((‖(mk ℂ v hv).rep‖⁻¹ : ℝ) : ℂ) • (mk ℂ v hv).rep))⟫_ℂ = _
  rw [← ht, smul_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', norm_mul, norm_smul, Complex.norm_real, norm_inv,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg t) (norm_nonneg v))]
  push_cast
  field_simp

/-- The expectation value of an observable `A` in the vector state of `v` is the Rayleigh quotient
`⟪v, A v⟫ / ‖v‖²`. -/
lemma vectorState_mk_apply (v : H) (hv : v ≠ 0) (A : (quantum H).Observables) :
    vectorState (mk ℂ v hv) A = (A : 𝓑(H)).rayleighQuotient v := by
  rw [← Complex.ofReal_re (vectorState _ A), ← State.extend_apply, extend_vectorState_mk,
    ← Complex.ofReal_pow, Complex.div_ofReal_re, rayleighQuotient, reApplyInnerSelf_apply,
    inner_re_symm, RCLike.re_eq_complex_re]

/-! ## B. Projections onto subspaces -/

/-- A vector state has value one on the projection onto a closed subspace `K` exactly when its
ray lies in `K`. -/
lemma extend_vectorState_starProjection_eq_one_iff (p : ℙ ℂ H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] :
    (vectorState p).extend K.starProjection = 1 ↔ p.submodule ≤ K := by
  induction p using Projectivization.ind with | h v hv => ?_
  have hv' : (‖v‖ : ℂ) ^ 2 ≠ 0 := by simpa using hv
  have hP : K.starProjection (K.starProjection v) = K.starProjection v := by
    simpa using DFunLike.congr_fun K.isIdempotentElem_starProjection.eq v
  have hinner : ⟪v, K.starProjection v⟫_ℂ = (‖K.starProjection v‖ : ℂ) ^ 2 := by
    conv_lhs => rw [← hP]
    rw [← K.inner_starProjection_left_eq_right, inner_self_eq_norm_sq_to_K]
    rfl
  rw [extend_vectorState_mk, submodule_mk, Submodule.span_singleton_le_iff_mem,
    K.mem_iff_norm_starProjection, div_eq_one_iff_eq hv', hinner]
  exact_mod_cast pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero

/-- Different rays give different vector states. -/
lemma vectorState_inj {p q : ℙ ℂ H} : vectorState p = vectorState q ↔ p = q := by
  refine ⟨fun h ↦ submodule_injective (Submodule.eq_of_le_of_finrank_eq ?_
    (by rw [finrank_submodule, finrank_submodule])), congrArg vectorState⟩
  rw [← extend_vectorState_starProjection_eq_one_iff, h]
  exact (extend_vectorState_starProjection_eq_one_iff q _).mpr le_rfl

/-! ## C. The order of the observables -/

/-- Observables are ordered exactly as their expectation values in the vector states. -/
lemma le_iff_forall_vectorState_le {A B : (quantum H).Observables} :
    A ≤ B ↔ ∀ p, vectorState p A ≤ vectorState p B := by
  refine ⟨fun h p ↦ OrderHomClass.mono (vectorState p) h, ?_⟩
  intro h
  refine le_def.mpr ⟨(B - A).2.isSymmetric, ?_⟩
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [reApplyInnerSelf_apply]
  have hp := sub_nonneg.mpr (h (mk ℂ x hx))
  rwa [← map_sub, vectorState_mk_apply, le_div_iff₀ (by positivity), zero_mul] at hp

/-- The map sending an observable to its expectation values in the vector states. Observables
are ordered exactly as these expectation values. -/
noncomputable def vectorStateOrderEmbedding : (quantum H).Observables ↪o (ℙ ℂ H → ℝ) :=
  .ofMapLEIff (fun A p ↦ vectorState p A) fun _ _ ↦ le_iff_forall_vectorState_le.symm

@[simp]
lemma vectorStateOrderEmbedding_apply (A : (quantum H).Observables) (p : ℙ ℂ H) :
    vectorStateOrderEmbedding A p = vectorState p A := rfl

end QuantumMechanics
