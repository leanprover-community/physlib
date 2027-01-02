/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem, Nikolai Kashcheev
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.ProbabilisticTheory.CStarAlgebra.Statistics
public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import Physlib.QuantumMechanics.Operators.Covariance

/-!
# Vector states

The vector state of a ray and the fluctuations of observables in that state.

## i. Overview

A vector `v` of the Hilbert space `H` defines the positive functional `A ↦ ⟪v, A v⟫` on the
bounded operators. Dividing by `‖v‖²` normalizes it to a state. This state only depends on the ray
through `v`. Different rays give different states.

## ii. Key results

- `QuantumMechanics.vectorFunctional` : the vector functional `A ↦ ⟪v, A v⟫` of a vector.
- `QuantumMechanics.vectorState` : the vector state of a ray.
- `QuantumMechanics.extend_vectorState_mk` : the vector state of `v` sends `A` to
  `⟪v, A v⟫ / ‖v‖²`.
- `QuantumMechanics.vectorState_mk_apply_eq_expectedValue` gives the mean on a unit representative.
- `QuantumMechanics.centered_vectorState_mk_apply` identifies the fluctuation vector.
- `QuantumMechanics.extend_vectorState_mk_centered_mul` gives the inner product of fluctuations.
- `QuantumMechanics.covariance_vectorState_mk` and `QuantumMechanics.variance_vectorState_mk`
  relate the statistics of the ray state to those of restricted observables.
- `QuantumMechanics.vectorState_inj` : different rays give different vector states.

## iii. Table of contents

- A. Vector states
- B. Expectation values and fluctuations
- C. Projections onto subspaces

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

/-!
## B. Expectation values and fluctuations

In the ray state `ω` with unit representative `v`, the fluctuation vector of a bounded
self-adjoint observable `a` is `a v - (ω a) • v`.
Its squared norm gives the variance. The real part of the inner product of two such vectors
gives the covariance. Restricting each observable to a domain containing `v` preserves both.
-/

section Fluctuations

variable (v : H) (hv : v ≠ 0) (hn : ‖v‖ = 1)
variable (a b : selfAdjoint 𝓑(H))
variable {D E : Submodule ℂ H} (hD : v ∈ D) (hE : v ∈ E)

local notation "ω" => vectorState (mk ℂ v hv)
include hn

/-- The ray-state mean agrees with the restricted operator expectation on a unit vector. -/
lemma vectorState_mk_apply_eq_expectedValue :
    ω a = LinearPMap.expectedValue (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ := by
  have h := (ω).extend_apply a
  rw [extend_vectorState_mk, hn] at h
  simpa [LinearPMap.expectedValue_eq_re_inner, LinearMap.toPMap_apply] using
    (congrArg Complex.re h).symm

/-- An observable and its restriction give the same fluctuation vector for any unit vector
in the restricted domain. -/
lemma centered_vectorState_mk_apply :
    ((ω).centered a : 𝓑(H)) v = LinearPMap.centered (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ := by
  rw [State.coe_centered, LinearPMap.centered_eq,
    vectorState_mk_apply_eq_expectedValue v hv hn a hD]
  simp [LinearMap.toPMap_apply]

/-- In a ray state, the expectation of the product of two centered observables equals the
inner product of their fluctuation vectors on a unit representative. -/
lemma extend_vectorState_mk_centered_mul :
    (ω).extend (((ω).centered a : 𝓑(H)) * (ω).centered b) =
      ⟪((ω).centered a : 𝓑(H)) v, ((ω).centered b : 𝓑(H)) v⟫_ℂ := by
  rw [extend_vectorState_mk, hn]
  simp only [Complex.ofReal_one, one_pow, div_one, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ((ω).centered a).2) v _ |>.symm

/-- For a unit vector in both domains, the restricted observables have the same covariance
as the original observables in the corresponding ray state. -/
lemma covariance_vectorState_mk :
    (ω).covariance a b = LinearPMap.covariance (a.val.toLinearMap.toPMap D)
      (b.val.toLinearMap.toPMap E) ⟨v, hD⟩ hE := by
  rw [LinearPMap.covariance_eq_re_inner_centered, ← centered_vectorState_mk_apply v hv hn a hD,
    ← centered_vectorState_mk_apply v hv hn b hE]
  exact congrArg Complex.re (extend_vectorState_mk_centered_mul v hv hn a b)

/-- For a unit vector in its domain, the restricted observable has the same variance as
the original observable in the corresponding ray state. -/
lemma variance_vectorState_mk :
    (ω).variance a = LinearPMap.variance (a.val.toLinearMap.toPMap D) ⟨v, hD⟩ := by
  rw [State.variance_eq_covariance, covariance_vectorState_mk v hv hn a a hD hD,
    LinearPMap.covariance_self_eq_variance]

end Fluctuations

/-! ## C. Projections onto subspaces -/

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

end QuantumMechanics
