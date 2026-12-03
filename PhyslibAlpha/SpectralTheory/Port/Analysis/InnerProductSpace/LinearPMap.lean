/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Krystian Nowakowski
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Tactic.LinearCombination

/-!
# Surjectivity criterion for self-adjointness

A symmetric partial operator is self-adjoint if the shifts by a scalar and its conjugate are
surjective. The real shift case is used to establish self-adjointness of `T†T`.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/LinearPMap.lean`, with the author's permission.
-/

public section

open ComplexConjugate InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Basic criterion for self-adjointness: a symmetric operator with `T - z` and `T - conj z`
both surjective is self-adjoint. For `y ∈ dom T†`, solve `(T - conj z) x = (T† - conj z) y`;
then `y - x` is orthogonal to the range of `T - z`, which is everything, so `y = x ∈ dom T`.
Density of the domain is not assumed: a vector orthogonal to `dom T` is `(T - z) x` with `x`
orthogonal to the range of `T - conj z`, so it vanishes. -/
theorem isSelfAdjoint_of_isFormalAdjoint_self_of_surjective [CompleteSpace E] {T : E →ₗ.[𝕜] E}
    (hT : T.IsFormalAdjoint T) {z : 𝕜}
    (hz : Function.Surjective fun x : T.domain => T x - z • (x : E))
    (hz' : Function.Surjective fun x : T.domain => T x - conj z • (x : E)) :
    IsSelfAdjoint T := by
  have hdense : Dense (T.domain : Set E) := by
    refine Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr ((Submodule.eq_bot_iff _).mpr fun v hv => ?_))
    obtain ⟨x, rfl⟩ := hz v
    have hx : ∀ u : T.domain, ⟪(x : E), T u - conj z • (u : E)⟫ = 0 := fun u => by
      have h0 := (Submodule.mem_orthogonal' _ _).mp hv u u.2
      rw [inner_sub_left, inner_smul_left, hT x u] at h0
      rw [inner_sub_right, inner_smul_right]
      exact h0
    obtain ⟨u, hu⟩ := hz' x
    have h0 := hx u
    simp only at hu
    rw [hu, inner_self_eq_zero] at h0
    simp [(Submodule.coe_eq_zero).mp h0]
  have hle : T ≤ T† := hT.le_adjoint hdense
  have hadj : T†.IsFormalAdjoint T := adjoint_isFormalAdjoint hdense
  refine isSelfAdjoint_def.mpr (eq_of_le_of_domain_eq hle (le_antisymm hle.1 ?_)).symm
  intro y hy
  obtain ⟨x, hx⟩ := hz' (T† ⟨y, hy⟩ - conj z • y)
  simp only at hx
  have horth : ∀ u : T.domain, ⟪y - (x : E), T u - z • (u : E)⟫ = 0 := fun u => by
    have h2 := congrArg (fun v => ⟪v, (u : E)⟫) hx
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_conj] at h2
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      ← hadj ⟨y, hy⟩ u, ← hT x u]
    linear_combination -h2
  obtain ⟨u, hu⟩ := hz (y - (x : E))
  have h0 := horth u
  simp only at hu
  rw [hu, inner_self_eq_zero, sub_eq_zero] at h0
  exact h0 ▸ x.2

/-- Basic criterion at a real point: a symmetric operator with `T - r` surjective for one real
`r` is self-adjoint, since `conj r = r` makes the one surjectivity serve both sides of
`isSelfAdjoint_of_isFormalAdjoint_self_of_surjective`. -/
theorem isSelfAdjoint_of_isFormalAdjoint_self_of_surjective_ofReal [CompleteSpace E]
    {T : E →ₗ.[𝕜] E} (hT : T.IsFormalAdjoint T) {r : ℝ}
    (hr : Function.Surjective fun x : T.domain => T x - (r : 𝕜) • (x : E)) : IsSelfAdjoint T :=
  isSelfAdjoint_of_isFormalAdjoint_self_of_surjective hT hr (by rwa [RCLike.conj_ofReal])

end LinearPMap
