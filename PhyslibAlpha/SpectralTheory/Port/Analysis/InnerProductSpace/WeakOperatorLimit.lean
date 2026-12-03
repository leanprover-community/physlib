/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Compactness.Compact

/-!
# Weak-operator limits of norm-bounded families

For maps from a normed space into a Hilbert space, a norm-bounded family whose coefficients
`⟪T i x, y⟫` all converge has a weak-operator limit with the same norm bound. The domain need
not be Hilbert or complete.

Search at pin `d13f23b7` in `Analysis/LocallyConvex/WeakOperatorTopology`,
`Analysis/Normed/Module/WeakDual` and `Analysis/InnerProductSpace/Dual` found the native topology,
sequential Banach–Alaoglu and Riesz representation, but no bounded operator subsequence theorem
with a separable domain and arbitrary Hilbert target. The proof here extracts countably many
scalar coefficients and uses the orthogonal complement for the remaining target directions.

## Main results

* `ContinuousLinearMap.exists_tendsto_inner_of_norm_le`: the weak-operator limit exists, with
  the norm bound, over any `RCLike` field and any filter.
* `ContinuousLinearMap.exists_tendsto_inner_subseq_of_norm_le`: a uniformly bounded sequence
  from a separable normed domain has a pointwise weakly convergent subsequence.
* `Submodule.mem_of_tendsto_inner`: closed-subspace membership passes to the weak limit.
* `ContinuousLinearMap.comp_eq_of_tendsto_inner`: bounded linear covariance passes to the limit.
* `ContinuousLinearMap.isSelfAdjoint_of_tendsto_inner`: a weak-operator limit of self-adjoint
  operators is self-adjoint.
* `ContinuousLinearMap.exists_tendsto_inner_of_norm_le_of_tendsto_inner_self`: over `ℂ`,
  convergence of the quadratic forms `⟪T i x, x⟫` alone suffices (polarisation).
* `ContinuousLinearMap.commute_of_tendsto_inner` / `commute_of_tendsto`: weak (hence strong)
  limits preserve commutation — the mechanism behind `f(T) ∈ {T}''` in
  [Blackadar, I.4.3.1–2][blackadar2006operator].

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/WeakOperatorLimit.lean`, with the author's permission.
-/

@[expose] public section

open Filter Topology Set TopologicalSpace
open scoped InnerProductSpace

namespace InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Weak limits from a total set: a bounded sequence `wₙ` whose coefficients `⟪wₙ, v⟫`
converge for `v` in a set with dense span has a weak limit `w`: `⟪wₙ, v⟫ → ⟪w, v⟫` for every `v`,
and `‖w‖ ≤ R`. -/
theorem exists_tendsto_inner_of_dense_span {s : Set H}
    (hs : Dense (Submodule.span 𝕜 s : Set H)) {w : ℕ → H} {R : ℝ} (hw : ∀ n, ‖w n‖ ≤ R)
    (hconv : ∀ v ∈ s, ∃ l, Tendsto (fun n ↦ ⟪w n, v⟫_𝕜) atTop (𝓝 l)) :
    ∃ w' : H, (∀ v, Tendsto (fun n ↦ ⟪w n, v⟫_𝕜) atTop (𝓝 ⟪w', v⟫_𝕜)) ∧ ‖w'‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hw 0)
  -- the vectors along which the coefficients converge form a submodule
  let P : Submodule 𝕜 H :=
    { carrier := {v | ∃ l, Tendsto (fun n ↦ ⟪w n, v⟫_𝕜) atTop (𝓝 l)}
      add_mem' := fun {a b} ⟨la, ha⟩ ⟨lb, hb⟩ ↦ ⟨la + lb, by
        simpa only [inner_add_right] using ha.add hb⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c a ⟨l, h⟩ ↦ ⟨c * l, by
        simpa only [inner_smul_right] using h.const_mul c⟩ }
  have hspan : Submodule.span 𝕜 s ≤ P := Submodule.span_le.2 hconv
  -- it is closed: the coefficient functionals are uniformly bounded
  have hclosed : IsClosed (P : Set H) := by
    refine isClosed_of_closure_subset fun v hv ↦ ?_
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨u, huP, hu⟩ := Metric.mem_closure_iff.1 hv (ε / (3 * (R + 1))) (by positivity)
    obtain ⟨l, hl⟩ := huP
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hb (k : ℕ) : dist ⟪w k, v⟫_𝕜 ⟪w k, u⟫_𝕜 ≤ R * (ε / (3 * (R + 1))) := by
      rw [dist_eq_norm, ← inner_sub_right]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul (hw k) ?_ (norm_nonneg _) hR)
      rw [← dist_eq_norm]
      exact hu.le
    have hRε : R * (ε / (3 * (R + 1))) < ε / 3 := by
      rw [show ε / 3 = (R + 1) * (ε / (3 * (R + 1))) by field_simp]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    calc dist ⟪w m, v⟫_𝕜 ⟪w n, v⟫_𝕜
        ≤ dist ⟪w m, v⟫_𝕜 ⟪w m, u⟫_𝕜 + dist ⟪w m, u⟫_𝕜 ⟪w n, u⟫_𝕜 +
          dist ⟪w n, u⟫_𝕜 ⟪w n, v⟫_𝕜 := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          gcongr
          · exact (hb m).trans_lt hRε
          · exact hN m hm n hn
          · rw [dist_comm]
            exact (hb n).trans_lt hRε
      _ = ε := by ring
  have hall (v : H) : v ∈ P := by
    have : (P : Set H) = univ :=
      eq_univ_of_univ_subset (hs.closure_eq ▸ (closure_mono hspan).trans hclosed.closure_subset)
    rw [← SetLike.mem_coe, this]
    trivial
  choose φ hφ using hall
  -- the limit functional is linear and bounded
  let ψ : H →ₗ[𝕜] 𝕜 :=
    { toFun := φ
      map_add' := fun a b ↦ tendsto_nhds_unique (hφ (a + b)) (by
        simpa only [inner_add_right] using (hφ a).add (hφ b))
      map_smul' := fun c a ↦ tendsto_nhds_unique (hφ (c • a)) (by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using (hφ a).const_mul c) }
  have hψ (v : H) : ‖ψ v‖ ≤ R * ‖v‖ :=
    le_of_tendsto' (hφ v).norm fun n ↦ (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hw n) (norm_nonneg v))
  set Ψ : StrongDual 𝕜 H := ψ.mkContinuous R hψ
  refine ⟨(toDual 𝕜 H).symm Ψ, fun v ↦ ?_, ?_⟩
  · rw [toDual_symm_apply]
    exact hφ v
  · rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ hR hψ

/-- A set together with the orthogonal complement of its span spans a dense subspace. -/
theorem dense_span_union_orthogonal (s : Set H) :
    Dense (Submodule.span 𝕜 (s ∪ (Submodule.span 𝕜 s)ᗮ) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hv' : v ∈ (Submodule.span 𝕜 s)ᗮ :=
    Submodule.orthogonal_le (Submodule.span_mono subset_union_left) hv
  exact inner_self_eq_zero.1
    (Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_union_right _ hv')) hv)

end InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Weak-operator limits of norm-bounded families exist: if `‖T i‖ ≤ C` eventually and every
matrix coefficient `⟪T i x, y⟫` converges, then there is an operator `S` with `‖S‖ ≤ C` and
`⟪T i x, y⟫ → ⟪S x, y⟫` for all `x, y`.

The limit coefficients form a bounded sesquilinear map and the native Riesz isometry
`InnerProductSpace.toDual` turns it into the operator. The norm bound comes from
`‖S x‖² = ⟪S x, S x⟫ ≤ C ‖x‖ ‖S x‖`. -/
theorem exists_tendsto_inner_of_norm_le {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter ι} [l.NeBot]
    {T : ι → E →L[𝕜] H} {C : ℝ} (hC : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (h : ∀ (x : E) (y : H), ∃ c : 𝕜, Tendsto (fun i => inner 𝕜 (T i x) y) l (𝓝 c)) :
    ∃ S : E →L[𝕜] H, ‖S‖ ≤ C ∧
      ∀ x y, Tendsto (fun i => inner 𝕜 (T i x) y) l (𝓝 (inner 𝕜 (S x) y)) := by
  choose c hc using h
  have hC0 : 0 ≤ C := by
    obtain ⟨i, hi⟩ := hC.exists
    exact (norm_nonneg _).trans hi
  have hbound : ∀ x y, ‖c x y‖ ≤ C * ‖x‖ * ‖y‖ := by
    intro x y
    refine le_of_tendsto (hc x y).norm ?_
    filter_upwards [hC] with i hi
    calc ‖inner 𝕜 (T i x) y‖ ≤ ‖T i x‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ ‖T i‖ * ‖x‖ * ‖y‖ := by gcongr; exact le_opNorm _ _
      _ ≤ C * ‖x‖ * ‖y‖ := by gcongr
  let B : E →ₗ⋆[𝕜] H →ₗ[𝕜] 𝕜 := LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (RingHom.id 𝕜) c
    (fun x₁ x₂ y => tendsto_nhds_unique (hc (x₁ + x₂) y)
      (by simpa only [map_add, inner_add_left] using (hc x₁ y).add (hc x₂ y)))
    (fun r x y => tendsto_nhds_unique (hc (r • x) y)
      (by simpa only [map_smul, inner_smul_left, smul_eq_mul] using
        (hc x y).const_mul (starRingEnd 𝕜 r)))
    (fun x y₁ y₂ => tendsto_nhds_unique (hc x (y₁ + y₂))
      (by simpa only [inner_add_right] using (hc x y₁).add (hc x y₂)))
    (fun r x y => tendsto_nhds_unique (hc x (r • y))
      (by simpa only [inner_smul_right, smul_eq_mul, RingHom.id_apply] using
        (hc x y).const_mul r))
  let Bc : E →L⋆[𝕜] H →L[𝕜] 𝕜 := LinearMap.mkContinuous₂ B C hbound
  let S : E →L[𝕜] H :=
    (InnerProductSpace.toDual 𝕜 H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Bc
  have hSx (x : E) (y : H) : inner 𝕜 (S x) y = c x y := by
    change inner 𝕜 ((InnerProductSpace.toDual 𝕜 H).symm (Bc x)) y = c x y
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨S, ?_, fun x y => ?_⟩
  · refine opNorm_le_bound _ hC0 fun x => ?_
    set Sx := S x
    rcases eq_or_ne ‖Sx‖ 0 with h0 | h0
    · rw [h0]; positivity
    · have h1 : ‖Sx‖ ^ 2 = ‖inner 𝕜 Sx Sx‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      have h2 : ‖inner 𝕜 Sx Sx‖ ≤ C * ‖x‖ * ‖Sx‖ := by rw [hSx]; exact hbound x Sx
      have h3 : ‖Sx‖ * ‖Sx‖ ≤ (C * ‖x‖) * ‖Sx‖ := by nlinarith [h1, h2]
      exact le_of_mul_le_mul_right h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  · rw [hSx]
    exact hc x y

/-- Coefficient convergence on a dense subset of the domain suffices for a uniformly bounded
sequence of maps into a Hilbert space. The resulting operator keeps the original norm bound. -/
theorem exists_tendsto_inner_of_norm_le_of_dense {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {T : ℕ → E →L[𝕜] H}
    {s : Set E} (hs : Dense s) {C : ℝ} (hC : ∀ n, ‖T n‖ ≤ C)
    (h : ∀ x ∈ s, ∀ y : H, ∃ c : 𝕜,
      Tendsto (fun n ↦ inner 𝕜 (T n x) y) atTop (𝓝 c)) :
    ∃ S : E →L[𝕜] H, ‖S‖ ≤ C ∧ ∀ x y,
      Tendsto (fun n ↦ inner 𝕜 (T n x) y) atTop (𝓝 (inner 𝕜 (S x) y)) := by
  have hC0 : 0 ≤ C := (norm_nonneg (T 0)).trans (hC 0)
  refine exists_tendsto_inner_of_norm_le (Filter.Eventually.of_forall hC) fun x y ↦ ?_
  let R := C * ‖y‖
  have hR : 0 ≤ R := mul_nonneg hC0 (norm_nonneg y)
  have hclosed : IsClosed {x : E | ∃ c : 𝕜,
      Tendsto (fun n ↦ inner 𝕜 (T n x) y) atTop (𝓝 c)} := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    obtain ⟨u, ⟨c, hc⟩, hu⟩ := Metric.mem_closure_iff.1 hx
      (ε / (3 * (R + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hb (k : ℕ) : dist (inner 𝕜 (T k x) y) (inner 𝕜 (T k u) y) ≤
        R * (ε / (3 * (R + 1))) := by
      rw [dist_eq_norm, ← inner_sub_left, ← map_sub]
      calc
        _ ≤ ‖T k (x - u)‖ * ‖y‖ := norm_inner_le_norm _ _
        _ ≤ (C * ‖x - u‖) * ‖y‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg y)
          exact ((T k).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
        _ = R * ‖x - u‖ := by dsimp only [R]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hu.le) hR
    have hRε : R * (ε / (3 * (R + 1))) < ε / 3 := by
      rw [show ε / 3 = (R + 1) * (ε / (3 * (R + 1))) by field_simp]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    calc dist (inner 𝕜 (T m x) y) (inner 𝕜 (T n x) y)
        ≤ dist (inner 𝕜 (T m x) y) (inner 𝕜 (T m u) y) +
          dist (inner 𝕜 (T m u) y) (inner 𝕜 (T n u) y) +
          dist (inner 𝕜 (T n u) y) (inner 𝕜 (T n x) y) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact (hb m).trans_lt hRε
        · exact hN m hm n hn
        · rw [dist_comm]
          exact (hb n).trans_lt hRε
      _ = ε := by ring
  exact closure_minimal (fun u hu ↦ h u hu y) hclosed (hs x)

/-- Uniformly bounded maps from a separable normed space into any Hilbert space admit one
subsequence converging pointwise weakly, with the original operator norm bound. No separability
of the target is assumed: extraction uses only the countably many selected range vectors. -/
theorem exists_tendsto_inner_subseq_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    (T : ℕ → E →L[𝕜] H) {C : ℝ} (hC : ∀ n, ‖T n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : E →L[𝕜] H, ‖S‖ ≤ C ∧ ∀ x y,
      Tendsto (fun n ↦ inner 𝕜 (T (φ n) x) y) atTop (𝓝 (inner 𝕜 (S x) y)) := by
  let v := denseSeq E
  let w : ℕ × ℕ → H := fun j ↦ T j.1 (v j.2)
  let b : ℕ → (ℕ × (ℕ × ℕ)) → 𝕜 := fun n i ↦ inner 𝕜 (T n (v i.1)) (w i.2)
  let R : (ℕ × (ℕ × ℕ)) → ℝ := fun i ↦ C * ‖v i.1‖ * ‖w i.2‖
  let K : Set ((ℕ × (ℕ × ℕ)) → 𝕜) := {a | ∀ i, a i ∈ Metric.closedBall 0 (R i)}
  have hK : IsCompact K := isCompact_pi_infinite fun i ↦ isCompact_closedBall 0 (R i)
  have hb : ∀ n, b n ∈ K := by
    intro n i
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖inner 𝕜 (T n (v i.1)) (w i.2)‖ ≤ R i
    calc
      _ ≤ ‖T n (v i.1)‖ * ‖w i.2‖ := norm_inner_le_norm _ _
      _ ≤ (C * ‖v i.1‖) * ‖w i.2‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact ((T n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
      _ = R i := rfl
  obtain ⟨c, _, φ, hφ, hφc⟩ := hK.tendsto_subseq hb
  have hc (k : ℕ) (j : ℕ × ℕ) :
      Tendsto (fun n ↦ inner 𝕜 (T (φ n) (v k)) (w j)) atTop (𝓝 (c (k, j))) :=
    (tendsto_pi_nhds.1 hφc) (k, j)
  refine ⟨φ, hφ, ?_⟩
  refine exists_tendsto_inner_of_norm_le_of_dense (T := fun n ↦ T (φ n))
    (s := range v) (denseRange_denseSeq E) (fun n ↦ hC (φ n)) ?_
  rintro _ ⟨k, rfl⟩ y
  have htotal := InnerProductSpace.dense_span_union_orthogonal (𝕜 := 𝕜) (range w)
  have hconv : ∀ u ∈ range w ∪ (Submodule.span 𝕜 (range w))ᗮ,
      ∃ a : 𝕜, Tendsto (fun n ↦ inner 𝕜 (T (φ n) (v k)) u) atTop (𝓝 a) := by
    intro u hu
    rcases hu with ⟨j, rfl⟩ | hu
    · exact ⟨c (k, j), hc k j⟩
    · have hz (n : ℕ) : inner 𝕜 (T (φ n) (v k)) u = 0 := by
        apply (Submodule.span 𝕜 (range w)).inner_right_of_mem_orthogonal ?_ hu
        exact Submodule.subset_span ⟨(φ n, k), rfl⟩
      exact ⟨0, by simp only [hz]; exact tendsto_const_nhds⟩
  obtain ⟨a, ha, _⟩ := InnerProductSpace.exists_tendsto_inner_of_dense_span htotal
    (w := fun n ↦ T (φ n) (v k)) (R := C * ‖v k‖)
    (fun n ↦ ((T (φ n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC (φ n)) (norm_nonneg _))) hconv
  exact ⟨inner 𝕜 a y, ha y⟩

/-- A weak-operator limit of self-adjoint operators is self-adjoint. -/
theorem isSelfAdjoint_of_tendsto_inner {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → H →L[𝕜] H} (hT : ∀ i, IsSelfAdjoint (T i)) {S : H →L[𝕜] H}
    (h : ∀ x y, Tendsto (fun i => inner 𝕜 (T i x) y) l (𝓝 (inner 𝕜 (S x) y))) :
    IsSelfAdjoint S := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  refine tendsto_nhds_unique (h x y) ?_
  have := h y x
  have hconj : (fun i => inner 𝕜 (T i x) y) = fun i => inner 𝕜 x (T i y) := by
    funext i
    exact (hT i).isSymmetric x y
  rw [hconj]
  have h2 := (RCLike.continuous_conj.tendsto _).comp this
  simp only [Function.comp_def, inner_conj_symm] at h2
  exact h2

/-- Polarisation: over `ℂ`, convergence of the quadratic forms `⟪T i x, x⟫` for every `x`
already gives convergence of all matrix coefficients, hence a weak-operator limit. -/
theorem exists_tendsto_inner_of_norm_le_of_tendsto_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → H →L[ℂ] H} {C : ℝ} (hC : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (h : ∀ x : H, ∃ c : ℂ, Tendsto (fun i => inner ℂ (T i x) x) l (𝓝 c)) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ C ∧
      ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (S x) y)) := by
  refine exists_tendsto_inner_of_norm_le hC fun y x => ?_
  choose c hc using h
  refine ⟨(c (x + y) - c (x - y) + Complex.I * c (x + Complex.I • y)
    - Complex.I * c (x - Complex.I • y)) / 4, ?_⟩
  have hpol : ∀ i, inner ℂ (T i y) x
      = (inner ℂ (T i (x + y)) (x + y) - inner ℂ (T i (x - y)) (x - y)
      + Complex.I * inner ℂ (T i (x + Complex.I • y)) (x + Complex.I • y)
      - Complex.I * inner ℂ (T i (x - Complex.I • y)) (x - Complex.I • y)) / 4 :=
    fun i => inner_map_polarization (T i : H →ₗ[ℂ] H) x y
  simp_rw [hpol]
  exact ((((hc _).sub (hc _)).add ((hc _).const_mul _)).sub ((hc _).const_mul _)).div_const _

/-- Bounded linear covariance of a family passes to its pointwise weak limit. -/
theorem comp_eq_of_tendsto_inner {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter ι} [l.NeBot]
    {T : ι → E →L[𝕜] H} {S : E →L[𝕜] H} {A : E →L[𝕜] E} {B : H →L[𝕜] H}
    (hrel : ∀ᶠ i in l, T i ∘L A = B ∘L T i)
    (hweak : ∀ x y, Tendsto (fun i ↦ inner 𝕜 (T i x) y) l (𝓝 (inner 𝕜 (S x) y))) :
    S ∘L A = B ∘L S := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
  have h₁ := hweak (A x) y
  have h₂ := hweak x (adjoint B y)
  simp only [adjoint_inner_right] at h₂
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  exact hrel.mono fun i hi ↦ congrArg (fun M : E →L[𝕜] H ↦ inner 𝕜 (M x) y) hi

/-- Weak limits preserve commutation: if `b` commutes with every `T i` and `T i → S` in the
weak operator topology, then `b` commutes with `S`.

This is the mechanism behind `f(T) ∈ {T}''` in the Borel functional calculus
([Blackadar, I.4.3.1–2][blackadar2006operator]): each stage commutes with everything commuting
with `T` and the property passes to the limit. -/
theorem commute_of_tendsto_inner {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → H →L[𝕜] H}
    {S b : H →L[𝕜] H} (hcomm : ∀ᶠ i in l, Commute b (T i))
    (hweak : ∀ x y, Tendsto (fun i => inner 𝕜 (T i x) y) l (𝓝 (inner 𝕜 (S x) y))) :
    Commute b S := by
  have hrel : ∀ᶠ i in l, T i ∘L b = b ∘L T i := hcomm.mono fun i hi ↦ by
    ext x
    exact congrArg (fun M : H →L[𝕜] H ↦ M x) hi.eq.symm
  rw [Commute, SemiconjBy]
  exact (comp_eq_of_tendsto_inner hrel hweak).symm

/-- Strong limits preserve commutation: the special case of `commute_of_tendsto_inner` for
convergence of the orbits. -/
theorem commute_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → H →L[𝕜] H}
    {S b : H →L[𝕜] H} (hcomm : ∀ᶠ i in l, Commute b (T i))
    (htend : ∀ x, Tendsto (fun i => T i x) l (𝓝 (S x))) : Commute b S :=
  commute_of_tendsto_inner hcomm fun x _ => (htend x).inner tendsto_const_nhds

end ContinuousLinearMap

namespace Submodule

/-- Closed subspaces of a Hilbert space are closed under weak limits of arbitrary nets. -/
theorem mem_of_tendsto_inner {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {l : Filter ι} [l.NeBot]
    (S : Submodule 𝕜 H) (hS : IsClosed (S : Set H)) {v : ι → H} {w : H}
    (hweak : ∀ y, Tendsto (fun i ↦ inner 𝕜 (v i) y) l (𝓝 (inner 𝕜 w y)))
    (hmem : ∀ᶠ i in l, v i ∈ S) : w ∈ S := by
  have hSS : Sᗮᗮ = S := S.orthogonal_orthogonal_eq_closure.trans
    hS.submodule_topologicalClosure_eq
  rw [← hSS]
  apply ((Sᗮ).mem_orthogonal' w).2
  intro y hy
  refine tendsto_nhds_unique (hweak y) (tendsto_const_nhds.congr' ?_)
  exact hmem.mono fun i hi ↦ (S.inner_right_of_mem_orthogonal hi hy).symm

end Submodule
