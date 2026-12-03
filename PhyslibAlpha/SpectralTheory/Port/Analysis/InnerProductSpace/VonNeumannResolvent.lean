/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.LinearPMap
public import Physlib.Mathematics.ForMathlib.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Von Neumann's theorem: the bounded positive resolvent `(1 + T†T)⁻¹`

For a closed, densely defined operator `T : H →ₗ.[𝕜] H` on a real or complex Hilbert space,
von Neumann's theorem produces the bounded operator `B = (1 + T†T)⁻¹`
(`LinearPMap.vonNeumannResolvent`): it satisfies `T† (T (B h)) + B h = h` for every `h` and is
self-adjoint, positive, injective, with `‖B‖ ≤ 1`.

The composite `T†T` is `LinearPMap.adjointComp T = T† * T` in the monoid of partial linear
maps; it is self-adjoint and `T` is normal (`LinearPMap.IsNormal`) when it is closed,
densely defined and `T†T = TT†`.

## Implementation notes

`B` is read off the orthogonal projection onto the graph of `T` inside `WithLp 2 (H × H)`,
using the decomposition `H × H = Γ(T) ⊕ J Γ(T†)` with `J (x, y) = (-y, x)`.

## Main results

* `LinearPMap.graphLp`, `LinearPMap.mem_graphLp`, `LinearPMap.isClosed_graphLp`,
  `LinearPMap.hasOrthogonalProjection_graphLp`: the graph of `T` in `WithLp 2 (H × H)`
* `LinearPMap.vonNeumannResolvent`, `LinearPMap.vonNeumannResolvent_spec`:
  `B = (1 + T†T)⁻¹` and `T† (T (B h)) + B h = h`
* `LinearPMap.norm_vonNeumannResolvent_le_one`, `LinearPMap.isPositive_vonNeumannResolvent`,
  `LinearPMap.isSelfAdjoint_vonNeumannResolvent`, `LinearPMap.vonNeumannResolvent_isSymmetric`,
  `LinearPMap.vonNeumannResolvent_injective`, `LinearPMap.vonNeumannResolvent_apply_norm_le`
* `LinearPMap.exists_bounded_inverse_one_add_adjoint_comp`: von Neumann's theorem in
  resolvent form
* `LinearPMap.isSelfAdjoint_of_isFormalAdjoint_self_of_add_one_surjective`: a symmetric
  operator with `1 + S` surjective is self-adjoint
* `LinearPMap.adjointComp`, `LinearPMap.isSelfAdjoint_adjointComp`: `T†T` and its
  self-adjointness
* `LinearPMap.IsNormal`, `IsSelfAdjoint.isNormal`, `LinearPMap.IsNormal.vonNeumannResolvent_eq`

## References

* [N. Bourbaki, *Théories spectrales*, IV §4 no. 5 and §5 Def. 2][bourbaki2023spectral]
* [K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  §3.2 and §5.1][schmudgen2012unbounded]

## Pin `v4.34.1`

Its basic criterion `isSelfAdjoint_of_isFormalAdjoint_self_of_surjective` is not repeated here: the
version in `PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.LinearPMap` drops the density
hypothesis.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/VonNeumannResolvent.lean`, with the author's permission.
-/

open LinearPMap Submodule
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The graph of `T`, transported from `H × H` into the L²-product space `WithLp 2 (H × H)` via the
canonical continuous linear equivalence.  Carrying the graph into `WithLp 2 (H × H)` is what makes
the inner-product/orthogonal-projection machinery available. -/
def graphLp (T : H →ₗ.[𝕜] H) : Submodule 𝕜 (WithLp 2 (H × H)) :=
  T.graph.map (WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm.toLinearMap

omit [CompleteSpace H] in
@[simp] theorem mem_graphLp {T : H →ₗ.[𝕜] H} (w : WithLp 2 (H × H)) :
    w ∈ graphLp T ↔ (WithLp.ofLp w) ∈ T.graph := by
  simp only [graphLp, Submodule.mem_map]
  exact ⟨by rintro ⟨v, hv, rfl⟩; simpa using hv, fun hw => ⟨WithLp.ofLp w, hw, by simp⟩⟩

omit [CompleteSpace H] in
/-- If `T` is closed then its transported graph is a closed subspace of `WithLp 2 (H × H)`. -/
theorem isClosed_graphLp {T : H →ₗ.[𝕜] H} (hT : T.IsClosed) :
    _root_.IsClosed (graphLp T : Set (WithLp 2 (H × H))) := by
  have hset : (graphLp T : Set (WithLp 2 (H × H)))
      = (WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm '' (T.graph : Set (H × H)) := by
    rw [graphLp, Submodule.map_coe]; rfl
  rw [hset]
  exact ((WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm.toHomeomorph.isClosed_image).mpr hT

/-- The transported graph of a closed operator admits an orthogonal projection. -/
theorem hasOrthogonalProjection_graphLp {T : H →ₗ.[𝕜] H} (hT : T.IsClosed) :
    (graphLp T).HasOrthogonalProjection := by
  have : CompleteSpace (graphLp T) := (isClosed_graphLp hT).completeSpace_coe
  infer_instance

open Classical in
/-- The bounded operator `B = (1 + T†T)⁻¹` of von Neumann's theorem, defined as the first coordinate
of the orthogonal projection of `(h, 0)` onto the (closed) transported graph of `T`.

The definition is total: for an operator that is not closed the graph has no orthogonal
projection and the junk value is `0`, the same convention as `LinearPMap.adjoint` on a non-dense
domain. -/
def vonNeumannResolvent (T : H →ₗ.[𝕜] H) : H →L[𝕜] H :=
  if hclosed : T.IsClosed then
    haveI := hasOrthogonalProjection_graphLp hclosed
    (ContinuousLinearMap.fst 𝕜 H H).comp
      ((WithLp.prodContinuousLinearEquiv 2 𝕜 H H).toContinuousLinearMap.comp
        ((graphLp T).starProjection.comp
          ((WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inl 𝕜 H H))))
  else 0

theorem vonNeumannResolvent_of_not_isClosed {T : H →ₗ.[𝕜] H} (hT : ¬T.IsClosed) :
    vonNeumannResolvent T = 0 := dite_eq_right hT

theorem vonNeumannResolvent_apply (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed) (h : H) :
    vonNeumannResolvent T h =
      letI := hasOrthogonalProjection_graphLp hclosed
      (WithLp.ofLp ((graphLp T).starProjection
        ((WithLp.prodContinuousLinearEquiv 2 𝕜 H H).symm (h, 0)))).1 := by
  rw [vonNeumannResolvent, dite_eq_left hclosed]; rfl

/-- Von Neumann's theorem (resolvent form), per point. For closed densely-defined `T` and every
`h`, the bounded resolvent `B := vonNeumannResolvent T` satisfies `B h ∈ dom T`,
`T (B h) ∈ dom T†` and `T† (T (B h)) + B h = h`. -/
theorem vonNeumannResolvent_spec (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (h : H) :
    ∃ (hz : vonNeumannResolvent T h ∈ T.domain)
      (hTz : T ⟨vonNeumannResolvent T h, hz⟩ ∈ T†.domain),
      (T† ⟨T ⟨vonNeumannResolvent T h, hz⟩, hTz⟩)
        + vonNeumannResolvent T h = h := by
  have := hasOrthogonalProjection_graphLp hclosed
  set cle := WithLp.prodContinuousLinearEquiv 2 𝕜 H H with hcle
  set P := (graphLp T).starProjection (cle.symm (h, 0)) with hP
  have hBval : vonNeumannResolvent T h = (WithLp.ofLp P).1 :=
    vonNeumannResolvent_apply T hclosed h
  have hvofLp2 : ∀ p : H × H, WithLp.ofLp (cle.symm p) = p := fun _ => rfl
  have hPmem : P ∈ graphLp T := (graphLp T).starProjection_apply_mem _
  obtain ⟨z, hz1, hz2⟩ := (T.mem_graph_iff).mp ((mem_graphLp P).mp hPmem)
  have hBh : vonNeumannResolvent T h = (↑z : H) := by rw [hBval, hz1]
  have hzmem : vonNeumannResolvent T h ∈ T.domain := by rw [hBh]; exact z.2
  have horth : cle.symm (h, 0) - P ∈ (graphLp T)ᗮ :=
    (graphLp T).sub_starProjection_mem_orthogonal _
  have hkey : ∀ a : T.domain, (inner 𝕜 (h - ↑z) (↑a : H) : 𝕜) = inner 𝕜 (T z) (T a) := by
    intro a
    have hain : cle.symm ((↑a : H), T a) ∈ graphLp T := by rw [mem_graphLp]; exact T.mem_graph a
    have h0 := (Submodule.mem_orthogonal' _ _).mp horth (cle.symm ((↑a : H), T a)) hain
    rw [WithLp.prod_inner_apply, WithLp.ofLp_sub] at h0
    simp only [hvofLp2, Prod.fst_sub, Prod.snd_sub, ← hz1, ← hz2, zero_sub, inner_neg_left] at h0
    exact add_neg_eq_zero.mp h0
  have hTz_dom : T z ∈ T†.domain := mem_adjoint_domain_of_exists _ ⟨h - ↑z, fun a => hkey a⟩
  have hTval : T ⟨vonNeumannResolvent T h, hzmem⟩ = T z :=
    congrArg (↑T) (Subtype.ext hBh : (⟨vonNeumannResolvent T h, hzmem⟩ : T.domain) = z)
  have hTz_mem : T ⟨vonNeumannResolvent T h, hzmem⟩ ∈ T†.domain := by
    rw [hTval]; exact hTz_dom
  refine ⟨hzmem, hTz_mem, ?_⟩
  have hcong : (T† ⟨T ⟨vonNeumannResolvent T h, hzmem⟩, hTz_mem⟩) = T† ⟨T z, hTz_dom⟩ :=
    congrArg (↑T†) (Subtype.ext hTval :
      (⟨T ⟨vonNeumannResolvent T h, hzmem⟩, hTz_mem⟩ : T†.domain) = ⟨T z, hTz_dom⟩)
  have hTadj : (T† ⟨T z, hTz_dom⟩) = h - ↑z :=
    adjoint_apply_eq hdense ⟨T z, hTz_dom⟩ (fun a => hkey a)
  rw [hcong, hTadj, hBh]; abel

/-- `‖(1 + T†T)⁻¹‖ ≤ 1`: the first coordinate of an orthogonal projection of `(h, 0)` has norm
`≤ ‖h‖`. -/
theorem norm_vonNeumannResolvent_le_one (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed) :
    ‖vonNeumannResolvent T‖ ≤ 1 := by
  have := hasOrthogonalProjection_graphLp hclosed
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun h => ?_)
  rw [one_mul, vonNeumannResolvent_apply T hclosed]
  set cle := WithLp.prodContinuousLinearEquiv 2 𝕜 H H with hcle
  set P := (graphLp T).starProjection (cle.symm (h, 0)) with hP
  have hPle : ‖P‖ ≤ ‖cle.symm (h, 0)‖ := (graphLp T).norm_starProjection_apply_le _
  have hvn : ‖cle.symm (h, 0)‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [hcle, WithLp.prodContinuousLinearEquiv_symm_apply]
  have hPn : ‖P‖ ^ 2 = ‖(WithLp.ofLp P).1‖ ^ 2 + ‖(WithLp.ofLp P).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 P
  have hle2 : ‖(WithLp.ofLp P).1‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    have h1 : ‖(WithLp.ofLp P).1‖ ^ 2 ≤ ‖P‖ ^ 2 := by
      rw [hPn]; nlinarith [sq_nonneg ‖(WithLp.ofLp P).2‖]
    have h2 : ‖P‖ ^ 2 ≤ ‖cle.symm (h, 0)‖ ^ 2 := by
      nlinarith [hPle, norm_nonneg P, norm_nonneg (cle.symm (h, 0))]
    rw [← hvn]; exact le_trans h1 h2
  nlinarith [hle2, norm_nonneg (WithLp.ofLp P).1, norm_nonneg h]

/-- Polarisation of the resolvent. For every `x, y`, both `⟪B x, y⟫` and `⟪x, B y⟫` equal the
Hermitian quantity `⟪T (B x), T (B y)⟫ + ⟪B x, B y⟫`.  This is the single algebraic fact behind the
symmetry, self-adjointness, positivity and relative-boundedness of `B = (1 + T†T)⁻¹`. -/
theorem vonNeumannResolvent_polarization (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (x y : H) :
    ∃ (hzx : vonNeumannResolvent T x ∈ T.domain)
      (hzy : vonNeumannResolvent T y ∈ T.domain),
      (inner 𝕜 (vonNeumannResolvent T x) y : 𝕜)
          = inner 𝕜 (T ⟨vonNeumannResolvent T x, hzx⟩)
              (T ⟨vonNeumannResolvent T y, hzy⟩)
            + inner 𝕜 (vonNeumannResolvent T x) (vonNeumannResolvent T y)
        ∧ (inner 𝕜 x (vonNeumannResolvent T y) : 𝕜)
          = inner 𝕜 (T ⟨vonNeumannResolvent T x, hzx⟩)
              (T ⟨vonNeumannResolvent T y, hzy⟩)
            + inner 𝕜 (vonNeumannResolvent T x) (vonNeumannResolvent T y) := by
  have hfa := T.adjoint_isFormalAdjoint hdense
  obtain ⟨hzx, hTzx, hrelx⟩ := vonNeumannResolvent_spec T hclosed hdense x
  obtain ⟨hzy, hTzy, hrely⟩ := vonNeumannResolvent_spec T hclosed hdense y
  refine ⟨hzx, hzy, ?_, ?_⟩
  · -- `⟪B x, y⟫`: substitute `y = T†(T(B y)) + B y` and move the adjoint across (second slot).
    conv_lhs => rw [← hrely]
    rw [inner_add_right]
    congr 1
    rw [← inner_conj_symm]
    rw [show (inner 𝕜 (T† ⟨T ⟨vonNeumannResolvent T y, hzy⟩, hTzy⟩)
                (vonNeumannResolvent T x) : 𝕜)
          = inner 𝕜 (T ⟨vonNeumannResolvent T y, hzy⟩)
              (T ⟨vonNeumannResolvent T x, hzx⟩)
        from hfa ⟨T ⟨vonNeumannResolvent T y, hzy⟩, hTzy⟩
              ⟨vonNeumannResolvent T x, hzx⟩]
    rw [inner_conj_symm]
  · -- `⟪x, B y⟫`: substitute `x = T†(T(B x)) + B x` and move the adjoint across (first slot).
    conv_lhs => rw [← hrelx]
    rw [inner_add_left]
    congr 1
    exact hfa ⟨T ⟨vonNeumannResolvent T x, hzx⟩, hTzx⟩
      ⟨vonNeumannResolvent T y, hzy⟩

/-- The bounded resolvent `(1 + T†T)⁻¹` is a positive operator: it is symmetric and
`0 ≤ re ⟪B x, x⟫ = ‖T (B x)‖² + ‖B x‖²`.  This is the input to the continuous functional calculus
that produces the bounded square root `(1 + T†T)^{-1/2}`. -/
theorem isPositive_vonNeumannResolvent (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    (vonNeumannResolvent T).IsPositive := by
  have key := vonNeumannResolvent_polarization T hclosed hdense
  refine ⟨?_, ?_⟩
  · -- symmetric
    intro x y
    obtain ⟨_, _, hY, hX⟩ := key x y
    change (inner 𝕜 (vonNeumannResolvent T x) y : 𝕜)
      = inner 𝕜 x (vonNeumannResolvent T y)
    rw [hY, hX]
  · -- `0 ≤ re ⟪B x, x⟫ = ‖T (B x)‖² + ‖B x‖²`
    have split : ∀ z w : 𝕜, (0:ℝ) ≤ RCLike.re z → 0 ≤ RCLike.re w → 0 ≤ RCLike.re (z + w) :=
      fun z w hz hw => by rw [_root_.map_add]; exact add_nonneg hz hw
    intro x
    obtain ⟨_, _, hY, _⟩ := key x x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hY]
    exact split _ _ inner_self_nonneg inner_self_nonneg

/-- The bounded resolvent `(1 + T†T)⁻¹` is self-adjoint. -/
theorem isSelfAdjoint_vonNeumannResolvent (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    IsSelfAdjoint (vonNeumannResolvent T) :=
  (isPositive_vonNeumannResolvent T hclosed hdense).isSelfAdjoint

/-- The bounded resolvent is symmetric: `⟪B x, y⟫ = ⟪x, B y⟫`. -/
theorem vonNeumannResolvent_isSymmetric (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    (vonNeumannResolvent T).IsSymmetric :=
  (isPositive_vonNeumannResolvent T hclosed hdense).isSymmetric

/-- The bounded resolvent `B = (1 + T†T)⁻¹` is injective — so it is the genuine (two-sided)
inverse of `1 + T†T`, the latter being surjective by `vonNeumannResolvent_spec`. If `B h = 0` then
`T (B h) = 0`, `T† (T (B h)) = 0` and the defining relation forces `h = 0`. -/
theorem vonNeumannResolvent_injective (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    Function.Injective (vonNeumannResolvent T) := by
  refine (injective_iff_map_eq_zero _).mpr (fun h hh => ?_)
  obtain ⟨hz, hTz, hrel⟩ := vonNeumannResolvent_spec T hclosed hdense h
  have hTx0 : T ⟨vonNeumannResolvent T h, hz⟩ = 0 := by
    rw [show (⟨vonNeumannResolvent T h, hz⟩ : T.domain) = 0
        from Subtype.ext (by simpa using hh)]
    exact map_zero _
  have hadj0 : T† ⟨T ⟨vonNeumannResolvent T h, hz⟩, hTz⟩ = 0 := by
    rw [show (⟨T ⟨vonNeumannResolvent T h, hz⟩, hTz⟩ : T†.domain) = 0
        from Subtype.ext (by simpa using hTx0)]
    exact map_zero _
  rw [hadj0, hh] at hrel
  simpa using hrel.symm

/-- `T` is relatively bounded by `1 + T†T`. For every `h`,
`‖T (B h)‖ ≤ ‖h‖` where `B = (1 + T†T)⁻¹`.  Equivalently `T B = T (1 + T†T)⁻¹` extends to a
contraction — half of the bounded transform `Z = T (1 + T†T)^{-1/2}` of the spectral program. -/
theorem vonNeumannResolvent_apply_norm_le (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (h : H)
    (hz : vonNeumannResolvent T h ∈ T.domain) :
    ‖T ⟨vonNeumannResolvent T h, hz⟩‖ ≤ ‖h‖ := by
  obtain ⟨hzx, hzy, hY, _⟩ := vonNeumannResolvent_polarization T hclosed hdense h h
  have hwit : T ⟨vonNeumannResolvent T h, hzy⟩
      = T ⟨vonNeumannResolvent T h, hzx⟩ := rfl
  -- `‖T (B h)‖² + ‖B h‖² = re ⟪B h, h⟫`.
  have hre : ‖T ⟨vonNeumannResolvent T h, hzx⟩‖ ^ 2
        + ‖vonNeumannResolvent T h‖ ^ 2
      = RCLike.re (inner 𝕜 (vonNeumannResolvent T h) h : 𝕜) := by
    rw [hY, hwit,
      show RCLike.re (inner 𝕜 (T ⟨vonNeumannResolvent T h, hzx⟩)
              (T ⟨vonNeumannResolvent T h, hzx⟩)
            + inner 𝕜 (vonNeumannResolvent T h) (vonNeumannResolvent T h) : 𝕜)
          = RCLike.re (inner 𝕜 (T ⟨vonNeumannResolvent T h, hzx⟩)
              (T ⟨vonNeumannResolvent T h, hzx⟩) : 𝕜)
            + RCLike.re (inner 𝕜 (vonNeumannResolvent T h)
              (vonNeumannResolvent T h) : 𝕜) from by rw [_root_.map_add],
      inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  -- `‖B h‖ ≤ ‖h‖`.
  have hBh : ‖vonNeumannResolvent T h‖ ≤ ‖h‖ :=
    calc ‖vonNeumannResolvent T h‖
        ≤ ‖vonNeumannResolvent T‖ * ‖h‖ := (vonNeumannResolvent T).le_opNorm h
      _ ≤ 1 * ‖h‖ := by gcongr; exact norm_vonNeumannResolvent_le_one T hclosed
      _ = ‖h‖ := one_mul _
  -- `re ⟪B h, h⟫ ≤ ‖h‖²`.
  have hcs : RCLike.re (inner 𝕜 (vonNeumannResolvent T h) h : 𝕜) ≤ ‖h‖ ^ 2 :=
    calc RCLike.re (inner 𝕜 (vonNeumannResolvent T h) h : 𝕜)
        ≤ ‖(inner 𝕜 (vonNeumannResolvent T h) h : 𝕜)‖ := RCLike.re_le_norm _
      _ ≤ ‖vonNeumannResolvent T h‖ * ‖h‖ := norm_inner_le_norm _ _
      _ ≤ ‖h‖ * ‖h‖ := by gcongr
      _ = ‖h‖ ^ 2 := by ring
  have hsq : ‖T ⟨vonNeumannResolvent T h, hzx⟩‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    nlinarith [hre, hcs, sq_nonneg ‖vonNeumannResolvent T h‖]
  change ‖T ⟨vonNeumannResolvent T h, hzx⟩‖ ≤ ‖h‖
  nlinarith [hsq, norm_nonneg (T ⟨vonNeumannResolvent T h, hzx⟩), norm_nonneg h]

/-- Von Neumann's theorem (resolvent form). For a closed, densely-defined operator `T`, there is
a bounded operator `B = (1 + T†T)⁻¹` with `‖B‖ ≤ 1` such that for every `h`, `B h ∈ dom T`,
`T (B h) ∈ dom T†` and `T† (T (B h)) + B h = h`, i.e. `(1 + T†T) B = 1`. -/
theorem exists_bounded_inverse_one_add_adjoint_comp
    (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H)) :
    ∃ B : H →L[𝕜] H, ‖B‖ ≤ 1 ∧ ∀ h : H, ∃ (hz : B h ∈ T.domain) (hTz : T ⟨B h, hz⟩ ∈ T†.domain),
      (T† ⟨T ⟨B h, hz⟩, hTz⟩) + B h = h :=
  ⟨vonNeumannResolvent T, norm_vonNeumannResolvent_le_one T hclosed,
    vonNeumannResolvent_spec T hclosed hdense⟩

/-! ## The von Neumann theorem proper: `T†T` is self-adjoint

The bounded resolvent gives the surjectivity criterion for self-adjointness of `T†T`. -/

/-- Self-adjointness criterion (real-shift / surjectivity form). A symmetric operator `S`
for which `1 + S` is surjective is self-adjoint — the case `r = -1` of
`isSelfAdjoint_of_isFormalAdjoint_self_of_surjective_ofReal`, the form that applies to
`S = T†T`. -/
theorem isSelfAdjoint_of_isFormalAdjoint_self_of_add_one_surjective
    {S : H →ₗ.[𝕜] H} (hsym : S.IsFormalAdjoint S)
    (hsurj : ∀ h : H, ∃ x : S.domain, (x : H) + S x = h) :
    IsSelfAdjoint S := by
  refine isSelfAdjoint_of_isFormalAdjoint_self_of_surjective_ofReal hsym (r := -1) fun h => ?_
  obtain ⟨x, hx⟩ := hsurj h
  exact ⟨x, by simpa [add_comm] using hx⟩

/-- The operator `T†T`, the composite `T† ∘ᵣ T` of `T` with its adjoint (PhysLean's
`LinearPMap.compRestricted`), on `{x ∈ dom T : T x ∈ dom T†}`. -/
abbrev adjointComp (T : H →ₗ.[𝕜] H) : H →ₗ.[𝕜] H := T† * T

theorem mem_adjointComp_domain {T : H →ₗ.[𝕜] H} {x : H} :
    x ∈ (adjointComp T).domain ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ ∈ T†.domain :=
  mem_compRestricted_domain_iff

theorem adjointComp_apply {T : H →ₗ.[𝕜] H} {x : H} (hx : x ∈ T.domain)
    (hTx : T ⟨x, hx⟩ ∈ T†.domain) (hmem : x ∈ (adjointComp T).domain) :
    (adjointComp T) ⟨x, hmem⟩ = T† ⟨T ⟨x, hx⟩, hTx⟩ := rfl

/-- `T†T` is symmetric: `⟪T†T x, y⟫ = ⟪x, T†T y⟫`. -/
theorem adjointComp_isFormalAdjoint_self {T : H →ₗ.[𝕜] H}
    (hdense : Dense (T.domain : Set H)) :
    (adjointComp T).IsFormalAdjoint (adjointComp T) := by
  intro z w
  obtain ⟨hzd, hzT⟩ := mem_adjointComp_domain.mp z.2
  obtain ⟨hwd, hwT⟩ := mem_adjointComp_domain.mp w.2
  have hfa := T.adjoint_isFormalAdjoint hdense
  have hzval : (adjointComp T) z = T† ⟨T ⟨(↑z : H), hzd⟩, hzT⟩ := adjointComp_apply hzd hzT z.2
  have hwval : (adjointComp T) w = T† ⟨T ⟨(↑w : H), hwd⟩, hwT⟩ := adjointComp_apply hwd hwT w.2
  rw [hzval, hwval,
    show (inner 𝕜 (T† ⟨T ⟨(↑z : H), hzd⟩, hzT⟩) (↑w : H) : 𝕜)
        = inner 𝕜 (T ⟨(↑z : H), hzd⟩) (T ⟨(↑w : H), hwd⟩)
      from hfa ⟨T ⟨(↑z : H), hzd⟩, hzT⟩ ⟨(↑w : H), hwd⟩,
    ← inner_conj_symm (↑z : H) (T† ⟨T ⟨(↑w : H), hwd⟩, hwT⟩),
    show (inner 𝕜 (T† ⟨T ⟨(↑w : H), hwd⟩, hwT⟩) (↑z : H) : 𝕜)
        = inner 𝕜 (T ⟨(↑w : H), hwd⟩) (T ⟨(↑z : H), hzd⟩)
      from hfa ⟨T ⟨(↑w : H), hwd⟩, hwT⟩ ⟨(↑z : H), hzd⟩,
    inner_conj_symm]

/-- `1 + T†T` is surjective: for every `h`, `B h ∈ dom(T†T)` and `B h + T†T (B h) = h`,
where `B = (1 + T†T)⁻¹` is the von Neumann resolvent. -/
theorem adjointComp_add_one_surjective (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    ∀ h : H, ∃ z : (adjointComp T).domain, (↑z : H) + (adjointComp T) z = h := by
  intro h
  obtain ⟨hz, hTz, hrel⟩ := vonNeumannResolvent_spec T hclosed hdense h
  have hmem : vonNeumannResolvent T h ∈ (adjointComp T).domain :=
    mem_adjointComp_domain.mpr ⟨hz, hTz⟩
  refine ⟨⟨vonNeumannResolvent T h, hmem⟩, ?_⟩
  rw [adjointComp_apply hz hTz hmem]
  change (vonNeumannResolvent T h : H)
      + T† ⟨T ⟨vonNeumannResolvent T h, hz⟩, hTz⟩ = h
  rw [add_comm]; exact hrel

/-- `dom(T†T)` is dense: it contains `ran B` (`B = (1+T†T)⁻¹`) and `⟪x, x + T†T x⟫ =
‖x‖² + ‖T x‖²` forces `(dom T†T)ᗮ = ⊥`. -/
theorem dense_adjointComp_domain (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    Dense ((adjointComp T).domain : Set H) := by
  have horth : ((adjointComp T).domain)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨z, hzeq⟩ := adjointComp_add_one_surjective T hclosed hdense v
    obtain ⟨hzd, hzT⟩ := mem_adjointComp_domain.mp z.2
    have hfa := T.adjoint_isFormalAdjoint hdense
    have hzval : (adjointComp T) z = T† ⟨T ⟨(↑z : H), hzd⟩, hzT⟩ := adjointComp_apply hzd hzT z.2
    have h0 : (inner 𝕜 (↑z : H) v : 𝕜) = 0 := (Submodule.mem_orthogonal _ _).mp hv (↑z) z.2
    rw [← hzeq, inner_add_right, hzval,
      show (inner 𝕜 (↑z : H) (T† ⟨T ⟨(↑z : H), hzd⟩, hzT⟩) : 𝕜)
          = inner 𝕜 (T ⟨(↑z : H), hzd⟩) (T ⟨(↑z : H), hzd⟩)
        from by rw [← inner_conj_symm, hfa ⟨T ⟨(↑z : H), hzd⟩, hzT⟩ ⟨(↑z : H), hzd⟩,
          inner_conj_symm]] at h0
    have hre : ‖(↑z : H)‖ ^ 2 + ‖T ⟨(↑z : H), hzd⟩‖ ^ 2 = 0 := by
      have := congrArg RCLike.re h0
      rwa [_root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, _root_.map_zero] at this
    have hz0 : (↑z : H) = 0 := by
      have hzn : ‖(↑z : H)‖ = 0 := by
        nlinarith [sq_nonneg ‖(↑z : H)‖, sq_nonneg ‖T ⟨(↑z : H), hzd⟩‖]
      exact norm_eq_zero.mp hzn
    rw [← hzeq, show z = 0 from Subtype.ext hz0]
    simp
  have h1 : ((adjointComp T).domain)ᗮᗮ = ⊤ := by rw [horth]; exact Submodule.bot_orthogonal_eq_top
  rw [Submodule.orthogonal_orthogonal_eq_closure] at h1
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h1

/-- Von Neumann's theorem. For a closed, densely-defined operator `T`, the operator `T†T`
(defined on `{x ∈ dom T : T x ∈ dom T†}`) is self-adjoint. -/
theorem isSelfAdjoint_adjointComp (T : H →ₗ.[𝕜] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    IsSelfAdjoint (adjointComp T) :=
  isSelfAdjoint_of_isFormalAdjoint_self_of_add_one_surjective
    (adjointComp_isFormalAdjoint_self hdense)
    (adjointComp_add_one_surjective T hclosed hdense)

/-- `T†T` is a positive operator: its quadratic form is `⟪T†T x, x⟫ = ‖T x‖² ≥ 0`.  Together
with self-adjointness this makes `1 + T†T ≥ 1`, so its bounded inverse `(1 + T†T)⁻¹` is positive and
the square root `(1 + T†T)^{-1/2}` exists by the (unbounded) functional calculus. -/
theorem adjointComp_reApplyInnerSelf_nonneg {T : H →ₗ.[𝕜] H}
    (hdense : Dense (T.domain : Set H)) (z : (adjointComp T).domain) :
    0 ≤ RCLike.re (inner 𝕜 ((adjointComp T) z) (↑z : H) : 𝕜) := by
  obtain ⟨hzd, hzT⟩ := mem_adjointComp_domain.mp z.2
  have hfa := T.adjoint_isFormalAdjoint hdense
  rw [show (adjointComp T) z = T† ⟨T ⟨(↑z : H), hzd⟩, hzT⟩ from adjointComp_apply hzd hzT z.2,
    hfa ⟨T ⟨(↑z : H), hzd⟩, hzT⟩ ⟨(↑z : H), hzd⟩, inner_self_eq_norm_sq]
  positivity

/-- The adjoint of a closed operator is densely defined.  (A genuine general Mathlib gap:
`Dense (T†.domain)` for closed `T`.)  Density of `T.domain` is not needed: mathlib's
`adjointDomain` is a total construction and the graph argument never uses it. -/
theorem dense_adjoint_domain {T : H →ₗ.[𝕜] H} (hclosed : T.IsClosed) :
    Dense (T†.domain : Set H) := by
  have := hasOrthogonalProjection_graphLp hclosed
  set cle := WithLp.prodContinuousLinearEquiv 2 𝕜 H H with hcle
  have hvofLp2 : ∀ p : H × H, WithLp.ofLp (cle.symm p) = p := fun _ => rfl
  have horth : (T†.domain)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    -- `cle.symm (0, v) ∈ ((graphLp T)ᗮ)ᗮ`
    have hmem : cle.symm (0, v) ∈ ((graphLp T)ᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      -- `(ofLp w).2 ∈ dom T†`
      have hwadj : (WithLp.ofLp w).2 ∈ T†.domain := by
        apply mem_adjoint_domain_of_exists
        refine ⟨-(WithLp.ofLp w).1, fun a => ?_⟩
        have hperp := (Submodule.mem_orthogonal _ _).mp hw (cle.symm ((↑a : H), T a))
          (by rw [mem_graphLp]; exact T.mem_graph a)
        rw [WithLp.prod_inner_apply] at hperp
        have hperp2 : (inner 𝕜 (↑a : H) ((WithLp.ofLp w).1) : 𝕜)
            + inner 𝕜 (T a) ((WithLp.ofLp w).2) = 0 := hperp
        have hc := congrArg (starRingEnd 𝕜) hperp2
        rw [_root_.map_add, _root_.map_zero] at hc
        rw [inner_neg_left, ← inner_conj_symm ((WithLp.ofLp w).1) (↑a : H),
          ← inner_conj_symm ((WithLp.ofLp w).2) (T a)]
        linear_combination -hc
      have h0 := (Submodule.mem_orthogonal _ _).mp hv ((WithLp.ofLp w).2) hwadj
      rw [WithLp.prod_inner_apply, hvofLp2]
      simp only [inner_zero_right, zero_add]
      exact h0
    rw [Submodule.orthogonal_orthogonal] at hmem
    rw [mem_graphLp, hvofLp2] at hmem
    obtain ⟨a, ha1, ha2⟩ := (T.mem_graph_iff).mp hmem
    have ha0 : a = 0 := Subtype.ext (by simpa using ha1)
    rw [show v = T a from ha2.symm, ha0]
    exact map_zero _
  have h1 : (T†.domain)ᗮᗮ = ⊤ := by rw [horth]; exact Submodule.bot_orthogonal_eq_top
  rw [Submodule.orthogonal_orthogonal_eq_closure] at h1
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h1

/-- `T ≤ T††` for closed densely-defined `T`: the double adjoint extends `T` (uses
`dense_adjoint_domain`, that `T†` is densely defined). -/
theorem le_adjoint_adjoint {T : H →ₗ.[𝕜] H} (hdense : Dense (T.domain : Set H))
    (hclosed : T.IsClosed) :
    T ≤ T†† :=
  IsFormalAdjoint.le_adjoint (dense_adjoint_domain hclosed) (adjoint_isFormalAdjoint hdense)

/-- For `w ⊥ graphLp T`, the second component `(ofLp w).2 ∈ dom T†` with `T†(…) = -(ofLp w).1`. -/
theorem graphLp_orthogonal_adjoint {T : H →ₗ.[𝕜] H} (hdense : Dense (T.domain : Set H))
    {w : WithLp 2 (H × H)} (hw : w ∈ (graphLp T)ᗮ) :
    ∃ h2 : (WithLp.ofLp w).2 ∈ T†.domain,
      T† ⟨(WithLp.ofLp w).2, h2⟩ = -(WithLp.ofLp w).1 := by
  set cle := WithLp.prodContinuousLinearEquiv 2 𝕜 H H with hcle
  have hvofLp2 : ∀ p : H × H, WithLp.ofLp (cle.symm p) = p := fun _ => rfl
  have hcond : ∀ a : T.domain,
      (inner 𝕜 (-(WithLp.ofLp w).1) (↑a : H) : 𝕜) = inner 𝕜 ((WithLp.ofLp w).2) (T a) := by
    intro a
    have hperp := (Submodule.mem_orthogonal _ _).mp hw (cle.symm ((↑a : H), T a))
      (by rw [mem_graphLp]; exact T.mem_graph a)
    rw [WithLp.prod_inner_apply] at hperp
    have hperp2 : (inner 𝕜 (↑a : H) ((WithLp.ofLp w).1) : 𝕜)
        + inner 𝕜 (T a) ((WithLp.ofLp w).2) = 0 := hperp
    have hc := congrArg (starRingEnd 𝕜) hperp2
    rw [_root_.map_add, _root_.map_zero] at hc
    rw [inner_neg_left, ← inner_conj_symm ((WithLp.ofLp w).1) (↑a : H),
      ← inner_conj_symm ((WithLp.ofLp w).2) (T a)]
    linear_combination -hc
  refine ⟨mem_adjoint_domain_of_exists _ ⟨-(WithLp.ofLp w).1, hcond⟩, ?_⟩
  exact adjoint_apply_eq hdense _ hcond

/-- `T†† = T` for closed densely-defined `T`. -/
theorem adjoint_adjoint {T : H →ₗ.[𝕜] H} (hdense : Dense (T.domain : Set H))
    (hclosed : T.IsClosed) :
    T†† = T := by
  have := hasOrthogonalProjection_graphLp hclosed
  set cle := WithLp.prodContinuousLinearEquiv 2 𝕜 H H with hcle
  have hvofLp2 : ∀ p : H × H, WithLp.ofLp (cle.symm p) = p := fun _ => rfl
  have hdense' : Dense (T†.domain : Set H) := dense_adjoint_domain hclosed
  have hfa' := T†.adjoint_isFormalAdjoint hdense'
  -- key: for x ∈ dom T††, (↑x, T†† x) ∈ T.graph
  have hkey : ∀ x : T††.domain, ((↑x : H), T†† x) ∈ T.graph := by
    intro x
    have hmem : cle.symm ((↑x : H), T†† x) ∈ ((graphLp T)ᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨hw2, hwval⟩ := graphLp_orthogonal_adjoint hdense hw
      rw [WithLp.prod_inner_apply, hvofLp2]
      have hfx : (inner 𝕜 ((WithLp.ofLp w).2) (T†† x) : 𝕜)
          = inner 𝕜 (-(WithLp.ofLp w).1) (↑x : H) := by
        rw [← inner_conj_symm ((WithLp.ofLp w).2) (T†† x),
          show (inner 𝕜 (T†† x) ((WithLp.ofLp w).2) : 𝕜)
              = inner 𝕜 (↑x : H) (T† ⟨(WithLp.ofLp w).2, hw2⟩)
            from hfa' x ⟨(WithLp.ofLp w).2, hw2⟩,
          hwval, inner_conj_symm]
      change (inner 𝕜 ((WithLp.ofLp w).1) (↑x : H) : 𝕜) + inner 𝕜 ((WithLp.ofLp w).2) (T†† x) = 0
      rw [hfx, inner_neg_left]; ring
    rw [Submodule.orthogonal_orthogonal] at hmem
    rw [mem_graphLp, hvofLp2] at hmem
    exact hmem
  -- conclude T†† ≤ T, then = T
  have hle2 : T†† ≤ T := by
    refine ⟨fun x hx => ?_, fun u v huv => ?_⟩
    · obtain ⟨a, ha1, _⟩ := (T.mem_graph_iff).mp (hkey ⟨x, hx⟩)
      have ha1' : (↑a : H) = x := ha1
      exact ha1' ▸ a.2
    · obtain ⟨a, ha1, ha2⟩ := (T.mem_graph_iff).mp (hkey u)
      have ha2' : T†† u = T a := ha2.symm
      have hav : a = v := Subtype.ext ((show (↑a : H) = ↑u from ha1).trans huv)
      rw [ha2', hav]
  exact le_antisymm hle2 (le_adjoint_adjoint hdense hclosed)

/-- `1 + T†T` is injective on `dom(T†T)`: if `↑z + (T†T) z = ↑z' + (T†T) z'` then `↑z = ↑z'`
(since `⟪(1+T†T)w, w⟫ = ‖w‖² + ‖T w‖² ≥ ‖w‖²`). -/
theorem add_one_adjointComp_injective {T : H →ₗ.[𝕜] H} (hdense : Dense (T.domain : Set H))
    {z z' : (adjointComp T).domain}
    (h : (↑z : H) + (adjointComp T) z = (↑z' : H) + (adjointComp T) z') :
    (↑z : H) = ↑z' := by
  set w := z - z' with hw
  have hsum : (↑w : H) + (adjointComp T) w = 0 := by
    rw [hw, Submodule.coe_sub, map_sub]
    have : (↑z - ↑z' : H) + ((adjointComp T) z - (adjointComp T) z')
        = (↑z + (adjointComp T) z) - (↑z' + (adjointComp T) z') := by abel
    rw [this, h, sub_self]
  have hzero : (inner 𝕜 ((↑w : H) + (adjointComp T) w) (↑w : H) : 𝕜) = 0 := by rw [hsum]; simp
  rw [inner_add_left] at hzero
  have hre := congrArg RCLike.re hzero
  rw [_root_.map_add, _root_.map_zero, inner_self_eq_norm_sq] at hre
  have hnn := adjointComp_reApplyInnerSelf_nonneg hdense w
  have hle : ‖(↑w : H)‖ ^ 2 ≤ 0 := by linarith
  have hw0 : (↑w : H) = 0 := by
    have : ‖(↑w : H)‖ = 0 := by nlinarith [norm_nonneg (↑w : H)]
    exact norm_eq_zero.mp this
  rw [hw, Submodule.coe_sub, sub_eq_zero] at hw0
  exact hw0


/-! ## Normality -/

/-- Normality of an unbounded operator (operator-equality form).  `T` is normal when
`T†T = TT†`, i.e. `adjointComp T = adjointComp T†`.  This is the standard definition; it is *not*
defined via the bounded transform, which would bake the characterization into the definition.

Closedness and density are part of the definition ([Bourbaki, *Théories spectrales*, IV §5
Def. 2][bourbaki2023spectral]): without them `T†` is junk and the identity carries no
information. -/
structure IsNormal (T : H →ₗ.[𝕜] H) : Prop where
  /-- A normal operator is closed. -/
  isClosed : T.IsClosed
  /-- A normal operator is densely defined (so that `T†` is meaningful). -/
  dense_domain : Dense (T.domain : Set H)
  /-- `T†T = TT†`. -/
  adjointComp_eq : adjointComp T = adjointComp T†

/-- A self-adjoint operator is symmetric (a formal adjoint of itself). -/
theorem _root_.IsSelfAdjoint.isFormalAdjoint_self {T : H →ₗ.[𝕜] H} (hT : IsSelfAdjoint T) :
    T.IsFormalAdjoint T := by
  have h := adjoint_isFormalAdjoint hT.dense_domain (T := T)
  rwa [isSelfAdjoint_def.mp hT] at h

/-- A self-adjoint operator is normal. -/
theorem _root_.IsSelfAdjoint.isNormal {T : H →ₗ.[𝕜] H} (hT : IsSelfAdjoint T) : IsNormal T where
  isClosed := hT.isClosed
  dense_domain := hT.dense_domain
  adjointComp_eq := by rw [LinearPMap.isSelfAdjoint_def.mp hT]

omit [CompleteSpace H] in
theorem apply_congr {T₁ T₂ : H →ₗ.[𝕜] H} (h : T₁ = T₂) {y : H} (hy : y ∈ T₁.domain) :
    T₁ ⟨y, hy⟩ = T₂ ⟨y, h ▸ hy⟩ := by
  subst h; rfl

/-- `T†T = TT†` when `T† = S`, `S† = T` and the compositions `S T`, `T S` agree. -/
theorem adjointComp_eq_of_adjoint_eq {T S : H →ₗ.[𝕜] H} (hTS : T† = S) (hST : S† = T)
    (hdom : ∀ x, (∃ hx : x ∈ T.domain, T ⟨x, hx⟩ ∈ S.domain)
      ↔ (∃ hx : x ∈ S.domain, S ⟨x, hx⟩ ∈ T.domain))
    (hval : ∀ x (hx : x ∈ T.domain) (h1 : T ⟨x, hx⟩ ∈ S.domain) (hx' : x ∈ S.domain)
      (h2 : S ⟨x, hx'⟩ ∈ T.domain), S ⟨_, h1⟩ = T ⟨_, h2⟩) :
    adjointComp T = adjointComp T† := by
  subst hTS
  refine LinearPMap.ext ?_ ?_
  · ext x
    rw [mem_adjointComp_domain, mem_adjointComp_domain]
    simp only [hST]
    exact hdom x
  · intro x hx hx'
    obtain ⟨h1, h2⟩ := mem_adjointComp_domain.mp hx
    obtain ⟨h1', h2'⟩ := mem_adjointComp_domain.mp hx'
    rw [adjointComp_apply h1 h2, adjointComp_apply h1' h2', apply_congr hST]
    exact hval x h1 h2 h1' _

/-- For a normal operator (`T†T = TT†`, i.e. `adjointComp T = adjointComp T†`), the two
resolvents coincide: `(1+T†T)⁻¹ = (1+TT†)⁻¹`.  (By uniqueness: both are right inverses of the same
`1 + T†T`, which is injective.) -/
theorem vonNeumannResolvent_eq_of_adjointComp_eq {T : H →ₗ.[𝕜] H}
    (hdense : Dense (T.domain : Set H))
    (hclosed : T.IsClosed) (hN : adjointComp T = adjointComp T†) :
    vonNeumannResolvent T = vonNeumannResolvent T† := by
  have hdense' : Dense (T†.domain : Set H) := dense_adjoint_domain hclosed
  ext h
  obtain ⟨hz, hTz, hrel⟩ := vonNeumannResolvent_spec T hclosed hdense h
  obtain ⟨hz', hTz', hrel'⟩ := vonNeumannResolvent_spec T† (adjoint_isClosed hdense) hdense' h
  have hBmem : vonNeumannResolvent T h ∈ (adjointComp T).domain :=
    mem_adjointComp_domain.mpr ⟨hz, hTz⟩
  have hBmem' : vonNeumannResolvent T h ∈ (adjointComp T†).domain := hN ▸ hBmem
  have hB'mem : vonNeumannResolvent T† h ∈ (adjointComp T†).domain :=
    mem_adjointComp_domain.mpr ⟨hz', hTz'⟩
  refine add_one_adjointComp_injective (T := T†) hdense'
    (z := ⟨_, hBmem'⟩) (z' := ⟨_, hB'mem⟩) ?_
  have hLHS : (↑(⟨vonNeumannResolvent T h, hBmem'⟩ : (adjointComp T†).domain) : H)
      + (adjointComp T†) ⟨vonNeumannResolvent T h, hBmem'⟩ = h := by
    rw [show (adjointComp T†) ⟨vonNeumannResolvent T h, hBmem'⟩
          = (adjointComp T) ⟨vonNeumannResolvent T h, hBmem⟩
        from (hN.le.2 (x := ⟨_, hBmem⟩) (y := ⟨_, hBmem'⟩) rfl).symm,
      adjointComp_apply hz hTz hBmem]
    change vonNeumannResolvent T h
      + T† ⟨T ⟨vonNeumannResolvent T h, hz⟩, hTz⟩ = h
    rw [add_comm]; exact hrel
  have hRHS : (↑(⟨vonNeumannResolvent T† h, hB'mem⟩
        : (adjointComp T†).domain) : H)
      + (adjointComp T†) ⟨vonNeumannResolvent T† h, hB'mem⟩ = h := by
    rw [adjointComp_apply hz' hTz' hB'mem]
    change vonNeumannResolvent T† h
      + T†† ⟨T† ⟨vonNeumannResolvent T† h, hz'⟩, hTz'⟩ = h
    rw [add_comm]; exact hrel'
  rw [hLHS, hRHS]

/-- For a normal `T`, the two von Neumann resolvents coincide: `(1 + T†T)⁻¹ = (1 + TT†)⁻¹`. -/
theorem IsNormal.vonNeumannResolvent_eq {T : H →ₗ.[𝕜] H} (hN : IsNormal T) :
    vonNeumannResolvent T = vonNeumannResolvent T† :=
  vonNeumannResolvent_eq_of_adjointComp_eq hN.dense_domain hN.isClosed hN.adjointComp_eq

end LinearPMap
