/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.VonNeumannResolvent
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The bornification `Z = T (1 + T†T)^{-1/2}`

For a closed, densely defined operator `T` with von Neumann resolvent `B = (1 + T†T)⁻¹`, the
continuous functional calculus gives the positive square root `√B = (1 + T†T)^{-1/2}` and
`Z = T √B` extends to a contraction of `H` with `Z† Z = 1 - B`
([Bourbaki, *Théories spectrales*, IV §5 no. 1, Prop. 1][bourbaki2023spectral];
[Schmüdgen, *Unbounded Self-adjoint Operators*, §5.2][schmudgen2012unbounded]).  `Z` is normal
when `T` is normal and self-adjoint when `T` is self-adjoint.

## Main declarations

* `LinearPMap.vonNeumannResolventSqrt`, `LinearPMap.boundedTransform`
* `LinearPMap.boundedTransform_apply`, `LinearPMap.norm_boundedTransform_le_one`,
  `LinearPMap.boundedTransform_adjoint_comp`
* `LinearPMap.IsNormal.isStarNormal_boundedTransform`

## References

* [N. Bourbaki, *Théories spectrales*, IV §5 no. 1 Prop. 1][bourbaki2023spectral]
* [K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  §5.2][schmudgen2012unbounded]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/BoundedTransform.lean`, with the author's permission.
-/

open LinearPMap Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded operator `(1 + T†T)^{-1/2}`, the positive square root of the von Neumann resolvent
`B = (1 + T†T)⁻¹`, via the continuous functional calculus on the C*-algebra `H →L[ℂ] H`. -/
def vonNeumannResolventSqrt (T : H →ₗ.[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (vonNeumannResolvent T)

/-- `(1 + T†T)^{-1/2}` is positive. -/
theorem vonNeumannResolventSqrt_nonneg (T : H →ₗ.[ℂ] H) :
    0 ≤ vonNeumannResolventSqrt T :=
  CFC.sqrt_nonneg _

/-- `(1 + T†T)^{-1/2}` is self-adjoint. -/
theorem isSelfAdjoint_vonNeumannResolventSqrt (T : H →ₗ.[ℂ] H) :
    IsSelfAdjoint (vonNeumannResolventSqrt T) :=
  (vonNeumannResolventSqrt_nonneg T).isSelfAdjoint

/-- The defining property: `√B · √B = (1 + T†T)⁻¹`. -/
theorem vonNeumannResolventSqrt_mul_self (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    vonNeumannResolventSqrt T * vonNeumannResolventSqrt T
      = vonNeumannResolvent T :=
  CFC.sqrt_mul_sqrt_self _
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_vonNeumannResolvent T hclosed hdense))

/-- `‖(1 + T†T)^{-1/2}‖ ≤ 1`, by the C*-identity `‖√B‖² = ‖√B · √B‖ = ‖B‖ ≤ 1`. -/
theorem norm_vonNeumannResolventSqrt_le_one (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    ‖vonNeumannResolventSqrt T‖ ≤ 1 := by
  have hsa := isSelfAdjoint_vonNeumannResolventSqrt T
  have key : ‖vonNeumannResolventSqrt T‖ * ‖vonNeumannResolventSqrt T‖
      = ‖vonNeumannResolvent T‖ := by
    have h1 : ‖star (vonNeumannResolventSqrt T) * vonNeumannResolventSqrt T‖
        = ‖vonNeumannResolventSqrt T‖ * ‖vonNeumannResolventSqrt T‖ :=
      CStarRing.norm_star_mul_self
    rw [hsa.star_eq, vonNeumannResolventSqrt_mul_self T hclosed hdense] at h1
    exact h1.symm
  have hB : ‖vonNeumannResolvent T‖ ≤ 1 := norm_vonNeumannResolvent_le_one T hclosed
  nlinarith [key, hB, norm_nonneg (vonNeumannResolventSqrt T)]

/-! ## The bounded transform `Z = T (1 + T†T)^{-1/2}` (contraction estimate)

The bounded transform `Z = T √B` of the spectral-theorem program is the contraction `‖Z‖ ≤ 1` with
`Z = T (1 + T†T)^{-1/2}`.  Its analytic heart is the identity, on the dense subspace `range B`,
`‖T (B √B g)‖² + ‖B √B g‖² = ‖B g‖²`, established below (so `T √B` is a contraction on `range B`).
Extending `Z` to all of `H` requires the dense extension together with the closedness of `T`. -/

/-- `B (√B g) = √B (B g) ∈ dom T` — `range B ⊆ dom(T†T) ⊆ dom T`. -/
theorem vonNeumannResolvent_sqrt_mem_domain (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (g : H) :
    vonNeumannResolvent T (vonNeumannResolventSqrt T g) ∈ T.domain :=
  (vonNeumannResolvent_spec T hclosed hdense (vonNeumannResolventSqrt T g)).choose

/-- Key contraction estimate of the bounded transform `Z = T (1 + T†T)^{-1/2}` on `range B`:
`‖T (B √B g)‖² + ‖B √B g‖² = ‖B g‖²`. -/
theorem vonNeumannResolvent_sqrt_norm_sq (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (g : H) :
    ‖T ⟨vonNeumannResolvent T (vonNeumannResolventSqrt T g),
        vonNeumannResolvent_sqrt_mem_domain T hclosed hdense g⟩‖ ^ 2
      + ‖vonNeumannResolvent T (vonNeumannResolventSqrt T g)‖ ^ 2
      = ‖vonNeumannResolvent T g‖ ^ 2 := by
  set B := vonNeumannResolvent T with hB
  set R := vonNeumannResolventSqrt T with hR
  obtain ⟨hzd, hzT, hrel⟩ := vonNeumannResolvent_spec T hclosed hdense (R g)
  set y := B (R g) with hy
  have hfa := T.adjoint_isFormalAdjoint hdense
  have hBsa := (isSelfAdjoint_vonNeumannResolvent T hclosed hdense).isSymmetric
  have hRsa := (isSelfAdjoint_vonNeumannResolventSqrt T).isSymmetric
  have hsq : ∀ w, R (R w) = B w := fun w => by
    rw [hR, hB, ← mul_apply_eq_comp, vonNeumannResolventSqrt_mul_self T hclosed hdense]
  have hsq4 : R (B (R g)) = B (B g) := by rw [← hsq (R g), ← hsq g, ← hsq (R (R g))]
  have hTadj : (T† ⟨T ⟨y, hzd⟩, hzT⟩ : H) = R g - y := by rw [eq_sub_iff_add_eq]; exact hrel
  have hstep1 : ‖T ⟨y, hzd⟩‖ ^ 2 + ‖y‖ ^ 2 = RCLike.re (inner ℂ (R g) y : ℂ) := by
    have hTT : (inner ℂ (T† ⟨T ⟨y, hzd⟩, hzT⟩) y : ℂ) = inner ℂ (T ⟨y, hzd⟩) (T ⟨y, hzd⟩) :=
      hfa ⟨T ⟨y, hzd⟩, hzT⟩ ⟨y, hzd⟩
    rw [hTadj, inner_sub_left] at hTT
    have := congrArg RCLike.re hTT
    rw [_root_.map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at this
    linarith [this]
  have hstep2 : RCLike.re (inner ℂ (R g) y : ℂ) = ‖B g‖ ^ 2 := by
    have hRsa' : ∀ a b : H, (inner ℂ (R a) b : ℂ) = inner ℂ a (R b) := fun a b => hRsa a b
    have hBsa' : ∀ a b : H, (inner ℂ (B a) b : ℂ) = inner ℂ a (B b) := fun a b => hBsa a b
    rw [hy, hRsa' g (B (R g)), hsq4, ← hBsa' g (B g), inner_self_eq_norm_sq]
  rw [hstep1, hstep2]

/-- The bounded transform `Z = T (1 + T†T)^{-1/2}` is a contraction on `range B`:
`‖T (B √B g)‖ ≤ ‖B g‖ ≤ ‖g‖`. -/
theorem vonNeumannResolvent_sqrt_norm_le (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (g : H) :
    ‖T ⟨vonNeumannResolvent T (vonNeumannResolventSqrt T g),
        vonNeumannResolvent_sqrt_mem_domain T hclosed hdense g⟩‖ ≤ ‖g‖ := by
  have hsq := vonNeumannResolvent_sqrt_norm_sq T hclosed hdense g
  have hBg : ‖vonNeumannResolvent T g‖ ≤ ‖g‖ := by
    calc ‖vonNeumannResolvent T g‖
        ≤ ‖vonNeumannResolvent T‖ * ‖g‖ := (vonNeumannResolvent T).le_opNorm g
      _ ≤ 1 * ‖g‖ := by gcongr; exact norm_vonNeumannResolvent_le_one T hclosed
      _ = ‖g‖ := one_mul _
  nlinarith [hsq, hBg, norm_nonneg (T ⟨vonNeumannResolvent T
      (vonNeumannResolventSqrt T g),
        vonNeumannResolvent_sqrt_mem_domain T hclosed hdense g⟩),
    sq_nonneg ‖vonNeumannResolvent T (vonNeumannResolventSqrt T g)‖,
    norm_nonneg (vonNeumannResolvent T g), norm_nonneg g]

/-- `√B` and `B` commute: `√B (B g) = B (√B g)` — from `√B · √B = B` and associativity alone. -/
theorem vonNeumannResolventSqrt_comm (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (g : H) :
    vonNeumannResolventSqrt T (vonNeumannResolvent T g)
      = vonNeumannResolvent T (vonNeumannResolventSqrt T g) := by
  have hop : vonNeumannResolventSqrt T * vonNeumannResolvent T
      = vonNeumannResolvent T * vonNeumannResolventSqrt T := by
    calc vonNeumannResolventSqrt T * vonNeumannResolvent T
        = vonNeumannResolventSqrt T
            * (vonNeumannResolventSqrt T * vonNeumannResolventSqrt T) := by
          rw [vonNeumannResolventSqrt_mul_self T hclosed hdense]
      _ = vonNeumannResolventSqrt T * vonNeumannResolventSqrt T
            * vonNeumannResolventSqrt T := by rw [← mul_assoc]
      _ = vonNeumannResolvent T * vonNeumannResolventSqrt T := by
          rw [vonNeumannResolventSqrt_mul_self T hclosed hdense]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hop]

/-- The range of `B = (1 + T†T)⁻¹` is dense — `B` is injective and self-adjoint, so
`(range B)ᗮ = ker B = ⊥`.  (`range B = dom(T†T)`, the natural form domain.) -/
theorem vonNeumannResolvent_range_dense (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    Dense (LinearMap.range (vonNeumannResolvent T : H →ₗ[ℂ] H) : Set H) := by
  have hsa := isSelfAdjoint_vonNeumannResolvent T hclosed hdense
  have hadjB : ContinuousLinearMap.adjoint (vonNeumannResolvent T)
      = vonNeumannResolvent T :=
    (ContinuousLinearMap.star_eq_adjoint _).symm.trans hsa.star_eq
  have horth : (LinearMap.range (vonNeumannResolvent T : H →ₗ[ℂ] H))ᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, hadjB,
      LinearMap.ker_eq_bot.mpr (vonNeumannResolvent_injective T hclosed hdense)]
  have h1 : (LinearMap.range (vonNeumannResolvent T : H →ₗ[ℂ] H))ᗮᗮ = ⊤ := by
    rw [horth]; exact Submodule.bot_orthogonal_eq_top
  rw [Submodule.orthogonal_orthogonal_eq_closure] at h1
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h1

/-- The first-order bounded transform `C = T (1 + T†T)⁻¹ = T B`, a bounded operator with
`‖C‖ ≤ 1` (every `B h ∈ dom T` and `‖T (B h)‖ ≤ ‖h‖`).  This is `Z · √B` for the spectral transform
`Z = T (1 + T†T)^{-1/2}`; it is the everywhere-defined contraction obtained directly from the
resolvent, without the dense extension needed for `Z` itself. -/
def firstBoundedTransform (T : H →ₗ.[ℂ] H) : H →L[ℂ] H :=
  letI := Classical.dec (T.IsClosed ∧ Dense (T.domain : Set H))
  if h : T.IsClosed ∧ Dense (T.domain : Set H) then
    haveI hclosed := h.1; haveI hdense := h.2
    (T.toFun.comp
    ((vonNeumannResolvent T : H →ₗ[ℂ] H).codRestrict T.domain
      (fun h => (vonNeumannResolvent_spec T hclosed hdense h).choose))).mkContinuous 1
    (fun h => by
      rw [one_mul]
      exact vonNeumannResolvent_apply_norm_le T hclosed hdense h
        (vonNeumannResolvent_spec T hclosed hdense h).choose)
  else 0

@[simp] theorem firstBoundedTransform_apply (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (h : H) :
    firstBoundedTransform T h
      = T ⟨vonNeumannResolvent T h,
          (vonNeumannResolvent_spec T hclosed hdense h).choose⟩ := by
  rw [firstBoundedTransform, dite_eq_left ⟨hclosed, hdense⟩]; rfl

/-- `‖T (1 + T†T)⁻¹‖ ≤ 1`. -/
theorem norm_firstBoundedTransform_le_one (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    ‖firstBoundedTransform T‖ ≤ 1 := by
  rw [firstBoundedTransform, dite_eq_left ⟨hclosed, hdense⟩]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ## The bounded transform `Z = T (1 + T†T)^{-1/2}` as a genuine operator

The contraction `Z = T √B` extends from the dense `range B` to all of `H` (every `√B h ∈ dom T`,
by closedness of `T`), giving a bounded operator with `‖Z‖ ≤ 1`.  This is the bounded normal
operator at the heart of the spectral-theorem reduction for a normal `N`. -/

/-- Auxiliary contraction `W = T B √B`, the everywhere-defined core from which the bounded
transform is recovered by continuity. -/
def auxW (T : H →ₗ.[ℂ] H) : H →L[ℂ] H :=
  letI := Classical.dec (T.IsClosed ∧ Dense (T.domain : Set H))
  if h : T.IsClosed ∧ Dense (T.domain : Set H) then
    haveI hclosed := h.1; haveI hdense := h.2
    (T.toFun.comp
    (((vonNeumannResolvent T).comp (vonNeumannResolventSqrt T)
        : H →ₗ[ℂ] H).codRestrict T.domain
      (fun g => vonNeumannResolvent_sqrt_mem_domain T hclosed hdense g))).mkContinuous 1
    (fun g => by rw [one_mul]; exact vonNeumannResolvent_sqrt_norm_le T hclosed hdense g)
  else 0

theorem auxW_apply (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H))
    (g : H) :
    auxW T g
      = T ⟨vonNeumannResolvent T (vonNeumannResolventSqrt T g),
          vonNeumannResolvent_sqrt_mem_domain T hclosed hdense g⟩ := by
  rw [auxW, dite_eq_left ⟨hclosed, hdense⟩]; rfl

theorem auxW_norm_le (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H))
    (g : H) :
    ‖auxW T g‖ ≤ ‖vonNeumannResolvent T g‖ := by
  rw [auxW_apply T hclosed hdense]
  have h := vonNeumannResolvent_sqrt_norm_sq T hclosed hdense g
  nlinarith [h, norm_nonneg (T ⟨vonNeumannResolvent T (vonNeumannResolventSqrt T g),
      vonNeumannResolvent_sqrt_mem_domain T hclosed hdense g⟩),
    sq_nonneg ‖vonNeumannResolvent T (vonNeumannResolventSqrt T g)‖,
    norm_nonneg (vonNeumannResolvent T g)]

theorem vonNeumannResolventSqrt_mem_domain_all (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (h : H) :
    ∃ (hh : vonNeumannResolventSqrt T h ∈ T.domain),
      ‖T ⟨vonNeumannResolventSqrt T h, hh⟩‖ ≤ ‖h‖ := by
  set B := vonNeumannResolvent T with hBdef
  set R := vonNeumannResolventSqrt T with hRdef
  set W := auxW T with hWdef
  have hcl : h ∈ _root_.closure (LinearMap.range (B : H →ₗ[ℂ] H) : Set H) := by
    rw [(vonNeumannResolvent_range_dense T hclosed hdense).closure_eq]; trivial
  obtain ⟨x, hx_mem, hx_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose g hg using fun n => LinearMap.mem_range.mp (hx_mem n)
  have hg' : ∀ n, B (g n) = x n := fun n => hg n
  have hRx : ∀ n, R (x n) = B (R (g n)) := fun n => by
    rw [← hg' n]; exact vonNeumannResolventSqrt_comm T hclosed hdense (g n)
  have hmem : ∀ n, R (x n) ∈ T.domain := fun n => by
    rw [hRx n]; exact vonNeumannResolvent_sqrt_mem_domain T hclosed hdense (g n)
  have hWval : ∀ n, W (g n) = T ⟨R (x n), hmem n⟩ := fun n => by
    rw [hWdef, auxW_apply T hclosed hdense]; exact congrArg _ (Subtype.ext (hRx n).symm)
  -- Cauchy
  have hcauchy : CauchySeq (fun n => W (g n)) := by
    have hbd : ∀ n m, ‖W (g n) - W (g m)‖ ≤ ‖x n - x m‖ := fun n m => by
      rw [← _root_.map_sub]
      calc ‖W (g n - g m)‖ ≤ ‖B (g n - g m)‖ := auxW_norm_le T hclosed hdense (g n - g m)
        _ = ‖x n - x m‖ := by rw [_root_.map_sub, hg' n, hg' m]
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx_lim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    calc dist (W (g m)) (W (g n)) = ‖W (g m) - W (g n)‖ := dist_eq_norm _ _
      _ ≤ ‖x m - x n‖ := hbd m n
      _ = dist (x m) (x n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hRxlim : Tendsto (fun n => R (x n)) atTop (𝓝 (R h)) :=
    (R.continuous.tendsto h).comp hx_lim
  have hpair : Tendsto (fun n => (R (x n), W (g n))) atTop (𝓝 (R h, y)) :=
    hRxlim.prodMk_nhds hy
  have hgraph : ∀ n, (R (x n), W (g n)) ∈ T.graph := fun n => by
    rw [hWval n]; exact T.mem_graph ⟨R (x n), hmem n⟩
  have hmem_graph : (R h, y) ∈ T.graph :=
    IsClosed.mem_of_tendsto hclosed hpair (Eventually.of_forall hgraph)
  obtain ⟨z, hz1, hz2⟩ := (T.mem_graph_iff).mp hmem_graph
  have hz1' : (↑z : H) = R h := hz1
  have hz2' : T z = y := hz2
  have hh : R h ∈ T.domain := hz1' ▸ z.2
  refine ⟨hh, ?_⟩
  have hTval : T ⟨R h, hh⟩ = y := by
    rw [show (⟨R h, hh⟩ : T.domain) = z from Subtype.ext hz1'.symm]; exact hz2'
  rw [hTval]
  have hbound : ∀ n, ‖W (g n)‖ ≤ ‖x n‖ := fun n => by
    rw [← hg' n]; exact auxW_norm_le T hclosed hdense (g n)
  exact le_of_tendsto_of_tendsto ((continuous_norm.tendsto y).comp hy)
    ((continuous_norm.tendsto h).comp hx_lim) (Eventually.of_forall hbound)

/-- The bounded transform `Z = T (1 + T†T)^{-1/2} = T √B`, a bounded operator with `‖Z‖ ≤ 1`,
defined on all of `H` (every `√B h ∈ dom T`, by closedness of `T`). -/
def boundedTransform (T : H →ₗ.[ℂ] H) : H →L[ℂ] H :=
  letI := Classical.dec (T.IsClosed ∧ Dense (T.domain : Set H))
  if h : T.IsClosed ∧ Dense (T.domain : Set H) then
    haveI hclosed := h.1; haveI hdense := h.2
    (T.toFun.comp
    ((vonNeumannResolventSqrt T : H →ₗ[ℂ] H).codRestrict T.domain
      (fun h => (vonNeumannResolventSqrt_mem_domain_all T hclosed hdense h).choose))).mkContinuous 1
    (fun h => by
      rw [one_mul]
      exact (vonNeumannResolventSqrt_mem_domain_all T hclosed hdense h).choose_spec)
  else 0

theorem boundedTransform_apply (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (h : H) :
    boundedTransform T h
      = T ⟨vonNeumannResolventSqrt T h,
          (vonNeumannResolventSqrt_mem_domain_all T hclosed hdense h).choose⟩ := by
  rw [boundedTransform, dite_eq_left ⟨hclosed, hdense⟩]; rfl

theorem norm_boundedTransform_le_one (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    ‖boundedTransform T‖ ≤ 1 := by
  rw [boundedTransform, dite_eq_left ⟨hclosed, hdense⟩]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ## The structural identity `Z* Z = 1 - (1 + T†T)⁻¹`

`‖Z h‖² + ‖√B h‖² = ‖h‖²` extends by continuity from `range B` to all `h`, giving `Z* Z = 1 - B`.
This is the defining relation of the bounded transform and the key to inverting it
(`T = Z (1 - Z* Z)^{-1/2}`). -/

theorem boundedTransform_norm_sq_add (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (h : H) :
    ‖boundedTransform T h‖ ^ 2
      + ‖vonNeumannResolventSqrt T h‖ ^ 2 = ‖h‖ ^ 2 := by
  set Z := boundedTransform T with hZ
  set R := vonNeumannResolventSqrt T with hR
  set B := vonNeumannResolvent T with hB
  have hcont : Continuous (fun h => ‖Z h‖ ^ 2 + ‖R h‖ ^ 2) := by fun_prop
  have h0 : Set.EqOn (fun h => ‖Z h‖ ^ 2 + ‖R h‖ ^ 2) (fun h => ‖h‖ ^ 2)
      (Set.range (B : H → H)) := by
    rintro _ ⟨g, rfl⟩
    have hZBg : Z (B g) = T ⟨B (R g), vonNeumannResolvent_sqrt_mem_domain T hclosed hdense g⟩ := by
      rw [hZ, boundedTransform_apply T hclosed hdense]
      exact congrArg _ (Subtype.ext (vonNeumannResolventSqrt_comm T hclosed hdense g))
    change ‖Z (B g)‖ ^ 2 + ‖R (B g)‖ ^ 2 = ‖B g‖ ^ 2
    rw [hZBg, vonNeumannResolventSqrt_comm T hclosed hdense g]
    exact vonNeumannResolvent_sqrt_norm_sq T hclosed hdense g
  have hdr : Dense (Set.range (B : H → H)) := vonNeumannResolvent_range_dense T hclosed hdense
  exact congrFun (Continuous.ext_on hdr hcont (by fun_prop) h0) h

/-- The defining identity of the bounded transform: `Z* Z = 1 - (1 + T†T)⁻¹`.  In particular `Z` is
a contraction; for self-adjoint/normal `T` it is the key to recovering `T = Z (1 - Z*Z)^{-1/2}`. -/
theorem boundedTransform_adjoint_comp (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    ContinuousLinearMap.adjoint (boundedTransform T)
        * boundedTransform T
      = 1 - vonNeumannResolvent T := by
  set Z := boundedTransform T with hZ
  set B := vonNeumannResolvent T with hB
  set R := vonNeumannResolventSqrt T with hR
  have hRsa := isSelfAdjoint_vonNeumannResolventSqrt T
  have hsq : ∀ w, R (R w) = B w := fun w => by
    rw [hR, hB, ← mul_apply_eq_comp, vonNeumannResolventSqrt_mul_self T hclosed hdense]
  have hkey : ∀ x : H,
      (inner ℂ ((ContinuousLinearMap.adjoint Z * Z - (1 - B)) x) x : ℂ) = 0 := by
    intro x
    have hBxx : (inner ℂ (B x) x : ℂ) = inner ℂ (R x) (R x) := by
      rw [← hsq x]; exact hRsa.isSymmetric (R x) x
    rw [_root_.sub_apply, mul_apply_eq_comp,
        _root_.sub_apply, one_apply_eq_self,
        inner_sub_left, ContinuousLinearMap.adjoint_inner_left, inner_sub_left, hBxx]
    simp only [inner_self_eq_norm_sq_to_K]
    have hni := boundedTransform_norm_sq_add T hclosed hdense x
    have hniC : (↑‖Z x‖ : ℂ) ^ 2 + (↑‖R x‖ : ℂ) ^ 2 = (↑‖x‖ : ℂ) ^ 2 := by exact_mod_cast hni
    linear_combination hniC
  refine sub_eq_zero.mp (ContinuousLinearMap.coe_injective ?_)
  rw [ContinuousLinearMap.toLinearMap_zero]
  exact (inner_map_self_eq_zero _).mp (fun x => by rw [ContinuousLinearMap.coe_coe]; exact hkey x)

/-- The adjoint of the bounded transform `Z = T √B` acts as `Z* y = √B (T† y)` on `dom T†`. -/
theorem boundedTransform_adjoint_apply (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) (y : T†.domain) :
    ContinuousLinearMap.adjoint (boundedTransform T) (↑y)
      = vonNeumannResolventSqrt T (T† y) := by
  set Z := boundedTransform T with hZ
  set R := vonNeumannResolventSqrt T with hR
  have hRsa := isSelfAdjoint_vonNeumannResolventSqrt T
  have hfa := T.adjoint_isFormalAdjoint hdense
  refine ext_inner_left ℂ (fun x => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right]
  -- goal: ⟪Z x, ↑y⟫ = ⟪x, R (T† y)⟫
  rw [hZ, boundedTransform_apply T hclosed hdense]
  -- ⟪T ⟨R x, _⟩, ↑y⟫ = ⟪x, R (T† y)⟫
  rw [show (inner ℂ (T ⟨R x, (vonNeumannResolventSqrt_mem_domain_all T hclosed hdense x).choose⟩)
              (↑y : H) : ℂ)
        = inner ℂ (R x) (T† y)
      from by
        have := hfa y ⟨R x, (vonNeumannResolventSqrt_mem_domain_all T hclosed hdense x).choose⟩
        rw [← inner_conj_symm, ← this, inner_conj_symm]]
  -- ⟪R x, T† y⟫ = ⟪x, R (T† y)⟫
  exact hRsa.isSymmetric x (T† y)

/-- `1 - Z* Z = (1 + T†T)⁻¹` — the resolvent `B`. -/
theorem one_sub_adjoint_comp (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    1 - ContinuousLinearMap.adjoint (boundedTransform T)
        * boundedTransform T
      = vonNeumannResolvent T := by
  rw [boundedTransform_adjoint_comp T hclosed hdense]; abel

/-- Normality criterion, standing half. `1 - Z* Z` is injective (it equals the
injective resolvent `B = (1 + T†T)⁻¹`).  Together with `‖Z‖ ≤ 1`, the only remaining condition for
`T` to be normal is that `Z = T(1+T†T)^{-1/2}` itself be a normal bounded operator. -/
theorem injective_one_sub_adjoint_comp (T : H →ₗ.[ℂ] H) (hclosed : T.IsClosed)
    (hdense : Dense (T.domain : Set H)) :
    Function.Injective ⇑(1 - ContinuousLinearMap.adjoint (boundedTransform T)
        * boundedTransform T) := by
  rw [one_sub_adjoint_comp T hclosed hdense]
  exact vonNeumannResolvent_injective T hclosed hdense

/-- Resolvent intertwining `T (1+T†T)⁻¹ = (1+TT†)⁻¹ T` on `dom T`:
`T (B ↑x) = B' (T x)` where `B = (1+T†T)⁻¹`, `B' = (1+TT†)⁻¹`. -/
theorem firstBoundedTransform_intertwine {T : H →ₗ.[ℂ] H} (hdense : Dense (T.domain : Set H))
    (hclosed : T.IsClosed) (x : T.domain) :
    firstBoundedTransform T (↑x : H)
      = vonNeumannResolvent T† (T x) := by
  set B := vonNeumannResolvent T with hBdef
  set B' := vonNeumannResolvent T† with hB'def
  have hdense' : Dense (T†.domain : Set H) := dense_adjoint_domain hclosed
  have hle := le_adjoint_adjoint hdense hclosed
  obtain ⟨hz, hTz, hrel⟩ := vonNeumannResolvent_spec T hclosed hdense ↑x
  set w := T ⟨B ↑x, hz⟩ with hwdef
  have hTw : T† ⟨w, hTz⟩ = ↑x - B ↑x := by rw [eq_sub_iff_add_eq]; exact hrel
  have hsubT : (↑x : H) - B ↑x ∈ T.domain := T.domain.sub_mem x.2 hz
  have hsubT'' : (↑x : H) - B ↑x ∈ T††.domain := hle.1 hsubT
  have hagree : T†† ⟨(↑x : H) - B ↑x, hsubT''⟩ = T ⟨(↑x : H) - B ↑x, hsubT⟩ :=
    (hle.2 (x := ⟨(↑x : H) - B ↑x, hsubT⟩) (y := ⟨(↑x : H) - B ↑x, hsubT''⟩) rfl).symm
  have hTval : T ⟨(↑x : H) - B ↑x, hsubT⟩ = T x - w := by
    rw [show (⟨(↑x : H) - B ↑x, hsubT⟩ : T.domain) = x - ⟨B ↑x, hz⟩ from Subtype.ext rfl, map_sub]
  have hwT_mem : T† ⟨w, hTz⟩ ∈ T††.domain := hTw ▸ hsubT''
  have hwmem : w ∈ (adjointComp T†).domain := mem_adjointComp_domain.mpr ⟨hTz, hwT_mem⟩
  have hScw : (adjointComp T†) ⟨w, hwmem⟩ = T x - w := by
    rw [adjointComp_apply hTz hwT_mem hwmem,
      show (⟨T† ⟨w, hTz⟩, hwT_mem⟩ : T††.domain) = ⟨(↑x : H) - B ↑x, hsubT''⟩ from Subtype.ext hTw,
      hagree, hTval]
  have hlhs : (↑(⟨w, hwmem⟩ : (adjointComp T†).domain) : H)
      + (adjointComp T†) ⟨w, hwmem⟩ = T x := by
    rw [hScw]; change w + (T x - w) = T x; abel
  obtain ⟨hz', hTz', hrel'⟩ := vonNeumannResolvent_spec T† (adjoint_isClosed hdense) hdense' (T x)
  have hvmem : B' (T x) ∈ (adjointComp T†).domain := mem_adjointComp_domain.mpr ⟨hz', hTz'⟩
  have hrhs : (↑(⟨B' (T x), hvmem⟩ : (adjointComp T†).domain) : H)
      + (adjointComp T†) ⟨B' (T x), hvmem⟩ = T x := by
    rw [adjointComp_apply hz' hTz' hvmem]; change B' (T x) + _ = T x; rw [add_comm]; exact hrel'
  have hwv : w = B' (T x) :=
    add_one_adjointComp_injective (T := T†) hdense' (z := ⟨w, hwmem⟩) (z' := ⟨B' (T x), hvmem⟩)
      (by rw [hlhs, hrhs])
  rw [firstBoundedTransform_apply T hclosed hdense]
  exact hwv

/-- `Z Z* = 1 - (1 + TT†)⁻¹` — the symmetric companion of `boundedTransform_adjoint_comp`. -/
theorem boundedTransform_comp_adjoint {T : H →ₗ.[ℂ] H} (hdense : Dense (T.domain : Set H))
    (hclosed : T.IsClosed) :
    boundedTransform T
        * ContinuousLinearMap.adjoint (boundedTransform T)
      = 1 - vonNeumannResolvent T† := by
  have hdense' : Dense (T†.domain : Set H) := dense_adjoint_domain hclosed
  set Z := boundedTransform T with hZ
  set B' := vonNeumannResolvent T† with hB'
  have hkey : ∀ y : T†.domain, (Z * ContinuousLinearMap.adjoint Z) (↑y : H) = ↑y - B' ↑y := by
    intro y
    obtain ⟨hz', hTz', hrel'⟩ := vonNeumannResolvent_spec T† (adjoint_isClosed hdense) hdense' ↑y
    have hdomeq : T††.domain = T.domain :=
      congrArg LinearPMap.domain (adjoint_adjoint hdense hclosed)
    have hmemT : (T† ⟨B' ↑y, hz'⟩ : H) ∈ T.domain := hdomeq ▸ hTz'
    have hstar : vonNeumannResolvent T (T† y) = (T† ⟨B' ↑y, hz'⟩ : H) := by
      have hit := firstBoundedTransform_intertwine hdense' (adjoint_isClosed hdense) y
      rw [firstBoundedTransform_apply T† (adjoint_isClosed hdense) hdense',
        congrArg vonNeumannResolvent (adjoint_adjoint hdense hclosed)] at hit
      exact hit.symm
    have hZZ : (Z * ContinuousLinearMap.adjoint Z) (↑y : H) = T ⟨T† ⟨B' ↑y, hz'⟩, hmemT⟩ := by
      rw [mul_apply_eq_comp, hZ, boundedTransform_adjoint_apply T hclosed hdense,
        boundedTransform_apply T hclosed hdense]
      congr 1
      apply Subtype.ext
      change vonNeumannResolventSqrt T (vonNeumannResolventSqrt T (T† y))
        = (T† ⟨B' ↑y, hz'⟩ : H)
      rw [show vonNeumannResolventSqrt T (vonNeumannResolventSqrt T (T† y))
            = vonNeumannResolvent T (T† y) from by
          rw [← mul_apply_eq_comp, vonNeumannResolventSqrt_mul_self T hclosed hdense]]
      exact hstar
    have hagree : T ⟨T† ⟨B' ↑y, hz'⟩, hmemT⟩ = T†† ⟨T† ⟨B' ↑y, hz'⟩, hTz'⟩ :=
      ((adjoint_adjoint hdense hclosed).le.2 (x := ⟨_, hTz'⟩) (y := ⟨_, hmemT⟩) rfl).symm
    have hres : (T†† ⟨T† ⟨B' ↑y, hz'⟩, hTz'⟩ : H) = ↑y - B' ↑y := by
      rw [eq_sub_iff_add_eq]; exact hrel'
    rw [hZZ, hagree, hres]
  have hEq : Set.EqOn (⇑(Z * ContinuousLinearMap.adjoint Z)) (⇑(1 - B')) (T†.domain : Set H) := by
    intro h hmem
    rw [_root_.sub_apply, one_apply_eq_self]
    exact hkey ⟨h, hmem⟩
  exact DFunLike.coe_injective (Continuous.ext_on hdense'
    (Z * ContinuousLinearMap.adjoint Z).continuous (1 - B').continuous hEq)


/-! ## Normal operators have normal bounded transforms -/

/-- Normality of the bornification: a normal `T` has a *normal* bounded
transform `Z = T (1 + T†T)^{-1/2}`.

`Z*Z = 1 - (1+T†T)⁻¹` and `ZZ* = 1 - (1+TT†)⁻¹`; for normal `T` the two resolvents coincide
(`IsNormal.vonNeumannResolvent_eq`), so `Z*Z = ZZ*`. -/
theorem IsNormal.isStarNormal_boundedTransform {T : H →ₗ.[ℂ] H} (hN : IsNormal T) :
    IsStarNormal (boundedTransform T) := by
  refine ⟨?_⟩
  change star (boundedTransform T) * boundedTransform T
    = boundedTransform T * star (boundedTransform T)
  rw [ContinuousLinearMap.star_eq_adjoint,
    boundedTransform_adjoint_comp T hN.isClosed hN.dense_domain,
    boundedTransform_comp_adjoint hN.dense_domain hN.isClosed, hN.vonNeumannResolvent_eq]

end LinearPMap
