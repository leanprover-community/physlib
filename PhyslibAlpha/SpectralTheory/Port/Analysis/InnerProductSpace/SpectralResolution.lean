/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.BorelOperator
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SupportProjection
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.PVM.ProjectionValuedMeasureCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# The projection-valued measure of a representation of `C(X)`

For a unital ⋆-representation `Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H)` on a compact metric space, the
Borel operators of indicators `E(s) = Φ~(1_s)` form a resolution of the identity on the Borel
sets of `X` (`StarAlgHom.resolutionOfIdentity`): orthogonal projections, `E(∅) = 0`,
`E(X) = 1`, multiplicative on intersections and σ-additive in the strong operator topology
For a self-adjoint operator `a` (`Φ = cfcHom ha`) this is its spectral measure on
`_root_.spectrum ℝ a` and `E((-∞, λ))` is Sakai's resolution `e(λ)`; for a normal operator the real
representation `realCfcHom` gives its spectral measure on `_root_.spectrum ℂ a`, with
`a = Φ(re) + i Φ(im)`.  The calculus `Φ~` agrees with the vector-measure calculus of `E`.

## Main declarations

* `StarAlgHom.resolutionOfIdentity`, `StarAlgHom.hasSum_borelExtension_indicator_apply`
* `ContinuousLinearMap.resolutionOfIdentity_lt`,
  `ContinuousLinearMap.inner_apply_eq_integral_of_isSelfAdjoint`
* `ContinuousLinearMap.realCfcHom`, `ContinuousLinearMap.realCfcHom_re_add_I_smul_im`,
  `ContinuousLinearMap.inner_apply_eq_integral_of_isStarNormal`
* `StarAlgHom.compHom`, `StarAlgHom.cfcHom_borelExtension_eq_compHom`,
  `StarAlgHom.borelExtension_comp_of_measurable`: the composition law `A~(g) = Φ~(g ∘ f)`
* `ContinuousLinearMap.borelExtension_cfcHom_comp`: the composition law `g(f(a)) = (g ∘ f)(a)`
* `ContinuousLinearMap.cfcHom_eq_realCfcHom_comp`, `ContinuousLinearMap.spectrumRe`

## References

* [W. Rudin, *Functional Analysis*, 12.17–12.22][rudin1991functional]
* [S. Sakai, *C⋆-algebras and W⋆-algebras*, 1.11][sakai1971cstar]
* The `ResolutionOfIdentity` layer is adapted from the `SpectralThm` development of
  Oliver Butterley and Yoh Tanimoto.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/SpectralResolution.lean`, with the author's permission.
-/

@[expose] public section

open Filter Topology MeasureTheory Function ContinuousLinearMap

section General

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- For a star projection `p`, `‖p x‖² = re ⟪p x, x⟫`. -/
theorem IsStarProjection.norm_sq_apply_eq_re_inner {p : E →L[𝕜] E} (hp : IsStarProjection p)
    (x : E) : ‖p x‖ ^ 2 = RCLike.re (inner 𝕜 (p x) x) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hp.isSelfAdjoint]
  change inner 𝕜 ((p * p) x) x = _
  rw [hp.isIdempotentElem.eq]

/-- A star projection is a contraction. -/
theorem IsStarProjection.norm_apply_le {p : E →L[𝕜] E} (hp : IsStarProjection p) (x : E) :
    ‖p x‖ ≤ ‖x‖ := by
  rcases eq_or_ne ‖p x‖ 0 with h0 | h0
  · rw [h0]; exact norm_nonneg _
  have h1 : ‖p x‖ ^ 2 ≤ ‖p x‖ * ‖x‖ := by
    rw [hp.norm_sq_apply_eq_re_inner]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [sq] at h1
  exact le_of_mul_le_mul_left h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end General

namespace StarAlgHom

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H))


/-- Disjoint sets give orthogonal ranges. -/
theorem inner_borelExtension_indicator_apply_eq_zero_of_disjoint
    {s t : Set (X)} (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t)
    (u w : H) :
    inner ℂ (borelExtension Φ (s.indicator 1) u) (borelExtension Φ (t.indicator 1) w) = 0 := by
  have hsym : ∀ y z, inner ℂ (borelExtension Φ (t.indicator 1) y) z
      = inner ℂ y (borelExtension Φ (t.indicator 1) z) :=
    isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_borelExtension Φ _)
  rw [← hsym]
  change inner ℂ ((borelExtension Φ (t.indicator 1) * borelExtension Φ (s.indicator 1)) u) w = 0
  rw [borelExtension_indicator_mul_of_disjoint Φ ht hs hd.symm]
  simp

/-- Finite disjoint unions: the operators add. -/
theorem sum_borelExtension_indicator_apply (s : ℕ → Set (X))
    (hs : ∀ n, MeasurableSet (s n)) (hd : Pairwise (Disjoint on s)) (x : H) (N : ℕ) :
    ∑ n ∈ Finset.range N, borelExtension Φ ((s n).indicator 1) x
      = borelExtension Φ ((⋃ n ∈ Finset.range N, s n).indicator 1) x := by
  induction N with
  | zero =>
    have h0 : borelExtension Φ ((⋃ n ∈ Finset.range 0, s n).indicator (1 : X → ℝ)) = 0 := by
      rw [Finset.range_zero]
      simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
      exact borelExtension_indicator_empty Φ
    rw [Finset.sum_range_zero, h0]
    rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.range_add_one, Finset.set_biUnion_insert,
      borelExtension_indicator_union_of_disjoint Φ (hs N)
        (Finset.measurableSet_biUnion _ fun n _ => hs n)
        (Set.disjoint_iUnion₂_right.mpr fun i hi => hd (Finset.mem_range.mp hi).ne'),
      _root_.add_apply, add_comm]

/-- σ-additivity in the strong operator topology: for pairwise disjoint Borel sets,
`∑ E(s n) x = E(⋃ s n) x`.  Orthogonality of the summands (disjoint sets give orthogonal ranges)
and `∑ ‖E(s n) x‖² ≤ ‖x‖²` give summability (`OrthogonalFamily.summable_iff_norm_sq_summable`);
the partial sums converge to `E(⋃ s n) x` because the remainders `E(⋃ s n \ ⋃_{n<N} s n) x`
have squared norm `⟪E(D_N) x, x⟫ → 0` (`tendsto_inner_borelExtension`). -/
theorem hasSum_borelExtension_indicator_apply (s : ℕ → Set (X))
    (hs : ∀ n, MeasurableSet (s n)) (hd : Pairwise (Disjoint on s)) (x : H) :
    HasSum (fun n => borelExtension Φ ((s n).indicator 1) x)
      (borelExtension Φ ((⋃ n, s n).indicator 1) x) := by
  have hU : ∀ N, MeasurableSet (⋃ n ∈ Finset.range N, s n) :=
    fun N => Finset.measurableSet_biUnion _ fun n _ => hs n
  have hUsub : ∀ N, (⋃ n ∈ Finset.range N, s n) ⊆ ⋃ n, s n :=
    fun N => Set.iUnion₂_subset fun n _ => Set.subset_iUnion s n
  -- partial sums converge to `E(⋃ s n) x`
  have htend : Tendsto (fun N => borelExtension Φ ((⋃ n ∈ Finset.range N, s n).indicator 1) x) atTop
      (𝓝 (borelExtension Φ ((⋃ n, s n).indicator 1) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsplit : ∀ N, borelExtension Φ ((⋃ n, s n).indicator 1)
        = borelExtension Φ ((⋃ n ∈ Finset.range N, s n).indicator 1)
          + borelExtension Φ (((⋃ n, s n) \ ⋃ n ∈ Finset.range N, s n).indicator 1) := by
      intro N
      rw [← borelExtension_indicator_union_of_disjoint Φ (hU N)
        ((MeasurableSet.iUnion hs).diff (hU N)) Set.disjoint_sdiff_right,
        Set.union_sdiff_cancel (hUsub N)]
    have hnorm : ∀ N, ‖borelExtension Φ ((⋃ n ∈ Finset.range N, s n).indicator 1) x
        - borelExtension Φ ((⋃ n, s n).indicator 1) x‖
        = Real.sqrt (RCLike.re (inner ℂ
          (borelExtension Φ (((⋃ n, s n) \ ⋃ n ∈ Finset.range N, s n).indicator 1) x) x)) := by
      intro N
      rw [← (isStarProjection_borelExtension_indicator Φ
        ((MeasurableSet.iUnion hs).diff (hU N))).norm_sq_apply_eq_re_inner,
        Real.sqrt_sq (norm_nonneg _), hsplit N, _root_.add_apply, sub_add_cancel_left, norm_neg]
    simp_rw [hnorm]
    have h0 : Tendsto (fun N => RCLike.re (inner ℂ
        (borelExtension Φ (((⋃ n, s n) \ ⋃ n ∈ Finset.range N, s n).indicator 1) x) x)) atTop
        (𝓝 0) := by
      have := tendsto_inner_borelExtension Φ
        (f := fun N => ((⋃ n, s n) \ ⋃ n ∈ Finset.range N, s n).indicator 1) (g := 0) (c := 1)
        (fun N => measurable_one.indicator ((MeasurableSet.iUnion hs).diff (hU N)))
        (fun N t => Set.abs_indicator_one_le _ t) (fun t => ?_) x x
      · rw [borelExtension_zero, _root_.zero_apply, inner_zero_left] at this
        have h := (RCLike.continuous_re.tendsto (0 : ℂ)).comp this
        rw [map_zero] at h
        exact h
      · by_cases ht : t ∈ ⋃ n, s n
        · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp ht
          refine tendsto_atTop_of_eventually_const (i₀ := n₀ + 1) fun N hN => ?_
          rw [Pi.zero_apply, Set.indicator_of_notMem]
          exact fun h => h.2 (Set.mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr (by omega), hn₀⟩)
        · refine tendsto_const_nhds.congr fun N => ?_
          rw [Pi.zero_apply, Set.indicator_of_notMem]
          exact fun h => ht h.1
    have h := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at h
    exact h
  -- summability: orthogonal summands with `∑ ‖E(s n) x‖² ≤ ‖x‖²`
  have hsumm : Summable (fun n => borelExtension Φ ((s n).indicator 1) x) := by
    let G : ℕ → Type _ := fun n =>
      ↥(LinearMap.range (borelExtension Φ ((s n).indicator 1) : H →ₗ[ℂ] H))
    let V : ∀ n, G n →ₗᵢ[ℂ] H := fun n =>
      (LinearMap.range (borelExtension Φ ((s n).indicator 1) : H →ₗ[ℂ] H)).subtypeₗᵢ
    have hV : OrthogonalFamily ℂ G V := by
      intro i j hij u w
      obtain ⟨u', hu'⟩ := LinearMap.mem_range.mp u.2
      obtain ⟨w', hw'⟩ := LinearMap.mem_range.mp w.2
      change inner ℂ (u : H) (w : H) = 0
      rw [← hu', ← hw']
      exact inner_borelExtension_indicator_apply_eq_zero_of_disjoint Φ (hs i) (hs j) (hd hij) u' w'
    have hf : ∀ n, borelExtension Φ ((s n).indicator 1) x
        ∈ LinearMap.range (borelExtension Φ ((s n).indicator 1) : H →ₗ[ℂ] H) :=
      fun n => LinearMap.mem_range_self _ x
    have key := (hV.summable_iff_norm_sq_summable fun n => ⟨_, hf n⟩).mpr ?_
    · exact key
    · refine summable_of_sum_range_le (c := ‖x‖ ^ 2) (fun n => sq_nonneg _) fun N => ?_
      rw [← hV.norm_sum (fun n => ⟨_, hf n⟩) (Finset.range N)]
      change ‖∑ n ∈ Finset.range N, borelExtension Φ ((s n).indicator 1) x‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [sum_borelExtension_indicator_apply Φ s hs hd x N]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((isStarProjection_borelExtension_indicator Φ (hU N)).norm_apply_le x) 2
  have h1 := hsumm.hasSum
  have h2 := h1.tendsto_sum_nat
  simp_rw [sum_borelExtension_indicator_apply Φ s hs hd x] at h2
  rwa [tendsto_nhds_unique h2 htend] at h1

/-- The projection-valued measure of a self-adjoint operator, on the Borel sets of its
spectrum: `s ↦ borelExtension (1_s)`. -/
noncomputable def measurableResolutionOfIdentity :
    MeasurableResolutionOfIdentity (X) H where
  toFun s := borelExtension Φ (s.1.indicator 1)
  isStarProjection' s := isStarProjection_borelExtension_indicator Φ s.2
  empty' := borelExtension_indicator_empty Φ
  univ' := borelExtension_indicator_univ Φ
  iUnion_apply' s hd x :=
    hasSum_borelExtension_indicator_apply Φ (fun n => (s n).1) (fun n => (s n).2) hd x

/-- The projection-valued measure of a self-adjoint operator, extended by `0` to all sets. -/
noncomputable def resolutionOfIdentity :
    ResolutionOfIdentity (X) H :=
  (measurableResolutionOfIdentity Φ).toResolutionOfIdentity

theorem resolutionOfIdentity_apply {s : Set X}
    (hs : MeasurableSet s) : resolutionOfIdentity Φ s = borelExtension Φ (s.indicator 1) :=
  MeasurableResolutionOfIdentity.toResolutionOfIdentity_apply _ s hs

/-! ## Comparison with the vector-measure calculus -/

/-- The variation of the diagonal complex measure of the resolution of the identity is the
scalar spectral measure. -/
theorem variation_toComplexMeasure_self_eq_spectralMeasure (x : H) :
    VectorMeasure.variation ((resolutionOfIdentity Φ).toComplexMeasure x x)
      = spectralMeasure Φ x := by
  ext s hs
  rw [ResolutionOfIdentity.toComplexMeasure_self_variation_apply _ x s hs,
    resolutionOfIdentity_apply Φ hs, ← real_spectralMeasure_eq_norm_sq Φ hs, ofReal_measureReal]

/-- A bounded Borel function as a `BoundedMeasurableFunction` with complex values. -/
noncomputable def ofBoundedMeasurable {f : X → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ t, |f t| ≤ c) : BoundedMeasurableFunction X ℂ where
  toFun t := (f t : ℂ)
  measurable' := Complex.measurable_ofReal.comp hf
  bounded' := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := c)).subset ?_
    rintro _ ⟨t, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hc t

/-- The two Borel calculi agree: the monotone-class extension `Φ~(f)` of a representation of
`C(X)` is the vector-measure calculus of its resolution of the identity. -/
theorem borelExtension_eq_mapFromScalarKernel {f : X → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ t, |f t| ≤ c) :
    borelExtension Φ f
      = (resolutionOfIdentity Φ).mapFromScalarKernel (ofBoundedMeasurable hf hc) := by
  set E := resolutionOfIdentity Φ with hE
  set g := ofBoundedMeasurable hf hc with hg
  refine borelExtension_eq_of_forall_inner_eq Φ hf ⟨c, hc⟩ fun x => ?_
  have hint := BoundedMeasurableFunction.integrable_toComplexMeasure_variation g E x x
  have h1 : inner ℂ x (E.mapFromScalarKernel g x) = E.scalarIntegral g x x :=
    E.inner_mapFromScalarKernel_apply g x x
  have h2 : E.scalarIntegral g x x = ∫ t, (g t : ℂ) ∂(spectralMeasure Φ x) := by
    rw [ResolutionOfIdentity.scalarIntegral,
      ResolutionOfIdentity.integral_toComplexMeasure_self_eq E x hint,
      variation_toComplexMeasure_self_eq_spectralMeasure Φ x]
  rw [← inner_conj_symm, h1, h2]
  have h3 : ∫ t, (g t : ℂ) ∂(spectralMeasure Φ x) = ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ) :=
    integral_ofReal
  rw [h3, Complex.conj_ofReal]

/-! ## Composition with a Borel symbol -/

section Composition

variable {f : X → ℝ} (hf : Measurable f) (hmem : ∀ t, f t ∈ spectrum ℝ (Φ.borelExtension f))

include hf hmem in
theorem measurable_comp_symbol (g : spectrum ℝ (Φ.borelExtension f) → ℝ)
    (hg : Measurable g) : Measurable fun t => g ⟨f t, hmem t⟩ :=
  hg.comp hf.subtype_mk

include hmem in
omit hf in
theorem bddAbove_comp_symbol (g : C(spectrum ℝ (Φ.borelExtension f), ℝ)) :
    ∃ c, ∀ t, |g ⟨f t, hmem t⟩| ≤ c :=
  ⟨‖g‖, fun t => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨f t, hmem t⟩⟩

/-- `g ↦ Φ~(g ∘ f)` is a ⋆-representation of `C(Sp Φ~(f))`.  Multiplicativity is
`borelExtension_mul`; there is nothing to check about closure, because the Borel calculus is
already a homomorphism on the bounded Borel functions and `g ∘ f` is one of them. -/
noncomputable def compHom :
    C(spectrum ℝ (Φ.borelExtension f), ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) where
  toFun g := Φ.borelExtension fun t => g ⟨f t, hmem t⟩
  map_one' := borelExtension_one Φ
  map_mul' g₁ g₂ := borelExtension_mul Φ
    (measurable_comp_symbol Φ hf hmem _ (map_continuous g₁).measurable)
    (bddAbove_comp_symbol Φ hmem g₁)
    (measurable_comp_symbol Φ hf hmem _ (map_continuous g₂).measurable)
    (bddAbove_comp_symbol Φ hmem g₂)
  map_zero' := by
    change Φ.borelExtension (fun _ : X => (0 : ℝ)) = 0
    exact borelExtension_eq_of_forall_inner_eq Φ measurable_const ⟨0, by simp⟩ fun x => by simp
  map_add' g₁ g₂ := borelExtension_add Φ
    (measurable_comp_symbol Φ hf hmem _ (map_continuous g₁).measurable)
    (measurable_comp_symbol Φ hf hmem _ (map_continuous g₂).measurable)
    (bddAbove_comp_symbol Φ hmem g₁) (bddAbove_comp_symbol Φ hmem g₂)
  commutes' r := by
    have : (fun _ : X => r) = r • (fun _ : X => (1 : ℝ)) := by funext _; simp
    change Φ.borelExtension (fun _ : X => r) = _
    rw [this, borelExtension_smul Φ measurable_const ⟨1, by simp⟩, borelExtension_one]
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' g := by
    show Φ.borelExtension _ = star (Φ.borelExtension _)
    rw [(isSelfAdjoint_borelExtension Φ _).star_eq]
    rfl

include hf hmem in
theorem continuous_compHom : Continuous (compHom Φ hf hmem) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact continuous_of_const fun _ _ => Subsingleton.elim _ _
  · refine AddMonoidHomClass.continuous_of_bound (compHom Φ hf hmem) 1 fun g => ?_
    have hb : ∀ t, |g ⟨f t, hmem t⟩| ≤ ‖g‖ := fun t => by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨f t, hmem t⟩
    rw [one_mul]
    exact norm_borelExtension_le Φ
      (measurable_comp_symbol Φ hf hmem _ (map_continuous g).measurable) hb

include hf hmem in
/-- The continuous calculus of `Φ~(f)` is `g ↦ Φ~(g ∘ f)`, for a bounded Borel symbol `f`
taking values in the spectrum.  By `cfcHom_eq_of_continuous_of_map_id`: `compHom` is a continuous
⋆-representation sending the identity to `Φ~(f)` and the continuous calculus is the only one. -/
theorem cfcHom_borelExtension_eq_compHom :
    cfcHom (isSelfAdjoint_borelExtension Φ f) = compHom Φ hf hmem :=
  cfcHom_eq_of_continuous_of_map_id _ _ (continuous_compHom Φ hf hmem) rfl

include hf hmem in
/-- The composition law for the Borel calculus, with a Borel inner symbol: for bounded Borel
`f` taking values in the spectrum of `A = Φ~(f)` and bounded Borel `g` on that spectrum,

  `A~(g) = Φ~(g ∘ f)`.

The agreement on continuous `g` is discharged rather than assumed: `compHom` *is* the continuous
calculus of `A`, by `cfcHom_borelExtension_eq_compHom`.  The Borel case is then the instance of
`borelExtension_comp_of_agree_on_continuous` at the subtype inclusion of the spectrum, so the
monotone-class argument is needed only at the outer symbol and `f` may be Borel, not merely
continuous. -/
theorem borelExtension_comp_of_measurable
    {g : spectrum ℝ (Φ.borelExtension f) → ℝ} (hg : Measurable g) (hgc : ∃ c, ∀ t, |g t| ≤ c) :
    (cfcHom (isSelfAdjoint_borelExtension Φ f)).borelExtension g
      = Φ.borelExtension fun t => g ⟨f t, hmem t⟩ :=
  borelExtension_comp_of_agree_on_continuous Φ _
    (f := fun t => (⟨f t, hmem t⟩ : spectrum ℝ (Φ.borelExtension f))) hf.subtype_mk
    (fun k => by rw [cfcHom_borelExtension_eq_compHom Φ hf hmem]; rfl) hg hgc

end Composition

end StarAlgHom

/-! ## The self-adjoint case: the two constructions coincide -/

namespace ContinuousLinearMap

open StarAlgHom CompactlySupported CompactlySupportedContinuousMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {a : H →L[ℂ] H}

/-- Sakai's resolution is the distribution function of the scalar spectral measures: the
measure of the open ray `(-∞, λ)` is the quadratic form of `e(λ)` at `x`.

The continuous functions `min 1 (n (λ - t)⁺)` increase to the indicator of the ray, so their
integrals converge to its measure (dominated convergence); through the calculus they are
`cfc (min 1 (n ·)) ((λ1 - a)⁺)`, which converges strongly to the support projection `e(λ)`
(`tendsto_cfc_min_one_mul_apply`). -/
theorem real_spectralMeasure_lt (ha : IsSelfAdjoint a) (x : H) (l : ℝ) :
    (spectralMeasure (cfcHom ha) x).real {t : _root_.spectrum ℝ a | (t : ℝ) < l}
      = RCLike.re (inner ℂ x (sakaiResolution a l x)) := by
  set G : ℕ → ℝ → ℝ := fun n t => min 1 ((n : ℝ) * (l - t)⁺) with hG
  have hGc : ∀ n, Continuous (G n) := fun n => by
    simp only [hG]; fun_prop
  let F : ℕ → C_c(_root_.spectrum ℝ a, ℝ) := fun n =>
    continuousMapEquiv
      ⟨(_root_.spectrum ℝ a).domRestrict (G n), (hGc n).comp continuous_subtype_val⟩
  have hF : ∀ n (t : _root_.spectrum ℝ a), F n t = G n t := fun n t => rfl
  -- (1) the integrals are the quadratic forms of `cfc (G n) a`
  have h1 : ∀ n, ∫ t, F n t ∂(spectralMeasure (cfcHom ha) x)
      = RCLike.re (inner ℂ x (cfc (G n) a x)) := by
    intro n
    rw [integral_spectralMeasure (cfcHom ha) x,
      cfc_apply (f := G n) (a := a) (hf := (hGc n).continuousOn) (ha := ha)]
    simp only [F, Equiv.symm_apply_apply]
  -- (2) `cfc (G n) a = cfc (min 1 (n ·)) ((l1 - a)⁺)`
  have h2 : ∀ n, cfc (G n) a
      = cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) := by
    intro n
    rw [posPart_smul_one_sub_eq_cfc a ha l,
      ← cfc_comp' (fun s : ℝ => min 1 ((n : ℝ) * s)) (fun t : ℝ => (l - t)⁺) a]
  -- (3) the quadratic forms converge to that of `e(l)`
  have hf0 : (0 : H →L[ℂ] H) ≤ (l • (1 : H →L[ℂ] H) - a)⁺ := CFC.posPart_nonneg _
  have h3 : Tendsto (fun n : ℕ => RCLike.re (inner ℂ x (cfc (G n) a x))) atTop
      (𝓝 (RCLike.re (inner ℂ x (sakaiResolution a l x)))) := by
    simp_rw [h2]
    exact (RCLike.continuous_re.tendsto _).comp
      (tendsto_const_nhds.inner (tendsto_cfc_min_one_mul_apply _ hf0 x))
  -- (4) the integrals converge to the measure of the ray (dominated convergence)
  have hmeas : MeasurableSet {t : _root_.spectrum ℝ a | (t : ℝ) < l} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have h4 : Tendsto (fun n => ∫ t, F n t ∂(spectralMeasure (cfcHom ha) x)) atTop
      (𝓝 ((spectralMeasure (cfcHom ha) x).real {t : _root_.spectrum ℝ a | (t : ℝ) < l})) := by
    rw [← integral_indicator_one hmeas]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (F n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [hF, Real.norm_eq_abs, abs_le]
      simp only [hG]
      have h0 : (0 : ℝ) ≤ min 1 ((n : ℝ) * (l - (t : ℝ))⁺) :=
        le_min zero_le_one (mul_nonneg n.cast_nonneg (posPart_nonneg _))
      exact ⟨by linarith, min_le_left _ _⟩
    · simp only [hF]
      by_cases ht : (t : ℝ) < l
      · rw [Set.indicator_of_mem (show t ∈ {t : _root_.spectrum ℝ a | (t : ℝ) < l} from ht),
          Pi.one_apply]
        have hpos : 0 < l - (t : ℝ) := sub_pos.mpr ht
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈1 / (l - (t : ℝ))⌉₊) fun n hn => ?_
        have hn' : 1 / (l - (t : ℝ)) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        rw [div_le_iff₀ hpos] at hn'
        simp only [hG]
        rw [posPart_eq_self.mpr hpos.le, min_eq_left hn']
      · rw [Set.indicator_of_notMem (show t ∉ {t : _root_.spectrum ℝ a | (t : ℝ) < l} from ht)]
        have hz : (l - (t : ℝ))⁺ = 0 := posPart_eq_zero.mpr (by linarith [not_lt.mp ht])
        simp only [hG, hz, mul_zero, min_eq_right (zero_le_one' ℝ)]
        exact tendsto_const_nhds
  simp_rw [h1] at h4
  exact tendsto_nhds_unique h4 h3


/-- The projection-valued measure of the open rays is Sakai's resolution:
`E((-∞, λ)) = e(λ)`.  Through `real_spectralMeasure_lt`, the two constructions of the
spectral theorem on this branch -- the Borel calculus from the scalar measures and the
support-projection resolution -- coincide. -/
theorem resolutionOfIdentity_lt (ha : IsSelfAdjoint a) (l : ℝ) :
    resolutionOfIdentity (cfcHom ha) {t : _root_.spectrum ℝ a | (t : ℝ) < l} =
      sakaiResolution a l := by
  have hmeas : MeasurableSet {t : _root_.spectrum ℝ a | (t : ℝ) < l} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  rw [resolutionOfIdentity_apply (cfcHom ha) hmeas]
  refine eq_of_forall_inner_eq_integral (cfcHom ha)
    (f := {t : _root_.spectrum ℝ a | (t : ℝ) < l}.indicator 1)
    (inner_borelExtension_apply_self (cfcHom ha) (measurable_one.indicator hmeas)
      ⟨1, Set.abs_indicator_one_le _⟩)
    fun x => ?_
  have hsym : ∀ y z, inner ℂ (sakaiResolution a l y) z = inner ℂ y (sakaiResolution a l z) :=
    isSelfAdjoint_iff_isSymmetric.mp (isStarProjection_sakaiResolution a l).isSelfAdjoint
  have hreal : ((RCLike.re (inner ℂ x (sakaiResolution a l x)) : ℝ) : ℂ)
      = inner ℂ x (sakaiResolution a l x) :=
    RCLike.conj_eq_iff_re.mp (by rw [inner_conj_symm, hsym])
  rw [hsym, ← hreal, ← real_spectralMeasure_lt ha x l, ← integral_indicator_one hmeas]

/-- The bounded self-adjoint spectral theorem, scalar-measure form: `⟪x, a x⟫ = ∫ t dμ_x`. -/
theorem inner_apply_eq_integral_of_isSelfAdjoint (ha : IsSelfAdjoint a) (x : H) :
    inner ℂ x (a x)
      = ((∫ t, ((t : _root_.spectrum ℝ a) : ℝ) ∂((cfcHom ha).spectralMeasure x) : ℝ) : ℂ) := by
  set fid : C(_root_.spectrum ℝ a, ℝ) := ⟨fun t => (t : ℝ), continuous_subtype_val⟩
  have hid : cfcHom ha fid = a := by
    conv_rhs => rw [← cfc_id ℝ a, cfc_apply (f := id) (a := a) (ha := ha) (hf := continuousOn_id)]
    rfl
  have hsym : ∀ y z, inner ℂ (cfcHom ha fid y) z = inner ℂ y (cfcHom ha fid z) :=
    isSelfAdjoint_iff_isSymmetric.mp ((cfcHom ha).isSelfAdjoint_apply fid)
  calc inner ℂ x (a x) = inner ℂ x (cfcHom ha fid x) := by rw [hid]
    _ = inner ℂ (cfcHom ha fid x) x := (hsym x x).symm
    _ = _ := inner_apply_apply_self (cfcHom ha) fid x

/-! ## The composition law -/

/-- `g(f(a))` for continuous `f` and Borel `g`: the Borel calculus of `f(a)` at `g` is the
Borel calculus of `a` at `g ∘ f`.

This is what makes the Borel calculus a *calculus* rather than a map and it costs nothing beyond
what is already proved: mathlib's `cfcHom_comp` says the continuous calculus of `f(a)` is the
continuous calculus of `a` precomposed with `f`, which is exactly the shape
`StarAlgHom.borelExtension_comp` — the change of measure principle
([Rudin, *Functional Analysis*, 13.28][rudin1991functional]) — is stated at. -/
theorem borelExtension_cfcHom_comp {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (f : C(spectrum ℝ a, ℝ)) (f' : C(spectrum ℝ a, spectrum ℝ (cfcHom ha f)))
    (hff' : ∀ x, f x = f' x) {g : spectrum ℝ (cfcHom ha f) → ℝ} (hg : Measurable g)
    (hc : ∃ c, ∀ t, |g t| ≤ c) :
    (cfcHom (cfcHom_predicate ha f)).borelExtension g
      = (cfcHom ha).borelExtension (g ∘ f') := by
  have hΦ : cfcHom (cfcHom_predicate ha f)
      = (cfcHom ha).comp (ContinuousMap.compStarAlgHom' ℝ ℝ f') :=
    StarAlgHom.ext fun k => (cfcHom_comp ha f f' hff' k).symm
  rw [hΦ]
  exact StarAlgHom.borelExtension_comp _ f' hg hc

/-! ## The normal case: the joint spectral measure -/

/-- The real-valued continuous functional calculus of a normal operator, as a ⋆-representation
of `C(_root_.spectrum ℂ a, ℝ)`: mathlib's complex calculus `cfcHom ha` restricted to real-valued
functions. -/
noncomputable def realCfcHom (ha : IsStarNormal a) : C(_root_.spectrum ℂ a, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
  ((cfcHom ha).restrictScalars ℝ).comp
    (ContinuousMap.compStarAlgHom (_root_.spectrum ℂ a) (StarAlgHom.ofId ℝ ℂ)
      Complex.continuous_ofReal)

theorem realCfcHom_apply (ha : IsStarNormal a) (f : C(_root_.spectrum ℂ a, ℝ)) :
    realCfcHom ha f = cfcHom ha ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ :=
  rfl

/-- `Complex.re` between the spectra of a self-adjoint operator. -/
noncomputable def spectrumRe (ha : IsSelfAdjoint a) : C(_root_.spectrum ℂ a, _root_.spectrum ℝ a) :=
  ⟨Subtype.map Complex.re fun _ hz => ha.spectrumRestricts.subset_preimage hz,
    Complex.continuous_re.subtype_map _⟩

/-- The real calculus of a self-adjoint operator is its normal calculus restricted along
`Complex.re`.  Mathlib's `SpectrumRestricts.cfcHom_eq_restrict` makes the scalar restriction a
precomposition; this names the precomposed factor `realCfcHom`, which is what turns the
change-of-measure principle into the bridge between the self-adjoint and the normal theory. -/
theorem cfcHom_eq_realCfcHom_comp (ha : IsSelfAdjoint a) :
    cfcHom ha = (realCfcHom ha.isStarNormal).comp
      (ContinuousMap.compStarAlgHom' ℝ ℝ (spectrumRe ha)) := by
  rw [ha.spectrumRestricts.cfcHom_eq_restrict
    (⟨Complex.re, Complex.continuous_re⟩ : C(ℂ, ℝ)) ha ha.isStarNormal]
  rfl

/-- `realCfcHom` on the restriction of a global function is `cfc` of its complexification. -/
theorem realCfcHom_eq_cfc (ha : IsStarNormal a) (g : ℂ → ℝ) (hg : Continuous g) :
    realCfcHom ha ⟨(_root_.spectrum ℂ a).domRestrict g, hg.comp continuous_subtype_val⟩
      = cfc (fun z => (g z : ℂ)) a := by
  rw [cfc_apply (f := fun z => (g z : ℂ)) (a := a) (ha := ha)
    (hf := (Complex.continuous_ofReal.comp hg).continuousOn)]
  rfl

/-- Reconstruction of a normal operator from its real and imaginary parts:
`a = Φ(re) + i Φ(im)`. -/
theorem realCfcHom_re_add_I_smul_im (ha : IsStarNormal a) :
    realCfcHom ha
        ⟨(_root_.spectrum ℂ a).domRestrict Complex.re,
          Complex.continuous_re.comp continuous_subtype_val⟩
      + Complex.I • realCfcHom ha
        ⟨(_root_.spectrum ℂ a).domRestrict Complex.im,
          Complex.continuous_im.comp continuous_subtype_val⟩
      = a := by
  rw [realCfcHom_eq_cfc ha Complex.re Complex.continuous_re,
    realCfcHom_eq_cfc ha Complex.im Complex.continuous_im,
    ← cfc_const_mul Complex.I (fun z : ℂ => (z.im : ℂ)) a,
    ← cfc_add a (fun z : ℂ => (z.re : ℂ)) (fun z : ℂ => Complex.I * (z.im : ℂ))]
  conv_rhs => rw [← cfc_id ℂ a]
  exact cfc_congr fun z _ => by rw [id, mul_comm]; exact Complex.re_add_im z

/-- The bounded normal spectral theorem, scalar-measure form: `⟪x, a x⟫ = ∫ z dμ_x`. -/
theorem inner_apply_eq_integral_of_isStarNormal (ha : IsStarNormal a) (x : H) :
    inner ℂ x (a x) =
      ∫ z, ((z : _root_.spectrum ℂ a) : ℂ) ∂((realCfcHom ha).spectralMeasure x) := by
  set Φ := realCfcHom ha
  set fre : C(_root_.spectrum ℂ a, ℝ) :=
    ⟨(_root_.spectrum ℂ a).domRestrict Complex.re,
      Complex.continuous_re.comp continuous_subtype_val⟩
  set fim : C(_root_.spectrum ℂ a, ℝ) :=
    ⟨(_root_.spectrum ℂ a).domRestrict Complex.im,
      Complex.continuous_im.comp continuous_subtype_val⟩
  have hsym : ∀ (f : C(_root_.spectrum ℂ a, ℝ)) y z, inner ℂ (Φ f y) z = inner ℂ y (Φ f z) :=
    fun f => isSelfAdjoint_iff_isSymmetric.mp (Φ.isSelfAdjoint_apply f)
  have hr : inner ℂ x (Φ fre x) = ((∫ z, fre z ∂(Φ.spectralMeasure x) : ℝ) : ℂ) := by
    rw [← hsym, inner_apply_apply_self]
  have hi : inner ℂ x (Φ fim x) = ((∫ z, fim z ∂(Φ.spectralMeasure x) : ℝ) : ℂ) := by
    rw [← hsym, inner_apply_apply_self]
  have hint : Integrable (fun z : _root_.spectrum ℂ a => (z : ℂ)) (Φ.spectralMeasure x) :=
    (BoundedContinuousFunction.mkOfCompact
      (⟨fun z : _root_.spectrum ℂ a => (z : ℂ), continuous_subtype_val⟩ :
        C(_root_.spectrum ℂ a, ℂ))).integrable _
  have hI := Complex.re_add_im (∫ z, ((z : _root_.spectrum ℂ a) : ℂ) ∂(Φ.spectralMeasure x))
  have hre' : (∫ z, ((z : _root_.spectrum ℂ a) : ℂ) ∂(Φ.spectralMeasure x)).re
      = ∫ z, fre z ∂(Φ.spectralMeasure x) := by
    have := integral_re (𝕜 := ℂ) hint
    simp only [RCLike.re_to_complex] at this
    exact this.symm
  have him' : (∫ z, ((z : _root_.spectrum ℂ a) : ℂ) ∂(Φ.spectralMeasure x)).im
      = ∫ z, fim z ∂(Φ.spectralMeasure x) := by
    have := integral_im (𝕜 := ℂ) hint
    simp only [RCLike.im_to_complex] at this
    exact this.symm
  rw [← hI, hre', him']
  conv_lhs => rw [← realCfcHom_re_add_I_smul_im ha]
  rw [_root_.add_apply, inner_add_right, _root_.smul_apply, inner_smul_right, hr, hi, mul_comm]


end ContinuousLinearMap
