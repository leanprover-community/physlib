/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.BorelOperator
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.PVM.ProjectionValuedMeasure

/-!
# The projection-valued measure of a representation of `C(X)`

Borel indicator operators form a resolution of the identity. Its scalar measures
agree with the vector-state measures of the representation. The Borel composition
law identifies spectral marginals.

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

/-- The resolution of the identity defined by the Borel operators of indicators. -/
noncomputable def resolutionOfIdentity : ResolutionOfIdentity X H :=
  ResolutionOfIdentity.ofMeasurable (borelExtension Φ ∘ (Set.indicator · 1))
    (fun _ ↦ isStarProjection_borelExtension_indicator Φ)
    (borelExtension_indicator_empty Φ) (borelExtension_indicator_univ Φ)
    (hasSum_borelExtension_indicator_apply Φ)

theorem resolutionOfIdentity_apply {s : Set X}
    (hs : MeasurableSet s) : resolutionOfIdentity Φ s = borelExtension Φ (s.indicator 1) :=
  ResolutionOfIdentity.ofMeasurable_apply hs

/-! ## Comparison with the vector-measure calculus -/

/-- The variation of the diagonal complex measure of the resolution of the identity is the
scalar spectral measure. -/
theorem variation_toComplexMeasure_self_eq_spectralMeasure (x : H) :
    VectorMeasure.variation ((resolutionOfIdentity Φ).toComplexMeasure x x)
      = spectralMeasure Φ x := by
  ext s hs
  rw [ResolutionOfIdentity.toComplexMeasure_self_variation_apply _ x s hs,
    resolutionOfIdentity_apply Φ hs, ← real_spectralMeasure_eq_norm_sq Φ hs, ofReal_measureReal]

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

/-! ## The composition law -/

/-! ## The normal case: the joint spectral measure -/

/-- The real-valued continuous functional calculus of a normal operator, as a ⋆-representation
of `C(_root_.spectrum ℂ a, ℝ)`: mathlib's complex calculus `cfcHom ha` restricted to real-valued
functions. -/
noncomputable def realCfcHom (ha : IsStarNormal a) : C(_root_.spectrum ℂ a, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
  ((cfcHom ha).restrictScalars ℝ).comp
    (ContinuousMap.compStarAlgHom (_root_.spectrum ℂ a) (StarAlgHom.ofId ℝ ℂ)
      Complex.continuous_ofReal)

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

end ContinuousLinearMap
