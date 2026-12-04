/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.ContinuousSpectralCalculus
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.BoundedTransformRange
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SpectralResolution
public import PhyslibAlpha.SpectralTheory.SpectralIntegral

/-!
# The spectral theorem for unbounded normal operators

Reconstruct a normal operator from its spectral resolution.

## i. Overview

The inverse bounded transform gives the moments of a normal operator. Continuous
regularization gives the domain from the second moment. The graph identity gives
the quadratic form from the first moment.

## ii. Key results

- `LinearPMap.normalSpectralResolution` constructs the projection-valued measure
  on the complex plane.
- `LinearPMap.mem_domain_iff_lintegral_spectralMeasureC` gives the square-moment domain.
- `LinearPMap.eq_spectralIntegral_normalSpectralResolution` reconstructs the operator.

## iii. Table of contents

- A. The inverse bounded transform and operator domain
- B. The scalar spectral measure on `ℂ`

## iv. References

* [N. Bourbaki, *Théories spectrales*, IV §5 nos. 2–4][bourbaki2023spectral]
* [K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  §5.2][schmudgen2012unbounded]

Ported from or4nge19/lgt-ym at `0671122046fa`,
`EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/SpectralTheoremNormal.lean`, with the author's
permission.
-/

@[expose] public section

open Filter Topology MeasureTheory ContinuousLinearMap StarAlgHom Function
open scoped ENNReal LinearPMap

/-! ## A. The inverse bounded transform and operator domain -/

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inverse bounded transform on the open unit disk with its total division extension. -/
noncomputable def betaInv (z : ℂ) : ℂ :=
  z / (Real.sqrt (1 - ‖z‖ ^ 2) : ℂ)

lemma measurable_betaInv : Measurable betaInv := by
  unfold betaInv
  fun_prop

/-- `β⁻¹ : z ↦ z / √(1 - |z|²)` on the spectrum of a normal bornification, extended
by `0` on the unit circle. -/
noncomputable def betaInvC {Z : H →L[ℂ] H} (z : _root_.spectrum ℂ Z) : ℂ :=
  betaInv z

omit [CompleteSpace H] in
lemma measurable_betaInvC {Z : H →L[ℂ] H} : Measurable (betaInvC (Z := Z)) :=
  measurable_betaInv.comp measurable_subtype_coe

omit [CompleteSpace H] in
lemma norm_betaInvC {Z : H →L[ℂ] H} (z : _root_.spectrum ℂ Z) :
    ‖betaInvC z‖ = ‖(z : ℂ)‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
  unfold betaInvC betaInv
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

variable {T : H →ₗ.[ℂ] H}

/-- `(1 + T†T)⁻¹ = Φ(1 - |z|²)` in the real calculus of the bornification. -/
lemma vonNeumannResolvent_eq_realCfcHom (hN : IsNormal T) :
    vonNeumannResolvent T = realCfcHom (hN.isStarNormal_boundedTransform)
      ⟨fun z => 1 - ‖(z : ℂ)‖ ^ 2, by fun_prop⟩ := by
  let Z := boundedTransform T
  let Ψ : C(_root_.spectrum ℂ Z, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    cfcHom hN.isStarNormal_boundedTransform
  let e := (ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ Z)
  let q : C(_root_.spectrum ℂ Z, ℝ) :=
    ⟨fun z ↦ 1 - ‖(z : ℂ)‖ ^ 2, by fun_prop⟩
  let complexify := ContinuousMap.compStarAlgHom (_root_.spectrum ℂ Z)
    (StarAlgHom.ofId ℝ ℂ) Complex.continuous_ofReal
  have hq : complexify q = 1 - star e * e := by
    apply ContinuousMap.ext
    intro z
    change ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 - (starRingEnd ℂ) (z : ℂ) * (z : ℂ)
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hid : Ψ e = Z := cfcHom_id hN.isStarNormal_boundedTransform
  change vonNeumannResolvent T = Ψ (complexify q)
  rw [hq, _root_.map_sub Ψ, _root_.map_one Ψ, _root_.map_mul Ψ, map_star Ψ e, hid,
    ContinuousLinearMap.star_eq_adjoint,
    boundedTransform_adjoint_comp T hN.isClosed hN.dense_domain]
  abel

/-- The unit circle is null for the calculus of the bornification: `Φ~(1_{|z|=1}) = 0`,
since `B · Φ~(1_{|z|=1}) = Φ((1 - |z|²) 1_{|z|=1}) = 0` and `B` is injective. -/
lemma borelExtension_indicator_unit_circle (hN : IsNormal T) :
    (realCfcHom (hN.isStarNormal_boundedTransform)).borelExtension
      ({z : _root_.spectrum ℂ (boundedTransform T) | ‖(z : ℂ)‖ = 1}.indicator 1) = 0 := by
  set Z := boundedTransform T with hZdef
  have hZ := hN.isStarNormal_boundedTransform
  set Φ : C(_root_.spectrum ℂ Z, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) := ContinuousLinearMap.realCfcHom hZ with hΦ
  set q : C(_root_.spectrum ℂ Z, ℝ) := ⟨fun z => 1 - ‖(z : ℂ)‖ ^ 2, by fun_prop⟩ with hq
  have h3 : vonNeumannResolvent T = Φ q := vonNeumannResolvent_eq_realCfcHom hN
  set N : Set (_root_.spectrum ℂ Z) := {z | ‖(z : ℂ)‖ = 1} with hNcirc
  have hNm : MeasurableSet N := measurableSet_eq_fun measurable_subtype_coe.norm measurable_const
  have hprod : vonNeumannResolvent T * borelExtension Φ (N.indicator 1) = 0 := by
    rw [h3, ← borelExtension_coe, ← borelExtension_mul Φ q.continuous.measurable
      (exists_abs_le_of_continuous _) (measurable_one.indicator hNm)
      ⟨1, Set.abs_indicator_one_le N⟩]
    have : (⇑q * N.indicator 1) = 0 := by
      funext z
      classical
      by_cases hz : z ∈ N
      · have hz' : ‖(z : ℂ)‖ = 1 := hz
        simp [Set.indicator_of_mem hz, hq, hz']
      · simp [Set.indicator_of_notMem hz]
    rw [this, borelExtension_zero]
  ext x
  have := congrArg (fun S : H →L[ℂ] H => S x) hprod
  change vonNeumannResolvent T (borelExtension Φ (N.indicator 1) x) = (0 : H →L[ℂ] H) x at this
  rw [_root_.zero_apply] at this
  exact vonNeumannResolvent_injective T hN.isClosed hN.dense_domain (by rw [this]; simp)

/-- The continuous symbol of the positive graph factor of the bounded transform. -/
noncomputable def boundedTransformWeight (T : H →ₗ.[ℂ] H) :
    C(_root_.spectrum ℂ (boundedTransform T), ℝ) :=
  ⟨fun z ↦ Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2), by fun_prop⟩

lemma norm_le_one_of_mem_spectrum_boundedTransform (hN : IsNormal T)
    (z : _root_.spectrum ℂ (boundedTransform T)) : ‖(z : ℂ)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial H with h | h
  · have : IsEmpty (_root_.spectrum ℂ (boundedTransform T)) := by
      rw [spectrum.of_subsingleton]
      infer_instance
    exact isEmptyElim z
  · exact (spectrum.norm_le_norm_of_mem z.2).trans
      (norm_boundedTransform_le_one T hN.isClosed hN.dense_domain)

lemma boundedTransformWeight_sq (hN : IsNormal T)
    (z : _root_.spectrum ℂ (boundedTransform T)) :
    boundedTransformWeight T z ^ 2 = 1 - ‖(z : ℂ)‖ ^ 2 := by
  have hz := norm_le_one_of_mem_spectrum_boundedTransform hN z
  exact Real.sq_sqrt (by nlinarith [norm_nonneg (z : ℂ)])

lemma vonNeumannResolventSqrt_eq_realCfcHom (hN : IsNormal T) :
    vonNeumannResolventSqrt T =
      realCfcHom hN.isStarNormal_boundedTransform (boundedTransformWeight T) := by
  unfold vonNeumannResolventSqrt
  refine CFC.sqrt_unique ?_ (StarAlgHom.apply_nonneg _ (fun z ↦ Real.sqrt_nonneg _))
  rw [← map_mul, vonNeumannResolvent_eq_realCfcHom hN]
  congr 1
  ext z
  exact (pow_two (boundedTransformWeight T z)).symm.trans (boundedTransformWeight_sq hN z)

lemma boundedTransformWeight_pos_ae (hN : IsNormal T) (x : H) :
    ∀ᵐ z ∂(realCfcHom hN.isStarNormal_boundedTransform).spectralMeasure x,
      0 < boundedTransformWeight T z := by
  let Z := boundedTransform T
  let Φ := realCfcHom hN.isStarNormal_boundedTransform
  let N : Set (_root_.spectrum ℂ Z) := {z | ‖(z : ℂ)‖ = 1}
  have hNm : MeasurableSet N := measurableSet_eq_fun measurable_subtype_coe.norm measurable_const
  have hzero : Φ.spectralMeasure x N = 0 := by
    rw [← ofReal_measureReal, real_spectralMeasure_eq_norm_sq Φ hNm,
      show Φ.borelExtension (N.indicator 1) = 0 from borelExtension_indicator_unit_circle hN]
    simp
  have hn : ∀ᵐ z ∂Φ.spectralMeasure x, z ∉ N := ae_iff.mpr (by simpa using hzero)
  filter_upwards [hn] with z hz
  have hzle := norm_le_one_of_mem_spectrum_boundedTransform hN z
  have hzlt : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne hzle hz
  exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (z : ℂ)])

lemma inv_sq_boundedTransformWeight (hN : IsNormal T)
    {z : _root_.spectrum ℂ (boundedTransform T)} (hz : 0 < boundedTransformWeight T z) :
    (boundedTransformWeight T z)⁻¹ ^ 2 = 1 + ‖betaInvC z‖ ^ 2 := by
  rw [norm_betaInvC, div_pow, inv_pow, ← one_div]
  change 1 / boundedTransformWeight T z ^ 2 =
    1 + ‖(z : ℂ)‖ ^ 2 / boundedTransformWeight T z ^ 2
  field_simp [hz.ne']
  nlinarith [boundedTransformWeight_sq hN z]

/-- The second moment of the inverse symbol is finite exactly on the operator domain. -/
lemma mem_domain_iff_lintegral_of_isNormal (hN : IsNormal T) {x : H} :
    x ∈ T.domain ↔ ∫⁻ z, ENNReal.ofReal (‖betaInvC z‖ ^ 2)
      ∂((realCfcHom (hN.isStarNormal_boundedTransform)).spectralMeasure x) < ⊤ := by
  let Φ := realCfcHom hN.isStarNormal_boundedTransform
  let c := boundedTransformWeight T
  have hrange : LinearMap.range (Φ c).toLinearMap = T.domain := by
    rw [← vonNeumannResolventSqrt_eq_realCfcHom hN]
    exact range_vonNeumannResolventSqrt hN.isClosed hN.dense_domain
  constructor
  · intro hx
    rw [← hrange] at hx
    obtain ⟨y, rfl⟩ := hx
    change (∫⁻ z, ENNReal.ofReal (‖betaInvC z‖ ^ 2) ∂Φ.spectralMeasure (Φ c y)) < ⊤
    rw [Φ.spectralMeasure_continuous_apply y c, lintegral_withDensity_eq_lintegral_mul _
      (c.continuous.measurable.pow_const 2).ennreal_ofReal
      (measurable_betaInvC.norm.pow_const 2).ennreal_ofReal]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (b := ∫⁻ _, 1 ∂Φ.spectralMeasure y) ?_
    · filter_upwards [boundedTransformWeight_pos_ae hN y] with z hz
      have hzle := norm_le_one_of_mem_spectrum_boundedTransform hN z
      change ENNReal.ofReal (c z ^ 2) * ENNReal.ofReal (‖betaInvC z‖ ^ 2) ≤ 1
      rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_betaInvC, div_pow]
      change ENNReal.ofReal (c z ^ 2 * (‖(z : ℂ)‖ ^ 2 / c z ^ 2)) ≤ 1
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hz.ne'), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (z : ℂ)])
    · simp
  · intro h
    rw [← hrange]
    refine Φ.mem_range_apply_of_integrable_inv_sq x c (boundedTransformWeight_pos_ae hN x) ?_
    apply (lintegral_ofReal_ne_top_iff_integrable (f := fun z ↦ (c z)⁻¹ ^ 2)
      (by fun_prop)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
    have hsum : (∫⁻ z, ENNReal.ofReal ((c z)⁻¹ ^ 2) ∂Φ.spectralMeasure x) =
        ∫⁻ z, (1 + ENNReal.ofReal (‖betaInvC z‖ ^ 2)) ∂Φ.spectralMeasure x := by
      apply lintegral_congr_ae
      filter_upwards [boundedTransformWeight_pos_ae hN x] with z hz
      change ENNReal.ofReal ((boundedTransformWeight T z)⁻¹ ^ 2) = _
      rw [inv_sq_boundedTransformWeight hN hz, ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ENNReal.ofReal_one]
    rw [hsum, lintegral_add_left measurable_const, lintegral_one]
    exact (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, h⟩).ne

/-- The diagonal coefficient on the graph of the bounded transform is a weighted
continuous spectral integral. -/
lemma inner_graph_eq_integral (hN : IsNormal T) (y : H) :
    inner ℂ
        (realCfcHom hN.isStarNormal_boundedTransform (boundedTransformWeight T) y)
        (boundedTransform T y) =
      ∫ z : _root_.spectrum ℂ (boundedTransform T),
        (boundedTransformWeight T z : ℂ) * (z : ℂ)
        ∂(realCfcHom hN.isStarNormal_boundedTransform).spectralMeasure y := by
  let Z := boundedTransform T
  let Φ := realCfcHom hN.isStarNormal_boundedTransform
  let c := boundedTransformWeight T
  let r : C(_root_.spectrum ℂ Z, ℝ) :=
    ⟨Complex.re ∘ Subtype.val, Complex.continuous_re.comp continuous_subtype_val⟩
  let s : C(_root_.spectrum ℂ Z, ℝ) :=
    ⟨Complex.im ∘ Subtype.val, Complex.continuous_im.comp continuous_subtype_val⟩
  let μ := Φ.spectralMeasure y
  have hZ : Φ r + Complex.I • Φ s = Z := realCfcHom_re_add_I_smul_im _
  have hcoeff (f : C(_root_.spectrum ℂ Z, ℝ)) :
      inner ℂ (Φ c y) (Φ f y) = ((∫ z, (c * f) z ∂μ : ℝ) : ℂ) := by
    calc
      _ = inner ℂ y (Φ c (Φ f y)) :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (Φ.isSelfAdjoint_apply c)) y (Φ f y)
      _ = inner ℂ y (Φ (c * f) y) := by rw [map_mul]; rfl
      _ = _ := Φ.inner_apply_continuous y (c * f)
  have hcpx (f : C(_root_.spectrum ℂ Z, ℝ)) :
      Integrable (fun z ↦ ((c * f) z : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (c * f).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change inner ℂ (Φ c y) (Z y) = _
  rw [← hZ, _root_.add_apply, _root_.smul_apply, inner_add_right, inner_smul_right,
    hcoeff r, hcoeff s, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (hcpx r) ((hcpx s).const_mul _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  change ((c z * r z : ℝ) : ℂ) + Complex.I * ((c z * s z : ℝ) : ℂ) =
    (c z : ℂ) * (z : ℂ)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← mul_assoc, mul_comm Complex.I (c z : ℂ),
    mul_assoc, ← mul_add, mul_comm Complex.I]
  exact congrArg ((c z : ℂ) * ·) (Complex.re_add_im (z : ℂ))

/-- The quadratic form equals the first moment of the inverse symbol. -/
lemma inner_self_apply_eq_integral_betaInv (hN : IsNormal T) (x : T.domain) :
    inner ℂ (x : H) (T x) =
      ∫ z, betaInvC z ∂(realCfcHom hN.isStarNormal_boundedTransform).spectralMeasure x := by
  let Φ := realCfcHom hN.isStarNormal_boundedTransform
  let c := boundedTransformWeight T
  have hx : (x : H) ∈ LinearMap.range (vonNeumannResolventSqrt T).toLinearMap := by
    rw [range_vonNeumannResolventSqrt hN.isClosed hN.dense_domain]
    exact x.2
  obtain ⟨y, hy⟩ := hx
  have hy' : Φ c y = (x : H) := by
    rw [← vonNeumannResolventSqrt_eq_realCfcHom hN]
    exact hy
  have hTx : T x = boundedTransform T y := by
    rw [boundedTransform_apply T hN.isClosed hN.dense_domain]
    exact congrArg T (Subtype.ext hy.symm)
  rw [hTx]
  change inner ℂ (x : H) (boundedTransform T y) = ∫ z, betaInvC z ∂Φ.spectralMeasure (x : H)
  rw [← hy', inner_graph_eq_integral hN y, Φ.spectralMeasure_continuous_apply y c,
    integral_withDensity_eq_integral_toReal_smul
      (c.continuous.measurable.pow_const 2).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [boundedTransformWeight_pos_ae hN y] with z hz
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Complex.ofReal_pow]
  change (c z : ℂ) * (z : ℂ) = (c z : ℂ) ^ 2 * ((z : ℂ) / (c z : ℂ))
  field_simp [Complex.ofReal_ne_zero.mpr hz.ne']


/-! ## B. The scalar spectral measure on `ℂ` -/

/-- The projection-valued spectral measure of a normal operator on the complex plane. -/
noncomputable def normalSpectralResolution (hN : IsNormal T) : ResolutionOfIdentity ℂ H :=
  (realCfcHom hN.isStarNormal_boundedTransform).resolutionOfIdentity.map
    betaInvC measurable_betaInvC

variable (T : H →ₗ.[ℂ] H)

open Classical in
/-- The spectral measure of `x` relative to a normal operator `T`, as a measure on `ℂ`: the
pushforward along `β⁻¹` of the scalar spectral measure of `x` for the calculus of the
bornification.  Junk `0` unless `T` is normal. -/
noncomputable def spectralMeasureC (x : H) : Measure ℂ :=
  if h : IsNormal T then (normalSpectralResolution h).scalarMeasure x else 0

variable {T}
variable (hN : IsNormal T)
include hN

/-- The vector-state measures of the normal resolution are the scalar spectral measures. -/
lemma normalSpectralResolution_scalarMeasure (x : H) :
    (normalSpectralResolution hN).scalarMeasure x = spectralMeasureC T x := by
  rw [spectralMeasureC, dite_eq_left hN]

lemma spectralMeasureC_def (x : H) :
    spectralMeasureC T x = (StarAlgHom.spectralMeasure
      (realCfcHom (hN.isStarNormal_boundedTransform)) x).map betaInvC := by
  rw [← normalSpectralResolution_scalarMeasure hN, normalSpectralResolution,
    ResolutionOfIdentity.scalarMeasure_map, ResolutionOfIdentity.scalarMeasure,
    variation_toComplexMeasure_self_eq_spectralMeasure]

/-- `D(T) = {x | ∫ |z|² dμ^T_x < ∞}`. -/
lemma mem_domain_iff_lintegral_spectralMeasureC {x : H} :
    x ∈ T.domain ↔ ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂spectralMeasureC T x < ⊤ := by
  rw [spectralMeasureC_def hN,
    lintegral_map (measurable_norm.pow_const 2).ennreal_ofReal measurable_betaInvC,
    mem_domain_iff_lintegral_of_isNormal hN]

/-- `⟪x, T x⟫ = ∫ z dμ^T_x` for `x ∈ D(T)`. -/
lemma inner_self_apply_eq_integral_spectralMeasureC (x : T.domain) :
    inner ℂ (x : H) (T x) = ∫ z, z ∂spectralMeasureC T x := by
  rw [spectralMeasureC_def hN, integral_map (f := fun z : ℂ ↦ z)
    measurable_betaInvC.aemeasurable measurable_id.aestronglyMeasurable]
  exact inner_self_apply_eq_integral_betaInv hN x

/-- A normal operator is the spectral integral of the identity on the complex plane. -/
lemma eq_spectralIntegral_normalSpectralResolution :
    T = (normalSpectralResolution hN).spectralIntegral id measurable_id := by
  apply (normalSpectralResolution hN).eq_spectralIntegral measurable_id hN.dense_domain
  · intro x
    rw [normalSpectralResolution_scalarMeasure]
    exact mem_domain_iff_lintegral_spectralMeasureC hN
  · intro x
    rw [normalSpectralResolution_scalarMeasure]
    exact inner_self_apply_eq_integral_spectralMeasureC hN x

end LinearPMap
