/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.BoundedTransformRange
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.ComplexCalculus
/-!
# The spectral theorem for unbounded normal operators

For a normal operator `T` (`LinearPMap.IsNormal`: closed, densely defined, `T†T = TT†`)
with bornification
`Z = T (1 + T†T)^{-1/2}` and real calculus `Φ = realCfcHom hZ` on `_root_.spectrum ℂ Z`,

  `T = Φ.complexExtension β⁻¹`,  `β⁻¹(z) = z / √(1 - |z|²)`

(`LinearPMap.eq_complexExtension_betaInvC`; [Bourbaki, *Théories spectrales*, IV §5 Def. 3
and Cor. 1][bourbaki2023spectral]; [Schmüdgen, *Unbounded Self-adjoint Operators*,
§5.2][schmudgen2012unbounded]).

The scalar spectral measure of a vector is the pushforward of its bounded-transform spectral
measure along the inverse transform. Its second moment characterizes the operator domain.

## References

* [N. Bourbaki, *Théories spectrales*, IV §5 nos. 2–4][bourbaki2023spectral]
* [K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  §5.2][schmudgen2012unbounded]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/SpectralTheoremNormal.lean`, with the author's permission.
-/

@[expose] public section

open Filter Topology MeasureTheory ContinuousLinearMap StarAlgHom Function
open scoped ENNReal LinearPMap

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- For `0 ≤ r` with `r² < 1`: `1 / √(1 + (r/√(1-r²))²) = √(1 - r²)`. -/
theorem inv_sqrt_one_add_sq_div_sqrt {r : ℝ} (hr : r ^ 2 < 1) :
    1 / Real.sqrt (1 + (r / Real.sqrt (1 - r ^ 2)) ^ 2) = Real.sqrt (1 - r ^ 2) := by
  have hpos : 0 < 1 - r ^ 2 := by linarith
  have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hpos.le
  rw [div_pow, hsq, show (1 : ℝ) + r ^ 2 / (1 - r ^ 2) = 1 / (1 - r ^ 2) by field_simp; ring,
    Real.sqrt_div' _ hpos.le, Real.sqrt_one, one_div_one_div]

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
theorem measurable_betaInvC {Z : H →L[ℂ] H} : Measurable (betaInvC (Z := Z)) :=
  measurable_betaInv.comp measurable_subtype_coe

omit [CompleteSpace H] in
theorem norm_betaInvC {Z : H →L[ℂ] H} (z : _root_.spectrum ℂ Z) :
    ‖betaInvC z‖ = ‖(z : ℂ)‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
  unfold betaInvC betaInv
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

omit [CompleteSpace H] in
theorem re_betaInvC {Z : H →L[ℂ] H} (z : _root_.spectrum ℂ Z) :
    (betaInvC z).re = (z : ℂ).re / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
  unfold betaInvC betaInv; rw [Complex.div_ofReal_re]

omit [CompleteSpace H] in
theorem im_betaInvC {Z : H →L[ℂ] H} (z : _root_.spectrum ℂ Z) :
    (betaInvC z).im = (z : ℂ).im / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
  unfold betaInvC betaInv; rw [Complex.div_ofReal_im]

variable {T : H →ₗ.[ℂ] H}

/-- `(1 + T†T)⁻¹ = Φ(1 - |z|²)` in the real calculus of the bornification. -/
theorem vonNeumannResolvent_eq_realCfcHom (hN : IsNormal T) :
    vonNeumannResolvent T = realCfcHom (hN.isStarNormal_boundedTransform)
      ⟨fun z => 1 - ‖(z : ℂ)‖ ^ 2, by fun_prop⟩ := by
  set Z := boundedTransform T with hZdef
  have hZ := hN.isStarNormal_boundedTransform
  set Φ : C(_root_.spectrum ℂ Z, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) := ContinuousLinearMap.realCfcHom hZ with hΦ
  set fre : C(_root_.spectrum ℂ Z, ℝ) :=
    ⟨(_root_.spectrum ℂ Z).domRestrict Complex.re,
      Complex.continuous_re.continuousOn.domRestrict⟩
    with hfre
  set fim : C(_root_.spectrum ℂ Z, ℝ) :=
    ⟨(_root_.spectrum ℂ Z).domRestrict Complex.im,
      Complex.continuous_im.continuousOn.domRestrict⟩
    with hfim
  -- (1) `Z = Φ re + i Φ im`, (2) `Z† Z = Φ |z|²`, (3) `B = Φ (c * c)`, hence `√B = Φ c`
  have h1 : Φ fre + Complex.I • Φ fim = Z :=
    ContinuousLinearMap.realCfcHom_re_add_I_smul_im hZ
  have hcomm : Φ fre * Φ fim = Φ fim * Φ fre := by rw [← map_mul, mul_comm, map_mul]
  have hAsa := Φ.isSelfAdjoint_apply fre
  have hCsa := Φ.isSelfAdjoint_apply fim
  have h2 : ContinuousLinearMap.adjoint Z * Z = Φ (fre * fre + fim * fim) := by
    have hadj : ContinuousLinearMap.adjoint Z = Φ fre - Complex.I • Φ fim := by
      calc ContinuousLinearMap.adjoint Z
          = ContinuousLinearMap.adjoint (Φ fre + Complex.I • Φ fim) := by rw [h1]
        _ = _ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_smul, hAsa.star_eq,
            hCsa.star_eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    have hZZ : ContinuousLinearMap.adjoint Z * Z
        = (Φ fre - Complex.I • Φ fim) * (Φ fre + Complex.I • Φ fim) := by
      calc ContinuousLinearMap.adjoint Z * Z = (Φ fre - Complex.I • Φ fim) * Z := by rw [hadj]
        _ = _ := by rw [h1]
    rw [hZZ, _root_.map_add Φ, _root_.map_mul Φ, _root_.map_mul Φ]
    -- `(A - iC)(A + iC) = A² + C²` with `AC = CA`
    simp only [Algebra.smul_def]
    set A := Φ fre; set C := Φ fim; set i := algebraMap ℂ (H →L[ℂ] H) Complex.I with hi
    have hi2 : i * i = -1 := by
      rw [hi, ← _root_.map_mul, Complex.I_mul_I, _root_.map_neg, _root_.map_one]
    have hiA : i * A = A * i := Algebra.commutes _ _
    have hiC : i * C = C * i := Algebra.commutes _ _
    calc (A - i * C) * (A + i * C)
        = A * A + (A * i) * C - (i * C) * A - (i * C) * (i * C) := by noncomm_ring
      _ = A * A + (i * A) * C - (i * C) * A - ((i * i) * (C * C)) := by
          rw [hiA]
          congr 1
          calc (i * C) * (i * C) = i * (C * i) * C := by noncomm_ring
            _ = i * (i * C) * C := by rw [hiC]
            _ = (i * i) * (C * C) := by noncomm_ring
      _ = A * A + C * C := by
          rw [hi2, mul_assoc i A C, hcomm, ← mul_assoc i C A, neg_one_mul, sub_neg_eq_add]
          abel
  have hnsq : (fun z : _root_.spectrum ℂ Z => ‖(z : ℂ)‖ ^ 2) = ⇑(fre * fre + fim * fim) := by
    funext z
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, hfre, hfim,
      ContinuousMap.coe_mk, Set.domRestrict_apply, Complex.sq_norm, Complex.normSq_apply]
  have hB : vonNeumannResolvent T = 1 - Φ (fre * fre + fim * fim) := by
    have := boundedTransform_adjoint_comp T hN.isClosed hN.dense_domain
    rw [h2] at this
    rw [this]; abel
  rw [hB, ← _root_.map_one Φ, ← _root_.map_sub Φ]
  congr 1
  ext z
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.coe_mk]
  rw [congrFun hnsq z]

/-- The unit circle is null for the calculus of the bornification: `Φ~(1_{|z|=1}) = 0`,
since `B · Φ~(1_{|z|=1}) = Φ((1 - |z|²) 1_{|z|=1}) = 0` and `B` is injective. -/
theorem borelExtension_indicator_unit_circle (hN : IsNormal T) :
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

/-- The spectral theorem for unbounded normal operators: a closed densely defined normal
operator `T` is the complex unbounded
extension of `β⁻¹ : z ↦ z / √(1 - |z|²)` in the real calculus `Φ = realCfcHom hZ` of its
bornification `Z = T (1 + T†T)^{-1/2}`:

  `T = Φ.complexExtension β⁻¹`.

Both sides have domain `range √B` (`range_vonNeumannResolventSqrt` and `D_{|β⁻¹|}` is the
range of `Φ~(√(1 - |z|²)) = √B`) and on `√B y` both give `Z y = Φ(re) y + i Φ(im) y`. -/
theorem eq_complexExtension_betaInvC (hN : IsNormal T) :
    (realCfcHom (hN.isStarNormal_boundedTransform)).complexExtension betaInvC
      = T := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact LinearPMap.ext (Subsingleton.elim _ _) fun _ _ _ => Subsingleton.elim _ _
  set Z := boundedTransform T with hZdef
  have hZ := hN.isStarNormal_boundedTransform
  set Φ : C(_root_.spectrum ℂ Z, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) := ContinuousLinearMap.realCfcHom hZ with hΦ
  -- the continuous functions `re`, `im`, `|z|²`, `√(1 - |z|²)`
  set fre : C(_root_.spectrum ℂ Z, ℝ) :=
    ⟨(_root_.spectrum ℂ Z).domRestrict Complex.re,
      Complex.continuous_re.continuousOn.domRestrict⟩
    with hfre
  set fim : C(_root_.spectrum ℂ Z, ℝ) :=
    ⟨(_root_.spectrum ℂ Z).domRestrict Complex.im,
      Complex.continuous_im.continuousOn.domRestrict⟩
    with hfim
  set c : C(_root_.spectrum ℂ Z, ℝ) := ⟨fun z => Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2), by fun_prop⟩ with hc
  have hZ1 : ∀ z : _root_.spectrum ℂ Z, ‖(z : ℂ)‖ ≤ 1 := fun z =>
    (spectrum.norm_le_norm_of_mem z.2).trans
      (norm_boundedTransform_le_one T hN.isClosed hN.dense_domain)
  have h1 : Φ fre + Complex.I • Φ fim = Z :=
    ContinuousLinearMap.realCfcHom_re_add_I_smul_im hZ
  -- (3) `B = Φ (c * c)`, `√B = Φ c`
  have h3 : vonNeumannResolvent T = Φ (c * c) := by
    rw [vonNeumannResolvent_eq_realCfcHom hN]
    congr 1
    ext z
    simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk, hc]
    rw [← sq, Real.sq_sqrt (by nlinarith [hZ1 z, norm_nonneg (z : ℂ)])]
  -- (4) `√B = Φ c`
  have hc0 : (0 : C(_root_.spectrum ℂ Z, ℝ)) ≤ c := ContinuousMap.le_def.mpr fun z => by
    simp only [hc, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
    exact Real.sqrt_nonneg _
  have h4 : vonNeumannResolventSqrt T = Φ c := by
    unfold vonNeumannResolventSqrt
    rw [h3, _root_.map_mul Φ]
    exact CFC.sqrt_mul_self (Φ c) (Φ.apply_nonneg hc0)
  -- (5) the unit circle is `Φ`-null
  have hEN : borelExtension Φ ({z : _root_.spectrum ℂ Z | ‖(z : ℂ)‖ = 1}.indicator 1) = 0 :=
    borelExtension_indicator_unit_circle hN
  set N : Set (_root_.spectrum ℂ Z) := {z | ‖(z : ℂ)‖ = 1} with hNcirc
  have hNm : MeasurableSet N := measurableSet_eq_fun measurable_subtype_coe.norm measurable_const
  have hoff : ∀ z : _root_.spectrum ℂ Z, z ∉ N → ‖(z : ℂ)‖ ^ 2 < 1 := fun z hz => by
    have : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne (hZ1 z) hz
    nlinarith [norm_nonneg (z : ℂ)]
  have hspos : ∀ z : _root_.spectrum ℂ Z, z ∉ N → Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) ≠ 0 := fun z hz =>
    (Real.sqrt_pos.mpr (by linarith [hoff z hz])).ne'
  -- (6) `D_{|β⁻¹|} = range Φ c = range √B = D(T)`
  set h : _root_.spectrum ℂ Z → ℝ := fun z => ‖(z : ℂ)‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) with hh
  have hhm : Measurable h := measurable_subtype_coe.norm.div
    (measurable_const.sub (measurable_subtype_coe.norm.pow_const 2)).sqrt
  have hCh : borelExtension Φ (fun z => 1 / Real.sqrt (1 + h z ^ 2)) = Φ c := by
    rw [borelExtension_congr_of_eqOn Φ (measurable_inv_sqrt_one_add_sq hhm)
      ⟨1, abs_inv_sqrt_one_add_sq_le _⟩ c.continuous.measurable (exists_abs_le_of_continuous c)
      hNm hEN (fun z hz => inv_sqrt_one_add_sq_div_sqrt (hoff z hz)), borelExtension_coe]
  have hrange : LinearMap.range (Φ c : H →ₗ[ℂ] H) = unboundedDomain Φ h := by
    rw [← hCh]; exact range_borelExtension_inv_sqrt Φ hhm
  have hdom : (Φ.complexExtension betaInvC).domain = T.domain := by
    rw [← range_vonNeumannResolventSqrt hN.isClosed hN.dense_domain, h4, hrange]
    ext x
    rw [mem_complexExtension_domain_iff Φ measurable_betaInvC, mem_unboundedDomain_iff Φ hhm]
    simp only [norm_betaInvC, hh]
  -- (7) the values agree
  refine LinearPMap.ext hdom fun x hfx hgx => ?_
  have hx : x ∈ LinearMap.range (Φ c : H →ₗ[ℂ] H) := by
    rw [hrange, mem_unboundedDomain_iff Φ hhm]
    have := hfx
    rw [mem_complexExtension_domain_iff Φ measurable_betaInvC] at this
    simpa only [norm_betaInvC, hh] using this
  obtain ⟨a, ha⟩ := hx
  have ha' : borelExtension Φ (⇑c) a = x := by rw [borelExtension_coe]; exact ha
  have hpart : ∀ (g : C(_root_.spectrum ℂ Z, ℝ)) (g' : _root_.spectrum ℂ Z → ℝ)
      (hg' : Measurable g')
      (hgg' : ∀ z, g' z = g z / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2)) (hg1 : ∀ z, |g z| ≤ 1)
      (hmem : x ∈ unboundedDomain Φ g'),
      unboundedExtension Φ g' ⟨x, hmem⟩ = Φ g a := by
    intro g g' hg' hgg' hg1 hmem
    have hbound : ∀ z, |g' z * c z| ≤ 1 := fun z => by
      rw [hgg']
      by_cases hs : Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) = 0
      · simp [hc, hs]
      · have : c z = Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := rfl
        rw [this, div_mul_cancel₀ _ hs]; exact hg1 z
    have hmem' : borelExtension Φ (⇑c) a ∈ unboundedDomain Φ g' := by rw [ha']; exact hmem
    rw [show (⟨x, hmem⟩ : (unboundedExtension Φ g').domain) = ⟨_, hmem'⟩ from
        Subtype.ext ha'.symm,
      unboundedExtension_apply_borelExtension Φ hg' c.continuous.measurable
        (exists_abs_le_of_continuous c) hbound a hmem',
      borelExtension_congr_of_eqOn Φ
        (by exact hg'.mul c.continuous.measurable : Measurable (g' * ⇑c)) ⟨1, hbound⟩
        g.continuous.measurable (exists_abs_le_of_continuous g) hNm hEN
        (fun z hz => by
          simp only [Pi.mul_apply, hgg', hc, ContinuousMap.coe_mk]
          exact div_mul_cancel₀ _ (hspos z hz)),
      borelExtension_coe]
  have hre : ∀ z : _root_.spectrum ℂ Z, |fre z| ≤ 1 := fun z =>
    (Complex.abs_re_le_norm _).trans (hZ1 z)
  have him : ∀ z : _root_.spectrum ℂ Z, |fim z| ≤ 1 := fun z =>
    (Complex.abs_im_le_norm _).trans (hZ1 z)
  rw [Φ.complexExtension_apply]
  change unboundedExtension Φ (fun t => (betaInvC t).re) ⟨x, mem_unboundedDomain_re Φ hfx⟩
    + Complex.I • unboundedExtension Φ (fun t => (betaInvC t).im)
      ⟨x, mem_unboundedDomain_im Φ hfx⟩ = _
  rw [hpart fre (fun z => (betaInvC z).re) (Complex.measurable_re.comp measurable_betaInvC)
    re_betaInvC hre, hpart fim (fun z => (betaInvC z).im)
    (Complex.measurable_im.comp measurable_betaInvC) im_betaInvC him,
    ← _root_.smul_apply, ← _root_.add_apply, h1,
    boundedTransform_apply T hN.isClosed hN.dense_domain a]
  congr 1
  refine Subtype.ext ?_
  change vonNeumannResolventSqrt T a = x
  rw [h4, ← ha]; rfl

/-- The domain of a normal operator is `{x | ∫ |β⁻¹|² dμ_x < ∞}` for the scalar spectral
measures of its bornification. -/
theorem mem_domain_iff_lintegral_of_isNormal (hN : IsNormal T) {x : H} :
    x ∈ T.domain ↔ ∫⁻ z, ENNReal.ofReal (‖betaInvC z‖ ^ 2)
      ∂((realCfcHom (hN.isStarNormal_boundedTransform)).spectralMeasure x)
        < ⊤ := by
  rw [← mem_complexExtension_domain_iff _ measurable_betaInvC,
    eq_complexExtension_betaInvC hN]

end LinearPMap

/-! ## The scalar spectral measure on `ℂ` -/

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →ₗ.[ℂ] H)

open Classical in
/-- The spectral measure of `x` relative to a normal operator `T`, as a measure on `ℂ`: the
pushforward along `β⁻¹` of the scalar spectral measure of `x` for the calculus of the
bornification.  Junk `0` unless `T` is normal. -/
noncomputable def spectralMeasureC (x : H) : Measure ℂ :=
  if h : IsNormal T then
    ((realCfcHom h.isStarNormal_boundedTransform).spectralMeasure x).map betaInvC
  else 0

instance (x : H) : IsFiniteMeasure (spectralMeasureC T x) := by
  unfold spectralMeasureC
  split_ifs
  · infer_instance
  · infer_instance

variable {T}
variable (hN : IsNormal T)
include hN

theorem spectralMeasureC_def (x : H) :
    spectralMeasureC T x = (StarAlgHom.spectralMeasure
      (realCfcHom (hN.isStarNormal_boundedTransform)) x).map betaInvC := by
  rw [spectralMeasureC, dite_eq_left hN]

/-- `D(T) = {x | ∫ |z|² dμ^T_x < ∞}`. -/
theorem mem_domain_iff_lintegral_spectralMeasureC {x : H} :
    x ∈ T.domain ↔ ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂spectralMeasureC T x < ⊤ := by
  rw [spectralMeasureC_def hN,
    lintegral_map (measurable_norm.pow_const 2).ennreal_ofReal measurable_betaInvC,
    mem_domain_iff_lintegral_of_isNormal hN]

/-- `⟪x, T x⟫ = ∫ z dμ^T_x` for `x ∈ D(T)`. -/
theorem inner_self_apply_eq_integral_spectralMeasureC (x : T.domain) :
    inner ℂ (x : H) (T x) = ∫ z, z ∂spectralMeasureC T x := by
  have h := eq_complexExtension_betaInvC hN
  set Φ := realCfcHom (hN.isStarNormal_boundedTransform) with hΦ
  have hx : (x : H) ∈ (Φ.complexExtension betaInvC).domain := by rw [h]; exact x.2
  have hTx : T x = Φ.complexExtension betaInvC ⟨x, hx⟩ := by
    rw [apply_congr h.symm x.2]
  rw [spectralMeasureC_def hN, integral_map (f := fun z : ℂ => z)
    measurable_betaInvC.aemeasurable measurable_id.aestronglyMeasurable, hTx]
  exact inner_self_complexExtension_apply Φ measurable_betaInvC ⟨x, hx⟩

end LinearPMap
