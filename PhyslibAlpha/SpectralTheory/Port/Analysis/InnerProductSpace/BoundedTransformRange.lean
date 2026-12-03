/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.UnboundedExtension
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SpectralResolution
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.BoundedTransform

/-!
# `range (1 + T†T)^{-1/2} = D(T)`

For a closed densely defined `T` with `B = (1 + T†T)⁻¹`, `range √B = D(T)`
([Bourbaki, *Théories spectrales*, IV §5 no. 1, formula (1)][bourbaki2023spectral];
[Schmüdgen, Lemma 5.8][schmudgen2012unbounded]).

## Main results

* `LinearPMap.norm_inner_le_of_mem_domain`, `LinearPMap.range_vonNeumannResolventSqrt`

## References

* [N. Bourbaki, *Théories spectrales*, IV §5 no. 1 formula (1)][bourbaki2023spectral]
* [K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Lemma 5.8][schmudgen2012unbounded]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/BoundedTransformRange.lean`, with the author's permission.
-/

@[expose] public section

open Filter Topology MeasureTheory ContinuousLinearMap StarAlgHom
open scoped ENNReal LinearPMap

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H}

/-- `‖√B y‖² = re ⟪B y, y⟫`. -/
theorem norm_sq_vonNeumannResolventSqrt (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H))
    (y : H) :
    ‖vonNeumannResolventSqrt T y‖ ^ 2 = RCLike.re (inner ℂ (vonNeumannResolvent T y) y) := by
  have hsym : ∀ a b, inner ℂ (vonNeumannResolventSqrt T a) b
      = inner ℂ a (vonNeumannResolventSqrt T b) :=
    isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_vonNeumannResolventSqrt T)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hsym]
  have h : vonNeumannResolventSqrt T (vonNeumannResolventSqrt T y) = vonNeumannResolvent T y := by
    change (vonNeumannResolventSqrt T * vonNeumannResolventSqrt T) y = _
    rw [vonNeumannResolventSqrt_mul_self T hclosed hdense]
  have hBsym : ∀ a b, inner ℂ (vonNeumannResolvent T a) b = inner ℂ a (vonNeumannResolvent T b) :=
    isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_vonNeumannResolvent T hclosed hdense)
  rw [h, ← hBsym y y]

/-- The graph inequality: for `x ∈ D(T)`, `|⟪x, y⟫| ≤ √(‖x‖² + ‖T x‖²) · ‖√B y‖`.  Indeed
`⟪x, y⟫ = ⟪T x, T(B y)⟫ + ⟪x, B y⟫` and `‖T(By)‖² + ‖By‖² = re ⟪B y, y⟫ = ‖√B y‖²`. -/
theorem norm_inner_le_of_mem_domain (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H))
    (x : T.domain) (y : H) :
    ‖inner ℂ (x : H) y‖
      ≤ Real.sqrt (‖(x : H)‖ ^ 2 + ‖T x‖ ^ 2) * ‖vonNeumannResolventSqrt T y‖ := by
  obtain ⟨hz, hTz, hrel⟩ := vonNeumannResolvent_spec T hclosed hdense y
  have hfa := adjoint_isFormalAdjoint (T := T) hdense
  -- `⟪x, y⟫ = ⟪T x, T (B y)⟫ + ⟪x, B y⟫`
  have h1 : inner ℂ (x : H) y
      = inner ℂ (T x) (T ⟨vonNeumannResolvent T y, hz⟩)
        + inner ℂ (x : H) (vonNeumannResolvent T y) := by
    conv_lhs => rw [← hrel]
    rw [inner_add_right]
    congr 1
    rw [← inner_conj_symm, hfa ⟨_, hTz⟩ x, inner_conj_symm]
  -- `‖T (B y)‖² + ‖B y‖² = re ⟪B y, y⟫ = ‖√B y‖²`
  have h2 : ‖T ⟨vonNeumannResolvent T y, hz⟩‖ ^ 2 + ‖vonNeumannResolvent T y‖ ^ 2
      = ‖vonNeumannResolventSqrt T y‖ ^ 2 := by
    rw [norm_sq_vonNeumannResolventSqrt hclosed hdense]
    have h3 : inner ℂ (vonNeumannResolvent T y) (T† ⟨T ⟨vonNeumannResolvent T y, hz⟩, hTz⟩)
        = inner ℂ (T ⟨vonNeumannResolvent T y, hz⟩) (T ⟨vonNeumannResolvent T y, hz⟩) := by
      rw [← inner_conj_symm, hfa ⟨_, hTz⟩ ⟨_, hz⟩, inner_conj_symm]
    have key : inner ℂ (vonNeumannResolvent T y) y
        = inner ℂ (vonNeumannResolvent T y)
          (T† ⟨T ⟨vonNeumannResolvent T y, hz⟩, hTz⟩ + vonNeumannResolvent T y) := by
      congr 1
      exact hrel.symm
    rw [key, inner_add_right, h3, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [h1]
  calc ‖inner ℂ (T x) (T ⟨vonNeumannResolvent T y, hz⟩)
        + inner ℂ (x : H) (vonNeumannResolvent T y)‖
      ≤ ‖T x‖ * ‖T ⟨vonNeumannResolvent T y, hz⟩‖ + ‖(x : H)‖ * ‖vonNeumannResolvent T y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ Real.sqrt (‖(x : H)‖ ^ 2 + ‖T x‖ ^ 2)
          * Real.sqrt (‖T ⟨vonNeumannResolvent T y, hz⟩‖ ^ 2 + ‖vonNeumannResolvent T y‖ ^ 2) := by
        -- Cauchy–Schwarz in `ℝ²`
        have ha := norm_nonneg (x : H); have hb := norm_nonneg (T x)
        have hc := norm_nonneg (T ⟨vonNeumannResolvent T y, hz⟩)
        have hd := norm_nonneg (vonNeumannResolvent T y)
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.le_sqrt_of_sq_le
        nlinarith [sq_nonneg (‖T x‖ * ‖vonNeumannResolvent T y‖
          - ‖(x : H)‖ * ‖T ⟨vonNeumannResolvent T y, hz⟩‖)]
    _ = _ := by rw [h2, Real.sqrt_sq (norm_nonneg _)]

/-- The range of `√B = (1 + T†T)^{-1/2}` is the domain of `T`, for any closed densely
defined `T`.  The inclusion `⊆` is
`vonNeumannResolventSqrt_mem_domain_all`.  For `⊇`: in the calculus `Φ` of `B` on
`_root_.spectrum ℝ B ⊆ [0, 1]`, the range of `√B = Φ~(√b)` is `{x | ∫ (1-b)/b dμ_x < ∞}`
(`range_borelExtension_inv_sqrt` with `f = √((1-b)/b)`, off the null set `{b = 0}`) and for
`x ∈ D(T)` the graph inequality `|⟪x, z⟫| ≤ ‖(x, Tx)‖ ‖√B z‖` bounds that integral by
`‖x‖² + ‖Tx‖²` (`lintegral_sq_le_of_norm_inner_le`). -/
theorem range_vonNeumannResolventSqrt (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H)) :
    LinearMap.range (vonNeumannResolventSqrt T : H →ₗ[ℂ] H) = T.domain := by
  have hB := isSelfAdjoint_vonNeumannResolvent T hclosed hdense
  set Φ : C(_root_.spectrum ℝ (vonNeumannResolvent T), ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) := cfcHom hB with hΦ
  have hB0 : (0 : H →L[ℂ] H) ≤ vonNeumannResolvent T := by
    rw [ContinuousLinearMap.le_def, sub_zero]
    exact isPositive_vonNeumannResolvent T hclosed hdense
  have hB1 : vonNeumannResolvent T ≤ 1 := by
    have h := boundedTransform_adjoint_comp T hclosed hdense
    have h0 : (0 : H →L[ℂ] H) ≤ 1 - vonNeumannResolvent T := by
      rw [← h, ← ContinuousLinearMap.star_eq_adjoint]
      exact star_mul_self_nonneg _
    exact sub_nonneg.mp h0
  have hspec0 : ∀ b : _root_.spectrum ℝ (vonNeumannResolvent T), 0 ≤ (b : ℝ) :=
    fun b => spectrum_nonneg_of_nonneg hB0 b.2
  have hspec1 : ∀ b : _root_.spectrum ℝ (vonNeumannResolvent T), (b : ℝ) ≤ 1 := fun b =>
    (le_algebraMap_iff_spectrum_le hB).mp (by simpa using hB1) _ b.2
  -- the coordinate and its square root in the calculus
  have hid : borelExtension Φ (fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => (b : ℝ))
      = vonNeumannResolvent T := by
    have hc : Continuous (fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => (b : ℝ)) :=
      continuous_subtype_val
    have hcfc : cfcHom hB ⟨fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => (b : ℝ), hc⟩
        = cfc (id : ℝ → ℝ) (vonNeumannResolvent T) := by
      rw [cfc_apply (f := (id : ℝ → ℝ)) (a := vonNeumannResolvent T) (ha := hB)
        (hf := continuousOn_id)]
      rfl
    rw [show (fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => (b : ℝ))
        = ⇑(⟨_, hc⟩ : C(_, ℝ)) from rfl, borelExtension_coe, hΦ, hcfc,
      cfc_id ℝ (vonNeumannResolvent T)]
  have hsqrt : borelExtension Φ (fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => Real.sqrt b)
      = vonNeumannResolventSqrt T := by
    have hc : Continuous (fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => Real.sqrt b) :=
      continuous_subtype_val.sqrt
    have hcfc : cfcHom hB ⟨fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => Real.sqrt b, hc⟩
        = cfc Real.sqrt (vonNeumannResolvent T) := by
      rw [cfc_apply (f := Real.sqrt) (a := vonNeumannResolvent T) (ha := hB)
        (hf := Real.continuous_sqrt.continuousOn)]
      rfl
    rw [show (fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => Real.sqrt b)
        = ⇑(⟨_, hc⟩ : C(_, ℝ)) from rfl, borelExtension_coe, hΦ, hcfc]
    unfold vonNeumannResolventSqrt
    rw [CFC.sqrt_eq_real_sqrt _ hB0, cfcₙ_eq_cfc]
  -- the null set `{b = 0}`
  set N : Set (_root_.spectrum ℝ (vonNeumannResolvent T)) := {b | (b : ℝ) = 0} with hN
  have hNm : MeasurableSet N := measurableSet_eq_fun measurable_subtype_coe measurable_const
  have hEN : borelExtension Φ (N.indicator 1) = 0 := by
    have hzero :
        ((fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => (b : ℝ)) * N.indicator 1) = 0 := by
      funext b
      classical
      by_cases hb : b ∈ N
      · have hb' : (b : ℝ) = 0 := hb
        simp [Set.indicator_of_mem hb, hb']
      · simp [Set.indicator_of_notMem hb]
    have hprod : vonNeumannResolvent T * borelExtension Φ (N.indicator 1) = 0 := by
      calc vonNeumannResolvent T * borelExtension Φ (N.indicator 1)
          = borelExtension Φ (fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => (b : ℝ))
            * borelExtension Φ (N.indicator 1) := by rw [hid]
        _ = borelExtension Φ ((fun b : _root_.spectrum ℝ (vonNeumannResolvent T) => (b : ℝ))
            * N.indicator 1) :=
            (borelExtension_mul Φ measurable_subtype_coe
              ⟨1, fun b => by rw [abs_of_nonneg (hspec0 b)]; exact hspec1 b⟩
              (measurable_one.indicator hNm) ⟨1, Set.abs_indicator_one_le N⟩).symm
        _ = 0 := by rw [hzero, borelExtension_zero]
    ext x
    have := congrArg (fun S : H →L[ℂ] H => S x) hprod
    change vonNeumannResolvent T (borelExtension Φ (N.indicator 1) x) = (0 : H →L[ℂ] H) x at this
    rw [_root_.zero_apply] at this
    exact vonNeumannResolvent_injective T hclosed hdense (by rw [this]; simp)
  -- `f = √((1-b)/b)`: its transform datum `C_f` is `√b` off `N`
  set f : _root_.spectrum ℝ (vonNeumannResolvent T) → ℝ := fun b => Real.sqrt ((1 - b) / b) with hf
  have hfm : Measurable f :=
    ((measurable_const.sub measurable_subtype_coe).div measurable_subtype_coe).sqrt
  have hCf : borelExtension Φ (fun b => 1 / Real.sqrt (1 + f b ^ 2))
      = vonNeumannResolventSqrt T := by
    rw [← hsqrt]
    refine borelExtension_congr_of_eqOn Φ (measurable_inv_sqrt_one_add_sq hfm)
      ⟨1, abs_inv_sqrt_one_add_sq_le f⟩ measurable_subtype_coe.sqrt
      ⟨1, fun b => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.mpr (hspec1 b)⟩ hNm hEN fun b hb => ?_
    have hb0 : (0 : ℝ) < b := lt_of_le_of_ne (hspec0 b) (Ne.symm hb)
    have h1b : (0 : ℝ) ≤ 1 - b := by linarith [hspec1 b]
    simp only [hf]
    rw [Real.sq_sqrt (div_nonneg h1b hb0.le),
      show (1 : ℝ) + (1 - b) / b = 1 / b by field_simp; ring,
      Real.sqrt_div' _ hb0.le, Real.sqrt_one, one_div_one_div]
  have hrange := range_borelExtension_inv_sqrt Φ hfm
  rw [hCf] at hrange
  rw [hrange]
  ext x
  constructor
  · intro hx
    rw [← hrange] at hx
    obtain ⟨y, rfl⟩ := hx
    exact (vonNeumannResolventSqrt_mem_domain_all T hclosed hdense y).choose
  · intro hx
    rw [mem_unboundedDomain_iff Φ hfm]
    have hg0 : ∀ b : _root_.spectrum ℝ (vonNeumannResolvent T), 0 ≤ Real.sqrt (b : ℝ) :=
      fun b => Real.sqrt_nonneg _
    have hg1 : ∀ b : _root_.spectrum ℝ (vonNeumannResolvent T), Real.sqrt (b : ℝ) ≤ 1 :=
      fun b => Real.sqrt_le_one.mpr (hspec1 b)
    have hgk : ∀ b : _root_.spectrum ℝ (vonNeumannResolvent T), Real.sqrt (b : ℝ) * f b ≤ 1 := by
      intro b
      simp only [hf]
      rw [← Real.sqrt_mul (hspec0 b)]
      refine Real.sqrt_le_one.mpr ?_
      rcases eq_or_lt_of_le (hspec0 b) with hb | hb
      · rw [← hb]; simp
      · rw [mul_div_cancel₀ _ hb.ne']; linarith [hspec1 b]
    have hM : 0 ≤ Real.sqrt (‖x‖ ^ 2 + ‖T ⟨x, hx⟩‖ ^ 2) := Real.sqrt_nonneg _
    have hbound := lintegral_sq_le_of_norm_inner_le Φ measurable_subtype_coe.sqrt hg0 hg1 hfm
      (fun b => Real.sqrt_nonneg _) hgk hM (x := x) (fun z => by
        rw [hsqrt]
        exact norm_inner_le_of_mem_domain hclosed hdense ⟨x, hx⟩ z)
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top

end LinearPMap
