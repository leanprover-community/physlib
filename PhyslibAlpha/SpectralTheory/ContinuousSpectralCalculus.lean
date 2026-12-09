/-
Copyright (c) 2026 Physlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SpectralMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Continuous spectral calculus on vectors

Apply continuous functional calculus to individual vectors.

## i. Overview

The scalar measures of a continuous representation give norm identities and strong convergence
on individual vectors. Continuous regularization of a reciprocal then gives a range criterion.

## ii. Key results

- `norm_sq_apply_continuous` expresses the squared norm as a spectral integral.
- `tendsto_apply_continuous_of_dominated` gives strong convergence on each vector.
- `mem_range_apply_of_integrable_inv_sq` identifies vectors in the range by a square moment.

## iii. Table of contents

- A. Vector-state measures and norms
- B. Dominated convergence on vectors
- C. Range criterion from reciprocal integrability

## iv. References

* None
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ## A. Vector-state measures and norms -/

namespace StarAlgHom

variable {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H))

/-- The diagonal coefficient of a real symbol is its real integral, viewed in `ℂ`. -/
lemma inner_apply_continuous (x : H) (f : C(X, ℝ)) :
    inner ℂ x (Φ f x) = ((∫ t, f t ∂Φ.spectralMeasure x : ℝ) : ℂ) := by
  rw [Φ.integral_spectralMeasure_continuous x f]
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [show (starRingEnd ℂ) (inner ℂ x (Φ f x)) = inner ℂ (Φ f x) x from
    inner_conj_symm (Φ f x) x]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (Φ.isSelfAdjoint_apply f)) x x

/-- The diagonal coefficient after applying a real symbol is the integral weighted by its square. -/
lemma integral_mul_sq_spectralMeasure (x : H) (f g : C(X, ℝ)) :
    ∫ t, g t * f t ^ 2 ∂Φ.spectralMeasure x =
      RCLike.re (inner ℂ (Φ f x) (Φ g (Φ f x))) := by
  suffices (∫ t, (g * f ^ 2) t ∂Φ.spectralMeasure x) = _ by
    simpa only [ContinuousMap.mul_apply, ContinuousMap.pow_apply] using this
  have hfg : g * f ^ 2 = f * (g * f) := by ring
  rw [hfg, Φ.integral_spectralMeasure_continuous, map_mul, map_mul]
  change RCLike.re (inner ℂ x (Φ f (Φ g (Φ f x)))) = _
  exact congrArg RCLike.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (Φ.isSelfAdjoint_apply f)) x (Φ g (Φ f x))).symm

/-- The square norm of a represented real symbol is its scalar second moment. -/
lemma norm_sq_apply_continuous (x : H) (f : C(X, ℝ)) :
    ‖Φ f x‖ ^ 2 = ∫ t, f t ^ 2 ∂Φ.spectralMeasure x := by
  simpa only [ContinuousMap.one_apply, one_mul, map_one, one_apply_eq_self,
    inner_self_eq_norm_sq] using (Φ.integral_mul_sq_spectralMeasure x f 1).symm

/-- Applying a real continuous symbol weights the scalar measure by its square. -/
lemma spectralMeasure_continuous_apply (x : H) (f : C(X, ℝ)) :
    Φ.spectralMeasure (Φ f x) =
      (Φ.spectralMeasure x).withDensity (fun t ↦ ENNReal.ofReal (f t ^ 2)) := by
  have hI : Integrable (fun t ↦ f t ^ 2) (Φ.spectralMeasure x) :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have := isFiniteMeasure_withDensity_ofReal hI.2
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let k := CompactlySupportedContinuousMap.continuousMapEquiv.symm g
  change (∫ t, k t ∂Φ.spectralMeasure (Φ f x)) =
    ∫ t, k t ∂(Φ.spectralMeasure x).withDensity (fun t ↦ ENNReal.ofReal (f t ^ 2))
  rw [Φ.integral_spectralMeasure_continuous, ← Φ.integral_mul_sq_spectralMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (f.continuous.measurable.pow_const 2).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (⇑k)]
  simp [ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]

/-! ## B. Dominated convergence on vectors -/

/-- Uniform domination in scalar L² and pointwise convergence give Cauchy vectors. -/
lemma cauchySeq_apply_continuous_of_dominated (x : H) (f : ℕ → C(X, ℝ)) (bound : X → ℝ)
    (hb : Integrable (bound ^ 2) (Φ.spectralMeasure x))
    (hf : ∀ n, ∀ᵐ t ∂Φ.spectralMeasure x, ‖f n t‖ ≤ bound t)
    {g : X → ℝ} (hg : ∀ᵐ t ∂Φ.spectralMeasure x,
      Tendsto (fun n ↦ f n t) atTop (𝓝 (g t))) :
    CauchySeq (fun n ↦ Φ (f n) x) := by
  have hd : Tendsto (fun p : ℕ × ℕ ↦ ∫ t, (f p.1 t - f p.2 t) ^ 2 ∂Φ.spectralMeasure x)
      atTop (𝓝 0) := by
    have hc := tendsto_integral_filter_of_dominated_convergence
      (μ := Φ.spectralMeasure x) (l := (atTop : Filter (ℕ × ℕ)))
      (F := fun p t ↦ (f p.1 t - f p.2 t) ^ 2) (f := 0)
      ((4 : ℝ) • (bound ^ 2))
      (Eventually.of_forall fun p ↦
        (((f p.1).continuous.sub (f p.2).continuous).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        filter_upwards [hf p.1, hf p.2] with t hp hq
        have hn := (norm_sub_le (f p.1 t) (f p.2 t)).trans (add_le_add hp hq)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hn' := pow_le_pow_left₀ (norm_nonneg _) hn 2
        rw [Real.norm_eq_abs, sq_abs] at hn'
        change _ ≤ (4 : ℝ) * bound t ^ 2
        linarith)
      (hb.smul (4 : ℝ))
      (by
        filter_upwards [hg] with t ht
        rw [← prod_atTop_atTop_eq]
        simpa only [Function.comp_def, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
          Pi.zero_apply] using
          (((ht.comp tendsto_fst).sub (ht.comp tendsto_snd)).pow 2))
    simpa using hc
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have ht := (Real.continuous_sqrt.tendsto 0).comp hd
  rw [Real.sqrt_zero] at ht
  apply ht.congr
  intro p
  change Real.sqrt (∫ t, (f p.1 - f p.2) t ^ 2 ∂Φ.spectralMeasure x) = dist _ _
  rw [← Φ.norm_sq_apply_continuous x (f p.1 - f p.2)]
  rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm, map_sub, sub_apply]

/-- Uniformly bounded convergence to a continuous symbol gives convergence on each vector. -/
lemma tendsto_apply_continuous_of_dominated (x : H) (f : ℕ → C(X, ℝ)) (g : C(X, ℝ))
    (M : ℝ) (hf : ∀ n, ∀ᵐ t ∂Φ.spectralMeasure x, ‖(f n - g) t‖ ≤ M)
    (hg : ∀ᵐ t ∂Φ.spectralMeasure x, Tendsto (fun n ↦ f n t) atTop (𝓝 (g t))) :
    Tendsto (fun n ↦ Φ (f n) x) atTop (𝓝 (Φ g x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun n ↦ ∫ t, (f n - g) t ^ 2 ∂Φ.spectralMeasure x)
      atTop (𝓝 0) := by
    have hc := tendsto_integral_of_dominated_convergence
      (μ := Φ.spectralMeasure x) (F := fun n t ↦ (f n - g) t ^ 2) (f := 0)
      (fun _ ↦ M ^ 2)
      (fun n ↦ ((f n - g).continuous.pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ by
        filter_upwards [hf n] with t hn
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
        rw [Real.norm_eq_abs, sq_abs] at hsq
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ((f n - g) t))]
        exact hsq)
      (by
        filter_upwards [hg] with t ht
        simpa only [ContinuousMap.sub_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
          Pi.zero_apply] using (ht.sub_const (g t)).pow 2)
    simpa using hc
  have ht := (Real.continuous_sqrt.tendsto 0).comp hd
  rw [Real.sqrt_zero] at ht
  apply ht.congr
  intro n
  change Real.sqrt (∫ t, (f n - g) t ^ 2 ∂Φ.spectralMeasure x) = _
  rw [← Φ.norm_sq_apply_continuous x (f n - g), Real.sqrt_sq (norm_nonneg _), map_sub, sub_apply]

/-! ## C. Range criterion from reciprocal integrability -/

/-- Square-integrability of the reciprocal allows a vector to be recovered from the range. -/
lemma mem_range_apply_of_integrable_inv_sq (x : H) (c : C(X, ℝ))
    (hc : ∀ᵐ t ∂Φ.spectralMeasure x, 0 < c t)
    (hI : Integrable (fun t ↦ (c t)⁻¹ ^ 2) (Φ.spectralMeasure x)) :
    x ∈ LinearMap.range (Φ c).toLinearMap := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < ε n := by positivity
  let u (n : ℕ) : C(X, ℝ) :=
    ⟨fun t ↦ (max (c t) (ε n))⁻¹, (c.continuous.max continuous_const).inv₀
      (fun t ↦ ((he n).trans_le (le_max_right (c t) (ε n))).ne')⟩
  have hlim : ∀ᵐ t ∂Φ.spectralMeasure x, Tendsto (fun n ↦ u n t) atTop (𝓝 ((c t)⁻¹)) := by
    filter_upwards [hc] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ht)] with n hn
    change (c t)⁻¹ = (max (c t) (ε n))⁻¹
    rw [max_eq_left hn.le]
  have hbd (n : ℕ) : ∀ᵐ t ∂Φ.spectralMeasure x, ‖u n t‖ ≤ (c t)⁻¹ := by
    filter_upwards [hc] with t ht
    change ‖(max (c t) (ε n))⁻¹‖ ≤ (c t)⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_anti₀ ht (le_max_left _ _)
  have hC := Φ.cauchySeq_apply_continuous_of_dominated x u (fun t ↦ (c t)⁻¹) hI hbd hlim
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨y, ?_⟩
  have hy' : Tendsto (fun n ↦ Φ (c * u n) x) atTop (𝓝 (Φ c y)) := by
    simpa only [map_mul, mul_apply_eq_comp, Function.comp_def] using
      ((Φ c).continuous.tendsto y).comp hy
  have hx' : Tendsto (fun n ↦ Φ (c * u n) x) atTop (𝓝 (Φ 1 x)) := by
    apply Φ.tendsto_apply_continuous_of_dominated x _ 1 1
    · intro n
      filter_upwards [hc] with t ht
      have hden : 0 < max (c t) (ε n) := (he n).trans_le (le_max_right _ _)
      have hle : c t / max (c t) (ε n) ≤ 1 :=
        (div_le_iff₀ hden).2 (by simp)
      change ‖c t * (max (c t) (ε n))⁻¹ - 1‖ ≤ 1
      rw [← div_eq_mul_inv, Real.norm_eq_abs, abs_le]
      have hnonneg : 0 ≤ c t / max (c t) (ε n) := div_nonneg ht.le hden.le
      constructor <;> linarith
    · filter_upwards [hc, hlim] with t ht hp
      simpa only [ContinuousMap.mul_apply, ContinuousMap.one_apply, mul_inv_cancel₀ ht.ne'] using
        hp.const_mul (c t)
  change Φ c y = x
  simpa only [map_one, one_apply_eq_self] using tendsto_nhds_unique hy' hx'

end StarAlgHom
