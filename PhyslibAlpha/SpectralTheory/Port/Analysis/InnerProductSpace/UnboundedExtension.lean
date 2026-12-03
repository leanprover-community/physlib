/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.BorelOperator
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The unbounded Borel functional calculus of a representation of `C(X)`

Truncations of real Borel symbols converge strongly on the square-integrability
domain of each vector. The real and imaginary extensions define the complex
multiplier and give its quadratic form.

## References

* [W. Rudin, *Functional Analysis*, 13.24][rudin1991functional]
* [N. Bourbaki, *Théories spectrales*, IV §5 Prop. 3–4][bourbaki2023spectral]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/UnboundedExtension.lean`, with the author's permission.
-/

@[expose] public section

open Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal LinearPMap

namespace StarAlgHom

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H))

/-- `μ_{x+y} ≤ 2 μ_x + 2 μ_y`. -/
theorem spectralMeasure_add_le (x y : H) :
    spectralMeasure Φ (x + y) ≤ 2 • spectralMeasure Φ x + 2 • spectralMeasure Φ y := by
  rw [Measure.le_iff]
  intro s hs
  rw [add_apply, smul_apply, smul_apply, ← ofReal_measureReal,
    ← ofReal_measureReal (μ := spectralMeasure Φ x),
    ← ofReal_measureReal (μ := spectralMeasure Φ y),
    real_spectralMeasure_eq_norm_sq Φ hs, real_spectralMeasure_eq_norm_sq Φ hs,
    real_spectralMeasure_eq_norm_sq Φ hs, map_add]
  have h := norm_add_le (borelExtension Φ (s.indicator 1) x) (borelExtension Φ (s.indicator 1) y)
  have h2 : ‖borelExtension Φ (s.indicator 1) x + borelExtension Φ (s.indicator 1) y‖ ^ 2
      ≤ 2 * ‖borelExtension Φ (s.indicator 1) x‖ ^ 2
        + 2 * ‖borelExtension Φ (s.indicator 1) y‖ ^ 2 := by
    nlinarith [norm_nonneg (borelExtension Φ (s.indicator 1) x),
      norm_nonneg (borelExtension Φ (s.indicator 1) y),
      norm_nonneg (borelExtension Φ (s.indicator 1) x + borelExtension Φ (s.indicator 1) y),
      sq_nonneg (‖borelExtension Φ (s.indicator 1) x‖ - ‖borelExtension Φ (s.indicator 1) y‖)]
  calc ENNReal.ofReal
        (‖borelExtension Φ (s.indicator 1) x + borelExtension Φ (s.indicator 1) y‖ ^ 2)
      ≤ ENNReal.ofReal (2 * ‖borelExtension Φ (s.indicator 1) x‖ ^ 2
        + 2 * ‖borelExtension Φ (s.indicator 1) y‖ ^ 2) := ENNReal.ofReal_le_ofReal h2
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num)]
        simp [nsmul_eq_mul]

/-- `μ_{c x} = ‖c‖² μ_x`. -/
theorem spectralMeasure_smul (c : ℂ) (x : H) :
    spectralMeasure Φ (c • x) = ENNReal.ofReal (‖c‖ ^ 2) • spectralMeasure Φ x := by
  ext s hs
  rw [smul_apply, ← ofReal_measureReal, ← ofReal_measureReal (μ := spectralMeasure Φ x),
    real_spectralMeasure_eq_norm_sq Φ hs, real_spectralMeasure_eq_norm_sq Φ hs, map_smul,
    norm_smul, mul_pow, ENNReal.ofReal_mul (by positivity)]
  rfl

/-! ## Truncations -/

/-- The truncation `f · 1_{|f| ≤ n}` of a function. -/
noncomputable def truncation (f : X → ℝ) (n : ℕ) : X → ℝ := fun t => if |f t| ≤ n then f t else 0

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem measurable_truncation {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (truncation f n) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const) hf
    measurable_const

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem abs_truncation_le (f : X → ℝ) (n : ℕ) (t : X) : |truncation f n t| ≤ n := by
  unfold truncation
  split_ifs with h
  · exact h
  · simp

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem tendsto_truncation (f : X → ℝ) (t : X) :
    Tendsto (fun n => truncation f n t) atTop (𝓝 (f t)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f t|⌉₊) fun n hn => ?_
  unfold truncation
  rw [ite_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))]

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The tail estimate: for `m ≤ n`, `(f_n - f_m)² ≤ f² · 1_{|f| > m}`. -/
theorem sq_truncation_sub_le (f : X → ℝ) {m n : ℕ} (hmn : m ≤ n) (t : X) :
    (truncation f n t - truncation f m t) ^ 2 ≤ if (m : ℝ) < |f t| then f t ^ 2 else 0 := by
  unfold truncation
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  by_cases hm : |f t| ≤ m
  · rw [ite_eq_left (hm.trans hmn'), ite_eq_left hm, ite_eq_right (not_lt.mpr hm), sub_self]
    simp
  · rw [ite_eq_right hm, ite_eq_left (not_le.mp hm), sub_zero]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; positivity

/-! ## The domain -/

open Classical in
/-- The domain of the unbounded extension of `Φ` at `f`: the vectors with `∫ f² dμ_x < ∞`
(and `⊥` for a non-measurable `f`, where the extension is the zero operator). -/
noncomputable def unboundedDomain (f : X → ℝ) : Submodule ℂ H :=
  if Measurable f then
    { carrier := {x | ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂spectralMeasure Φ x < ⊤}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        calc ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂spectralMeasure Φ (x + y)
            ≤ ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂(2 • spectralMeasure Φ x + 2 • spectralMeasure Φ y) :=
              lintegral_mono' (spectralMeasure_add_le Φ x y) le_rfl
          _ = 2 * ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂spectralMeasure Φ x
              + 2 * ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂spectralMeasure Φ y := by
              rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
              simp [nsmul_eq_mul]
          _ < ⊤ := ENNReal.add_lt_top.mpr
              ⟨ENNReal.mul_lt_top (by simp) hx, ENNReal.mul_lt_top (by simp) hy⟩
      zero_mem' := by simp [spectralMeasure_zero]
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [spectralMeasure_smul, lintegral_smul_measure, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx }
  else ⊥

theorem mem_unboundedDomain_iff {f : X → ℝ} (hf : Measurable f) {x : H} :
    x ∈ unboundedDomain Φ f ↔ ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂spectralMeasure Φ x < ⊤ := by
  unfold unboundedDomain
  rw [ite_eq_left hf]
  rfl

theorem integrable_sq_of_mem_unboundedDomain {f : X → ℝ} (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) : Integrable (fun t => f t ^ 2) (spectralMeasure Φ x) :=
  ⟨(hf.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
      ((mem_unboundedDomain_iff Φ hf).mp hx)⟩

/-- The tail integrals `∫ f² · 1_{|f| > m} dμ_x` tend to `0` on the domain. -/
theorem tendsto_integral_tail {f : X → ℝ} (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) :
    Tendsto (fun m : ℕ => ∫ t, (if (m : ℝ) < |f t| then f t ^ 2 else 0) ∂spectralMeasure Φ x)
      atTop (𝓝 0) := by
  have hint := integrable_sq_of_mem_unboundedDomain Φ hf hx
  have := tendsto_integral_of_dominated_convergence (μ := spectralMeasure Φ x)
    (F := fun (m : ℕ) t => if (m : ℝ) < |f t| then f t ^ 2 else 0) (f := fun _ => (0 : ℝ))
    (fun t => f t ^ 2)
    (fun m => (Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hf)) (hf.pow_const 2) measurable_const).aestronglyMeasurable)
    hint
    (fun m => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · simpa using this
  · rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
    · simpa using sq_nonneg (f t)
  · refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f t|⌉₊) fun m hm => ?_
    rw [ite_eq_right]
    exact not_lt.mpr ((Nat.le_ceil _).trans (by exact_mod_cast hm))

/-- The Cauchy estimate: on the domain, the truncation operators form a Cauchy sequence. -/
theorem cauchySeq_borelExtension_truncation {f : X → ℝ} (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) :
    CauchySeq (fun n => borelExtension Φ (truncation f n) x) := by
  have hint := integrable_sq_of_mem_unboundedDomain Φ hf hx
  have hest : ∀ m n, m ≤ n →
      ‖borelExtension Φ (truncation f n) x - borelExtension Φ (truncation f m) x‖ ^ 2
        ≤ ∫ t, (if (m : ℝ) < |f t| then f t ^ 2 else 0) ∂spectralMeasure Φ x := by
    intro m n hmn
    have hmeas : Measurable (truncation f n - truncation f m) :=
      (measurable_truncation hf n).sub (measurable_truncation hf m)
    rw [← _root_.sub_apply, ← borelExtension_sub Φ (measurable_truncation hf n)
      ⟨n, abs_truncation_le f n⟩ (measurable_truncation hf m) ⟨m, abs_truncation_le f m⟩,
      norm_sq_borelExtension_apply Φ hmeas (c := n + m) (fun t => by
        rw [Pi.sub_apply]
        exact (abs_sub _ _).trans (add_le_add (abs_truncation_le f n t) (abs_truncation_le f m t)))]
    refine integral_mono (integrable_spectralMeasure_of_bound Φ (hmeas.pow_const 2)
      (c := (n + m) ^ 2) (fun t => by
        rw [abs_pow, Pi.sub_apply]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (abs_truncation_le f n t) (abs_truncation_le f m t))) 2)
      x)
      (hint.mono' (Measurable.ite (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp hf)) (hf.pow_const 2) measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs]
          split_ifs
          · rw [abs_of_nonneg (sq_nonneg _)]
          · simpa using sq_nonneg (f t)))
      fun t => sq_truncation_sub_le f hmn t
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_integral_tail Φ hf hx)) (ε ^ 2)
    (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h2 := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at h2
  have h3 : ‖borelExtension Φ (truncation f n) x - borelExtension Φ (truncation f N) x‖ ^ 2
      < ε ^ 2 := lt_of_le_of_lt ((hest N n hn).trans (le_abs_self _)) h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h3

/-- On the domain, the truncation operators converge. -/
theorem tendsto_borelExtension_truncation_limUnder {f : X → ℝ} (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) :
    Tendsto (fun n => borelExtension Φ (truncation f n) x) atTop
      (𝓝 (limUnder atTop fun n => borelExtension Φ (truncation f n) x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_borelExtension_truncation Φ hf hx))

theorem unboundedDomain_of_not_measurable {f : X → ℝ} (hf : ¬ Measurable f) :
    unboundedDomain Φ f = ⊥ := by
  unfold unboundedDomain
  rw [ite_eq_right hf]

/-! ## The unbounded extension -/

/-- The unbounded extension of `Φ` at a Borel function `f`: the (unbounded) operator with
domain `{x | ∫ f² dμ_x < ∞}` sending `x` to the limit of `Φ~(f · 1_{|f| ≤ n}) x`.  For a
non-measurable `f` it is the zero operator on the zero domain. -/
noncomputable def unboundedExtension (f : X → ℝ) : H →ₗ.[ℂ] H where
  domain := unboundedDomain Φ f
  toFun :=
    { toFun := fun x => limUnder atTop fun n => borelExtension Φ (truncation f n) (x : H)
      map_add' := by
        intro x y
        by_cases hf : Measurable f
        · have hxy : Tendsto (fun n => borelExtension Φ (truncation f n)
              ((x + y : unboundedDomain Φ f) : H)) atTop
              (𝓝 ((limUnder atTop fun n => borelExtension Φ (truncation f n) (x : H))
                + limUnder atTop fun n => borelExtension Φ (truncation f n) (y : H))) := by
            simp only [Submodule.coe_add, map_add]
            exact (tendsto_borelExtension_truncation_limUnder Φ hf x.2).add
              (tendsto_borelExtension_truncation_limUnder Φ hf y.2)
          exact hxy.limUnder_eq
        · have h0 : ∀ z : unboundedDomain Φ f, (z : H) = 0 := fun z =>
            (Submodule.eq_bot_iff _).mp (unboundedDomain_of_not_measurable Φ hf) z z.2
          have hlim : limUnder atTop (fun _ : ℕ => (0 : H)) = 0 :=
            (tendsto_const_nhds (x := (0 : H))).limUnder_eq
          simp only [h0, map_zero, hlim, add_zero]
      map_smul' := by
        intro c x
        by_cases hf : Measurable f
        · have hcx : Tendsto (fun n => borelExtension Φ (truncation f n)
              ((c • x : unboundedDomain Φ f) : H)) atTop
              (𝓝 (c • limUnder atTop fun n => borelExtension Φ (truncation f n) (x : H))) := by
            simp only [Submodule.coe_smul, map_smul]
            exact (tendsto_borelExtension_truncation_limUnder Φ hf x.2).const_smul c
          exact hcx.limUnder_eq
        · have h0 : ∀ z : unboundedDomain Φ f, (z : H) = 0 := fun z =>
            (Submodule.eq_bot_iff _).mp (unboundedDomain_of_not_measurable Φ hf) z z.2
          have hlim : limUnder atTop (fun _ : ℕ => (0 : H)) = 0 :=
            (tendsto_const_nhds (x := (0 : H))).limUnder_eq
          simp only [h0, map_zero, hlim, smul_zero, RingHom.id_apply] }

theorem unboundedExtension_apply (f : X → ℝ) (x : (unboundedExtension Φ f).domain) :
    unboundedExtension Φ f x = limUnder atTop fun n => borelExtension Φ (truncation f n) (x : H) :=
  rfl

/-- The truncation operators converge to the unbounded extension on its domain. -/
theorem tendsto_borelExtension_truncation {f : X → ℝ} (hf : Measurable f)
    (x : (unboundedExtension Φ f).domain) :
    Tendsto (fun n => borelExtension Φ (truncation f n) (x : H)) atTop
      (𝓝 (unboundedExtension Φ f x)) :=
  tendsto_borelExtension_truncation_limUnder Φ hf x.2

/-! ## Strong continuity and the quadratic form -/

/-- Strong continuity of the Borel extension under dominated pointwise convergence:
`Φ~(g n) x → Φ~(g₀) x` in norm. -/
theorem tendsto_borelExtension_apply {g : ℕ → X → ℝ} {g₀ : X → ℝ} {c : ℝ}
    (hgm : ∀ n, Measurable (g n)) (hc : ∀ n t, |g n t| ≤ c)
    (hlim : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (g₀ t))) (x : H) :
    Tendsto (fun n => borelExtension Φ (g n) x) atTop (𝓝 (borelExtension Φ g₀ x)) := by
  have hg₀m : Measurable g₀ := measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.mpr hlim)
  have hg₀c : ∀ t, |g₀ t| ≤ c := fun t =>
    le_of_tendsto ((hlim t).abs) (Eventually.of_forall fun n => hc n t)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ n, ‖borelExtension Φ (g n) x - borelExtension Φ g₀ x‖
      = Real.sqrt (∫ t, (g n t - g₀ t) ^ 2 ∂spectralMeasure Φ x) := by
    intro n
    have hmeas : Measurable (g n - g₀) := (hgm n).sub hg₀m
    rw [← _root_.sub_apply, ← borelExtension_sub Φ (hgm n) ⟨c, hc n⟩ hg₀m ⟨c, hg₀c⟩,
      ← Real.sqrt_sq (norm_nonneg _),
      norm_sq_borelExtension_apply Φ hmeas (c := c + c) (fun t => by
        rw [Pi.sub_apply]
        exact (abs_sub _ _).trans (add_le_add (hc n t) (hg₀c t)))]
    rfl
  simp_rw [hsq]
  have h0 : Tendsto (fun n => ∫ t, (g n t - g₀ t) ^ 2 ∂spectralMeasure Φ x) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := spectralMeasure Φ x)
      (F := fun n t => (g n t - g₀ t) ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (c + c) ^ 2)
      (fun n => (((hgm n).sub hg₀m).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hc n t) (hg₀c t))) 2)
      (Eventually.of_forall fun t => by
        have := ((hlim t).sub (tendsto_const_nhds (x := g₀ t))).pow 2
        simpa using this)
    simpa using this
  have h := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h
  exact h

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem abs_truncation_le_abs (f : X → ℝ) (n : ℕ) (t : X) : |truncation f n t| ≤ |f t| := by
  unfold truncation
  split_ifs
  · exact le_rfl
  · simp

/-- On the domain, `f` itself is integrable: `|f| ≤ 1 + f²`. -/
theorem integrable_of_mem_unboundedDomain {f : X → ℝ} (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) : Integrable f (spectralMeasure Φ x) :=
  ((integrable_const (1 : ℝ)).add (integrable_sq_of_mem_unboundedDomain Φ hf hx)).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|f t| - 1), abs_nonneg (f t), sq_abs (f t)])

/-- The quadratic form of the unbounded extension: `⟪Ψ(f) x, x⟫ = ∫ f dμ_x` on the domain. -/
theorem inner_unboundedExtension_apply_self {f : X → ℝ} (hf : Measurable f)
    (x : (unboundedExtension Φ f).domain) :
    inner ℂ (unboundedExtension Φ f x) (x : H)
      = ((∫ t, f t ∂spectralMeasure Φ (x : H) : ℝ) : ℂ) := by
  have h1 : Tendsto (fun n => inner ℂ (borelExtension Φ (truncation f n) (x : H)) (x : H)) atTop
      (𝓝 (inner ℂ (unboundedExtension Φ f x) (x : H))) :=
    (tendsto_borelExtension_truncation Φ hf x).inner tendsto_const_nhds
  have h2 : Tendsto (fun n => inner ℂ (borelExtension Φ (truncation f n) (x : H)) (x : H)) atTop
      (𝓝 ((∫ t, f t ∂spectralMeasure Φ (x : H) : ℝ) : ℂ)) := by
    simp_rw [fun n => inner_borelExtension_apply_self Φ (measurable_truncation hf n)
      ⟨n, abs_truncation_le f n⟩ (x : H)]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    refine tendsto_integral_of_dominated_convergence (fun t => |f t|)
      (fun n => (measurable_truncation hf n).aestronglyMeasurable)
      (integrable_of_mem_unboundedDomain Φ hf x.2).abs
      (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]; exact abs_truncation_le_abs f n t)
      (Eventually.of_forall fun t => tendsto_truncation f t)
  exact tendsto_nhds_unique h1 h2

/-! ## The bounded transform of the unbounded extension -/

section Transform

variable {f : X → ℝ}

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem sqrt_one_add_sq_pos (f : X → ℝ) (t : X) : 0 < Real.sqrt (1 + f t ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem measurable_inv_sqrt_one_add_sq (hf : Measurable f) :
    Measurable fun t => 1 / Real.sqrt (1 + f t ^ 2) :=
  (measurable_const.add (hf.pow_const 2)).sqrt.const_div 1

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem abs_inv_sqrt_one_add_sq_le (f : X → ℝ) (t : X) : |1 / Real.sqrt (1 + f t ^ 2)| ≤ 1 := by
  rw [abs_of_pos (by positivity), div_le_one (sqrt_one_add_sq_pos f t)]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (f t)])

/-- `C y ∈ D_f`: the range of `C = Φ~((1+f²)^{-1/2})` lies in the domain. -/
theorem borelExtension_inv_sqrt_mem_unboundedDomain (hf : Measurable f) (y : H) :
    borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) y ∈ unboundedDomain Φ f := by
  have hc := measurable_inv_sqrt_one_add_sq hf
  rw [mem_unboundedDomain_iff Φ hf,
    spectralMeasure_borelExtension_apply Φ hc (abs_inv_sqrt_one_add_sq_le f),
    lintegral_withDensity_eq_lintegral_mul _ (hc.pow_const 2).ennreal_ofReal
      (hf.pow_const 2).ennreal_ofReal]
  calc ∫⁻ t, ((fun t => ENNReal.ofReal ((1 / Real.sqrt (1 + f t ^ 2)) ^ 2))
        * fun t => ENNReal.ofReal (f t ^ 2)) t ∂spectralMeasure Φ y
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂spectralMeasure Φ y := by
        refine lintegral_mono fun t => ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_one.mpr ?_
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div, inv_mul_eq_div,
          div_le_one (by positivity)]
        linarith
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.one_lt_top (measure_lt_top _ _)

/-- `D_f ⊆ range C`: every `x ∈ D_f` is `C (Ψ(√(1+f²)) x)`. -/
theorem exists_borelExtension_inv_sqrt_eq (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) :
    ∃ y, borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) y = x := by
  have hc := measurable_inv_sqrt_one_add_sq hf
  set h : X → ℝ := fun t => Real.sqrt (1 + f t ^ 2) with hh
  have hhm : Measurable h := (measurable_const.add (hf.pow_const 2)).sqrt
  have hxh : x ∈ unboundedDomain Φ h := by
    rw [mem_unboundedDomain_iff Φ hhm]
    have : (fun t => ENNReal.ofReal (h t ^ 2)) = fun t => 1 + ENNReal.ofReal (f t ^ 2) := by
      funext t
      rw [hh, Real.sq_sqrt (by positivity), ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ENNReal.ofReal_one]
    rw [this, lintegral_add_left measurable_const, lintegral_const]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.one_lt_top (measure_lt_top _ _),
      (mem_unboundedDomain_iff Φ hf).mp hx⟩
  refine ⟨unboundedExtension Φ h ⟨x, hxh⟩, ?_⟩
  have h1 : Tendsto (fun n => borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
      (borelExtension Φ (truncation h n) x)) atTop
      (𝓝 (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
        (unboundedExtension Φ h ⟨x, hxh⟩))) :=
    ((borelExtension Φ _).continuous.tendsto _).comp
      (tendsto_borelExtension_truncation Φ hhm ⟨x, hxh⟩)
  have hkey : ∀ n, borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
      (borelExtension Φ (truncation h n) x)
      = borelExtension Φ (fun t => if |h t| ≤ (n : ℝ) then (1 : ℝ) else 0) x := by
    intro n
    change (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
      * borelExtension Φ (truncation h n)) x = _
    rw [← borelExtension_mul Φ hc ⟨1, abs_inv_sqrt_one_add_sq_le f⟩ (measurable_truncation hhm n)
      ⟨n, abs_truncation_le h n⟩]
    congr 2
    funext t
    simp only [Pi.mul_apply, truncation, hh]
    split_ifs
    · rw [one_div_mul_cancel (ne_of_gt (sqrt_one_add_sq_pos f t))]
    · rw [mul_zero]
  have h2 : Tendsto (fun n : ℕ =>
      borelExtension Φ (fun t => if |h t| ≤ (n : ℝ) then (1 : ℝ) else 0) x)
      atTop (𝓝 (borelExtension Φ (fun _ => (1 : ℝ)) x)) := by
    refine tendsto_borelExtension_apply Φ (c := 1)
      (g := fun (n : ℕ) t => if |h t| ≤ (n : ℝ) then (1 : ℝ) else 0) (g₀ := fun _ => 1)
      (fun n => Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hhm)
        measurable_const) measurable_const measurable_const) (fun n t => ?_) (fun t => ?_) x
    · split_ifs <;> simp
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈|h t|⌉₊) fun n hn => ?_
      rw [ite_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))]
  simp_rw [hkey] at h1
  rw [borelExtension_one, one_apply_eq_self] at h2
  exact tendsto_nhds_unique h1 h2

/-- `range C = D_f`. -/
theorem range_borelExtension_inv_sqrt (hf : Measurable f) :
    LinearMap.range (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) : H →ₗ[ℂ] H)
      = unboundedDomain Φ f := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact borelExtension_inv_sqrt_mem_unboundedDomain Φ hf y
  · intro hx
    obtain ⟨y, hy⟩ := exists_borelExtension_inv_sqrt_eq Φ hf hx
    exact ⟨y, hy⟩

end Transform

/-! ## Bounds on the quadratic form control the integral -/

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem truncation_nonneg {k : X → ℝ} (hk : ∀ t, 0 ≤ k t) (n : ℕ) (t : X) :
    0 ≤ truncation k n t := by
  unfold truncation; split_ifs <;> [exact hk t; exact le_rfl]

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem truncation_le {k : X → ℝ} (hk : ∀ t, 0 ≤ k t) (n : ℕ) (t : X) :
    truncation k n t ≤ k t := by
  unfold truncation; split_ifs <;> [exact le_rfl; exact hk t]

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem truncation_mono {k : X → ℝ} (hk : ∀ t, 0 ≤ k t) :
    Monotone fun n : ℕ => truncation k n := by
  intro m n hmn t
  change (if |k t| ≤ (m : ℝ) then k t else 0) ≤ (if |k t| ≤ (n : ℝ) then k t else 0)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (by exact_mod_cast hmn)) h2
  · exact hk t
  · exact le_rfl

/-- A bound on the quadratic form controls the integral: if `|⟪x, z⟫| ≤ M ‖Φ~(g) z‖` for
all `z` and `k ≥ 0` with `g k ≤ 1`, then `∫ k² dμ_x ≤ M²`.  Truncate `k`: for each `n`,
`|⟪Φ~(kₙ) x, z⟫| = |⟪x, Φ~(kₙ) z⟫| ≤ M ‖Φ~(g kₙ) z‖ ≤ M ‖z‖`, so `‖Φ~(kₙ) x‖ ≤ M`, i.e.
`∫ kₙ² dμ_x ≤ M²`; monotone convergence. -/
theorem lintegral_sq_le_of_norm_inner_le {g k : X → ℝ} (hg : Measurable g)
    (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1) (hk : Measurable k) (hk0 : ∀ t, 0 ≤ k t)
    (hgk : ∀ t, g t * k t ≤ 1) {x : H} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ z, ‖inner ℂ x z‖ ≤ M * ‖borelExtension Φ g z‖) :
    ∫⁻ t, ENNReal.ofReal (k t ^ 2) ∂spectralMeasure Φ x ≤ ENNReal.ofReal (M ^ 2) := by
  have hgc : ∃ c, ∀ t, |g t| ≤ c := ⟨1, fun t => by rw [abs_of_nonneg (hg0 t)]; exact hg1 t⟩
  -- the truncations
  have hkn : ∀ n, ‖borelExtension Φ (truncation k n) x‖ ≤ M := by
    intro n
    have hsym : ∀ a b, inner ℂ (borelExtension Φ (truncation k n) a) b
        = inner ℂ a (borelExtension Φ (truncation k n) b) :=
      isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_borelExtension Φ _)
    have hmul : Measurable (g * truncation k n) := hg.mul (measurable_truncation hk n)
    have hbd : ∀ z, ‖inner ℂ (borelExtension Φ (truncation k n) x) z‖ ≤ M * ‖z‖ := by
      intro z
      rw [hsym]
      refine (hx _).trans (mul_le_mul_of_nonneg_left ?_ hM)
      change ‖(borelExtension Φ g * borelExtension Φ (truncation k n)) z‖ ≤ ‖z‖
      rw [← borelExtension_mul Φ hg hgc (measurable_truncation hk n) ⟨n, abs_truncation_le k n⟩]
      have hsq := norm_sq_borelExtension_apply Φ hmul (c := 1) (fun t => by
        rw [Pi.mul_apply, abs_of_nonneg (mul_nonneg (hg0 t) (truncation_nonneg hk0 n t))]
        exact (mul_le_mul_of_nonneg_left (truncation_le hk0 n t) (hg0 t)).trans (hgk t)) z
      have hle : ∫ t, (g * truncation k n) t ^ 2 ∂spectralMeasure Φ z
          ≤ ∫ _, (1 : ℝ) ∂spectralMeasure Φ z := by
        refine integral_mono (integrable_spectralMeasure_of_bound Φ (hmul.pow_const 2) (c := 1)
          (fun t => by
            rw [abs_of_nonneg (sq_nonneg _), Pi.mul_apply]
            exact pow_le_one₀ (mul_nonneg (hg0 t) (truncation_nonneg hk0 n t))
              ((mul_le_mul_of_nonneg_left (truncation_le hk0 n t) (hg0 t)).trans (hgk t))) z)
          (integrable_const _) fun t => by
            simp only [Pi.mul_apply]
            exact pow_le_one₀ (mul_nonneg (hg0 t) (truncation_nonneg hk0 n t))
              ((mul_le_mul_of_nonneg_left (truncation_le hk0 n t) (hg0 t)).trans (hgk t))
      rw [integral_const, smul_eq_mul, mul_one, real_spectralMeasure_univ] at hle
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
        (hsq.trans_le hle)
    rcases eq_or_ne ‖borelExtension Φ (truncation k n) x‖ 0 with h0 | h0
    · rw [h0]; exact hM
    have h1 := hbd (borelExtension Φ (truncation k n) x)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h1
    exact le_of_mul_le_mul_right h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hint_n : ∀ n, ∫ t, truncation k n t ^ 2 ∂spectralMeasure Φ x ≤ M ^ 2 := fun n => by
    rw [← norm_sq_borelExtension_apply Φ (measurable_truncation hk n) (abs_truncation_le k n)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hkn n) 2
  have hmono : Monotone (fun n t => ENNReal.ofReal (truncation k n t ^ 2)) :=
    fun m n hmn t => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (truncation_nonneg hk0 m t) (truncation_mono hk0 hmn t) 2)
  have hlim : ∀ t, (⨆ n, ENNReal.ofReal (truncation k n t ^ 2)) = ENNReal.ofReal (k t ^ 2) := by
    intro t
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (truncation_nonneg hk0 n t) (truncation_le hk0 n t) 2)) ?_
    refine le_iSup_of_le ⌈|k t|⌉₊ ?_
    have : truncation k ⌈|k t|⌉₊ t = k t := by
      unfold truncation
      rw [ite_eq_left (Nat.le_ceil _)]
    rw [this]
  calc ∫⁻ t, ENNReal.ofReal (k t ^ 2) ∂spectralMeasure Φ x
      = ∫⁻ t, ⨆ n, ENNReal.ofReal (truncation k n t ^ 2) ∂spectralMeasure Φ x := by
        simp_rw [hlim]
    _ = ⨆ n, ∫⁻ t, ENNReal.ofReal (truncation k n t ^ 2) ∂spectralMeasure Φ x :=
        lintegral_iSup (fun n => ((measurable_truncation hk n).pow_const 2).ennreal_ofReal) hmono
    _ ≤ ENNReal.ofReal (M ^ 2) := by
        refine iSup_le fun n => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_spectralMeasure_of_bound Φ
          ((measurable_truncation hk n).pow_const 2) (c := (n : ℝ) ^ 2) (fun t => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_le k n t) 2) x)
          (Eventually.of_forall fun t => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hint_n n)

/-! ## The unbounded extension on the range of a bounded Borel operator -/

/-- The unbounded extension on the range of a bounded Borel operator: if `Φ~(c) y ∈ D_f`
and `f c` is bounded, then `Ψ(f) (Φ~(c) y) = Φ~(f c) y`.  The truncations give
`Φ~(fₙ)(Φ~(c) y) = Φ~(fₙ c) y → Φ~(f c) y` strongly. -/
theorem unboundedExtension_apply_borelExtension {f c : X → ℝ} (hf : Measurable f)
    (hc : Measurable c) (hcb : ∃ k, ∀ t, |c t| ≤ k) {k : ℝ} (hfc : ∀ t, |f t * c t| ≤ k) (y : H)
    (hmem : borelExtension Φ c y ∈ unboundedDomain Φ f) :
    unboundedExtension Φ f ⟨_, hmem⟩ = borelExtension Φ (f * c) y := by
  rw [unboundedExtension_apply]
  refine Tendsto.limUnder_eq ?_
  have hkey : ∀ n, borelExtension Φ (truncation f n) (borelExtension Φ c y)
      = borelExtension Φ (truncation f n * c) y := by
    intro n
    change (borelExtension Φ (truncation f n) * borelExtension Φ c) y = _
    rw [← borelExtension_mul Φ (measurable_truncation hf n) ⟨n, abs_truncation_le f n⟩ hc hcb]
  simp_rw [hkey]
  refine tendsto_borelExtension_apply Φ (c := k) (fun n => (measurable_truncation hf n).mul hc)
    (fun n t => ?_) (fun t => (tendsto_truncation f t).mul_const _) y
  rw [Pi.mul_apply, abs_mul]
  calc |truncation f n t| * |c t| ≤ |f t| * |c t| :=
        mul_le_mul_of_nonneg_right (abs_truncation_le_abs f n t) (abs_nonneg _)
    _ = |f t * c t| := (abs_mul _ _).symm
    _ ≤ k := hfc t

/-! ## The complex unbounded extension -/

/-- The complex unbounded extension `Ψ(f) = Ψ(re f) + i Ψ(im f)` of a Borel `f : X → ℂ`,
with domain `{x | ∫ ‖f‖² dμ_x < ∞}`. -/
noncomputable def complexExtension (f : X → ℂ) : H →ₗ.[ℂ] H :=
  unboundedExtension Φ (fun t => (f t).re)
    + (Complex.I : ℂ) • unboundedExtension Φ (fun t => (f t).im)

theorem complexExtension_domain (f : X → ℂ) :
    (complexExtension Φ f).domain
      = unboundedDomain Φ (fun t => (f t).re) ⊓ unboundedDomain Φ (fun t => (f t).im) := rfl

theorem mem_complexExtension_domain_iff {f : X → ℂ} (hf : Measurable f) {x : H} :
    x ∈ (complexExtension Φ f).domain
      ↔ ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂spectralMeasure Φ x < ⊤ := by
  have hre : Measurable fun t => (f t).re := Complex.measurable_re.comp hf
  have him : Measurable fun t => (f t).im := Complex.measurable_im.comp hf
  rw [complexExtension_domain, Submodule.mem_inf, mem_unboundedDomain_iff Φ hre,
    mem_unboundedDomain_iff Φ him]
  have : (fun t => ENNReal.ofReal (‖f t‖ ^ 2))
      = fun t => ENNReal.ofReal ((f t).re ^ 2) + ENNReal.ofReal ((f t).im ^ 2) := by
    funext t
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  rw [this, lintegral_add_left (hre.pow_const 2).ennreal_ofReal, ENNReal.add_lt_top]

theorem mem_unboundedDomain_re {f : X → ℂ} {x : H} (hx : x ∈ (complexExtension Φ f).domain) :
    x ∈ unboundedDomain Φ (fun t => (f t).re) :=
  hx.1

theorem mem_unboundedDomain_im {f : X → ℂ} {x : H} (hx : x ∈ (complexExtension Φ f).domain) :
    x ∈ unboundedDomain Φ (fun t => (f t).im) :=
  hx.2

theorem complexExtension_apply (f : X → ℂ) (x : (complexExtension Φ f).domain) :
    complexExtension Φ f x
      = unboundedExtension Φ (fun t => (f t).re) ⟨x, mem_unboundedDomain_re Φ x.2⟩
        + Complex.I • unboundedExtension Φ (fun t => (f t).im) ⟨x, mem_unboundedDomain_im Φ x.2⟩ :=
  rfl

/-! ## The quadratic form of the complex extension -/

/-- `⟪x, Ψ(f) x⟫ = ∫ f dμ_x` for complex `f` (the inner
product is linear in its second argument). -/
theorem inner_self_complexExtension_apply {f : X → ℂ} (hf : Measurable f)
    (x : (complexExtension Φ f).domain) :
    inner ℂ (x : H) (complexExtension Φ f x) = ∫ t, f t ∂spectralMeasure Φ (x : H) := by
  have hre : Measurable fun t => (f t).re := Complex.measurable_re.comp hf
  have him : Measurable fun t => (f t).im := Complex.measurable_im.comp hf
  have h1 : (x : H) ∈ unboundedDomain Φ (fun t => (f t).re) := x.2.1
  have h2 : (x : H) ∈ unboundedDomain Φ (fun t => (f t).im) := x.2.2
  have hint : Integrable f (spectralMeasure Φ x) :=
    ((integrable_of_mem_unboundedDomain Φ hre h1).abs.add
      (integrable_of_mem_unboundedDomain Φ him h2).abs).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Pi.add_apply]; exact Complex.norm_le_abs_re_add_abs_im _)
  rw [complexExtension_apply]
  change inner ℂ (x : H) (unboundedExtension Φ (fun t => (f t).re) ⟨x, h1⟩
    + Complex.I • unboundedExtension Φ (fun t => (f t).im) ⟨x, h2⟩) = _
  rw [inner_add_right, inner_smul_right, ← inner_conj_symm (x : H),
    inner_unboundedExtension_apply_self Φ hre, ← inner_conj_symm (x : H),
    inner_unboundedExtension_apply_self Φ him, Complex.conj_ofReal, Complex.conj_ofReal,
    ← integral_re_add_im hint]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex]
  rw [mul_comm]
  rfl

end StarAlgHom
