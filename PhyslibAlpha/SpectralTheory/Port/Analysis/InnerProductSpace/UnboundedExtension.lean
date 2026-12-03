/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.BorelOperator
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.TransformPair
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The unbounded Borel functional calculus of a representation of `C(X)`

For a unital ⋆-representation `Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H)` on a compact metric space with
scalar spectral measures `μ_x` and bounded Borel calculus `Φ~` and a Borel `f : X → ℝ`, the
unbounded extension `Ψ(f) = Φ.unboundedExtension f : H →ₗ.[ℂ] H` has domain
`D_f = {x | ∫ f² dμ_x < ∞}` and is the strong limit of the truncations `Φ~(f 1_{|f| ≤ n})`
([Rudin, *Functional Analysis*, 13.24][rudin1991functional];
[Bourbaki, *Théories spectrales*, IV §5 Prop. 3][bourbaki2023spectral]).  For complex
`f`, `Ψ(f) = Ψ(re f) + i Ψ(im f)` (`complexExtension`).  The definitions are total: a
non-measurable `f` gets domain `⊥`.

## Implementation notes

Adjoints and self-adjointness are obtained from the bounded transform pair
`C = Φ~((1+f²)^{-1/2})`, `A = Φ~(f (1+f²)^{-1/2})` through
`LinearPMap.adjoint_eq_of_transform_pair`.

## Main results

* `norm_sq_unboundedExtension_apply`, `inner_unboundedExtension_apply`: `‖Ψ(f)x‖² = ∫ f² dμ_x`,
  `⟪Ψ(a)x, Ψ(b)x⟫ = ∫ a b dμ_x`
* `dense_unboundedDomain`, `isSelfAdjoint_unboundedExtension`: `Ψ(f)` is self-adjoint
* `unboundedExtension_add_apply`, `tendsto_unboundedExtension_of_dominated`,
  `unboundedExtension_apply_unboundedExtension_apply`: additivity, dominated convergence
  (Bourbaki Prop. 6) and composition `Ψ(g)(Ψ(f)x) = Ψ(gf)x` (Prop. 5)
* `spectralMeasure_unboundedExtension_apply`: `μ_{Ψ(f)x} = f² · μ_x`
* `unboundedExtension_congr_ae`: the calculus sees only the a.e. class of its symbol
* `adjoint_complexExtension`, `isClosed_complexExtension`, `norm_sq_complexExtension_apply`,
  `complexExtension_apply_complexExtension_apply`: `Ψ(f)† = Ψ(conj f)`, closedness, formula (8)
  and composition for complex `f`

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
theorem truncation_sq_le (f : X → ℝ) (n : ℕ) (t : X) : truncation f n t ^ 2 ≤ f t ^ 2 := by
  unfold truncation
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]; positivity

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

theorem unboundedExtension_domain (f : X → ℝ) :
    (unboundedExtension Φ f).domain = unboundedDomain Φ f := rfl

theorem unboundedExtension_apply (f : X → ℝ) (x : (unboundedExtension Φ f).domain) :
    unboundedExtension Φ f x = limUnder atTop fun n => borelExtension Φ (truncation f n) (x : H) :=
  rfl

/-- The truncation operators converge to the unbounded extension on its domain. -/
theorem tendsto_borelExtension_truncation {f : X → ℝ} (hf : Measurable f)
    (x : (unboundedExtension Φ f).domain) :
    Tendsto (fun n => borelExtension Φ (truncation f n) (x : H)) atTop
      (𝓝 (unboundedExtension Φ f x)) :=
  tendsto_borelExtension_truncation_limUnder Φ hf x.2

/-- The norm identity for the unbounded extension: `‖Ψ(f) x‖² = ∫ f² dμ_x`. -/
theorem norm_sq_unboundedExtension_apply {f : X → ℝ} (hf : Measurable f)
    (x : (unboundedExtension Φ f).domain) :
    ‖unboundedExtension Φ f x‖ ^ 2 = ∫ t, f t ^ 2 ∂spectralMeasure Φ (x : H) := by
  have hint := integrable_sq_of_mem_unboundedDomain Φ hf x.2
  have h1 : Tendsto (fun n => ‖borelExtension Φ (truncation f n) (x : H)‖ ^ 2) atTop
      (𝓝 (‖unboundedExtension Φ f x‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp (tendsto_borelExtension_truncation Φ hf x)).pow 2
  have h2 : Tendsto (fun n => ‖borelExtension Φ (truncation f n) (x : H)‖ ^ 2) atTop
      (𝓝 (∫ t, f t ^ 2 ∂spectralMeasure Φ (x : H))) := by
    simp_rw [fun n => norm_sq_borelExtension_apply Φ (measurable_truncation hf n)
      (abs_truncation_le f n) (x : H)]
    refine tendsto_integral_of_dominated_convergence (fun t => f t ^ 2)
      (fun n => ((measurable_truncation hf n).pow_const 2).aestronglyMeasurable) hint
      (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact truncation_sq_le f n t)
      (Eventually.of_forall fun t => (tendsto_truncation f t).pow 2)
  exact tendsto_nhds_unique h1 h2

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

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem measurable_div_sqrt_one_add_sq (hf : Measurable f) :
    Measurable fun t => f t / Real.sqrt (1 + f t ^ 2) :=
  hf.div (measurable_const.add (hf.pow_const 2)).sqrt

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem abs_inv_sqrt_one_add_sq_le (f : X → ℝ) (t : X) : |1 / Real.sqrt (1 + f t ^ 2)| ≤ 1 := by
  rw [abs_of_pos (by positivity), div_le_one (sqrt_one_add_sq_pos f t)]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (f t)])

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem abs_div_sqrt_one_add_sq_le (f : X → ℝ) (t : X) : |f t / Real.sqrt (1 + f t ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (sqrt_one_add_sq_pos f t), div_le_one (sqrt_one_add_sq_pos f t)]
  rw [← Real.sqrt_sq (abs_nonneg (f t)), sq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem inv_sqrt_one_add_sq_sq_add (f : X → ℝ) (t : X) :
    (1 / Real.sqrt (1 + f t ^ 2)) ^ 2 + (f t / Real.sqrt (1 + f t ^ 2)) ^ 2 = 1 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), one_pow, ← add_div,
    div_self (by positivity)]

/-- `C² + A² = 1` for the bounded transform data `C = Φ~((1+f²)^{-1/2})`,
`A = Φ~(f(1+f²)^{-1/2})`. -/
theorem borelExtension_inv_sqrt_sq_add_sq (hf : Measurable f) :
    borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
        * borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
      + borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2))
        * borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2)) = 1 := by
  have hc := measurable_inv_sqrt_one_add_sq hf
  have hg := measurable_div_sqrt_one_add_sq hf
  have hcc : Measurable ((fun t => 1 / Real.sqrt (1 + f t ^ 2))
      * fun t => 1 / Real.sqrt (1 + f t ^ 2)) := hc.mul hc
  have hgg : Measurable ((fun t => f t / Real.sqrt (1 + f t ^ 2))
      * fun t => f t / Real.sqrt (1 + f t ^ 2)) := hg.mul hg
  rw [← borelExtension_mul Φ hc ⟨1, abs_inv_sqrt_one_add_sq_le f⟩ hc
      ⟨1, abs_inv_sqrt_one_add_sq_le f⟩,
    ← borelExtension_mul Φ hg ⟨1, abs_div_sqrt_one_add_sq_le f⟩ hg
      ⟨1, abs_div_sqrt_one_add_sq_le f⟩,
    ← borelExtension_add Φ hcc hgg
      ⟨1, fun t => by
        rw [Pi.mul_apply, ← sq, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_inv_sqrt_one_add_sq_le f t)⟩
      ⟨1, fun t => by
        rw [Pi.mul_apply, ← sq, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_div_sqrt_one_add_sq_le f t)⟩,
    ← borelExtension_one Φ]
  congr 1
  funext t
  simp only [Pi.add_apply, ← sq]
  exact inv_sqrt_one_add_sq_sq_add f t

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

/-- `Ψ(f) C = A`: on the range of `C`, the unbounded extension is the bounded operator
`A = Φ~(f (1+f²)^{-1/2})`. -/
theorem unboundedExtension_apply_borelExtension_inv_sqrt (hf : Measurable f) (y : H) :
    unboundedExtension Φ f ⟨_, borelExtension_inv_sqrt_mem_unboundedDomain Φ hf y⟩
      = borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2)) y := by
  rw [unboundedExtension_apply]
  refine Tendsto.limUnder_eq ?_
  have hc := measurable_inv_sqrt_one_add_sq hf
  have hkey : ∀ n, borelExtension Φ (truncation f n)
      (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) y)
      = borelExtension Φ (fun t => truncation f n t * (1 / Real.sqrt (1 + f t ^ 2))) y := by
    intro n
    have hm : Measurable (truncation f n * fun t => 1 / Real.sqrt (1 + f t ^ 2)) :=
      (measurable_truncation hf n).mul hc
    change (borelExtension Φ (truncation f n)
      * borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))) y = _
    rw [← borelExtension_mul Φ (measurable_truncation hf n) ⟨n, abs_truncation_le f n⟩ hc
      ⟨1, abs_inv_sqrt_one_add_sq_le f⟩]
    rfl
  simp_rw [hkey]
  have hfun : (fun t => f t / Real.sqrt (1 + f t ^ 2))
      = fun t => f t * (1 / Real.sqrt (1 + f t ^ 2)) := by
    funext t; rw [mul_one_div]
  rw [hfun]
  refine tendsto_borelExtension_apply Φ (c := 1)
    (fun n => (measurable_truncation hf n).mul hc) (fun n t => ?_) (fun t => ?_) y
  · rw [Pi.mul_apply, abs_mul]
    calc |truncation f n t| * |1 / Real.sqrt (1 + f t ^ 2)|
        ≤ |f t| * |1 / Real.sqrt (1 + f t ^ 2)| :=
          mul_le_mul_of_nonneg_right (abs_truncation_le_abs f n t) (abs_nonneg _)
      _ = |f t / Real.sqrt (1 + f t ^ 2)| := by rw [← abs_mul, mul_one_div]
      _ ≤ 1 := abs_div_sqrt_one_add_sq_le f t
  · exact (tendsto_truncation f t).mul_const _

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

/-! ## Self-adjointness -/

/-- `C = Φ~((1+f²)^{-1/2})` is injective: its quadratic form `∫ (1+f²)⁻¹ dμ_x` vanishes only
when `μ_x = 0`. -/
theorem ker_borelExtension_inv_sqrt (hf : Measurable f) :
    LinearMap.ker (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) : H →ₗ[ℂ] H) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hc := measurable_inv_sqrt_one_add_sq hf
  have h0 : ‖borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) x‖ ^ 2 = 0 := by
    rw [show borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) x = 0 from hx]
    simp
  rw [norm_sq_borelExtension_apply Φ hc (abs_inv_sqrt_one_add_sq_le f)] at h0
  have hint : Integrable (fun t => (1 / Real.sqrt (1 + f t ^ 2)) ^ 2) (spectralMeasure Φ x) :=
    integrable_spectralMeasure_of_bound Φ (hc.pow_const 2) (c := 1) (fun t => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_inv_sqrt_one_add_sq_le f t)) x
  have hpos : ∀ t, 0 < (1 / Real.sqrt (1 + f t ^ 2)) ^ 2 := fun t => by positivity
  have hsupp : Function.support (fun t => (1 / Real.sqrt (1 + f t ^ 2)) ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun t => (hpos t).ne'
  have hμ : spectralMeasure Φ x Set.univ = 0 := by
    by_contra hne
    have := (integral_pos_iff_support_of_nonneg (fun t => (hpos t).le) hint).mpr
      (by rw [hsupp]; exact pos_iff_ne_zero.mpr hne)
    linarith
  have hx2 : ‖x‖ ^ 2 = 0 := by
    rw [← real_spectralMeasure_univ Φ x, measureReal_def, hμ, ENNReal.toReal_zero]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hx2)

/-- The domain of the unbounded extension is dense. -/
theorem dense_unboundedDomain (hf : Measurable f) : Dense (unboundedDomain Φ f : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← range_borelExtension_inv_sqrt Φ hf,
    ← Submodule.orthogonal_orthogonal_eq_closure]
  have hsa := isSelfAdjoint_borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
  rw [show LinearMap.range (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) : H →ₗ[ℂ] H)
      = (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))).range from rfl,
    orthogonal_range, hsa.adjoint_eq,
    show (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))).ker
      = LinearMap.ker (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) : H →ₗ[ℂ] H)
      from rfl,
    ker_borelExtension_inv_sqrt Φ hf, Submodule.bot_orthogonal_eq_top]

/-- The unbounded extension on an element of the domain written as `C a`. -/
theorem unboundedExtension_apply_of_eq (hf : Measurable f) (x : (unboundedExtension Φ f).domain)
    {a : H} (ha : borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) a = x) :
    unboundedExtension Φ f x = borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2)) a := by
  rw [← unboundedExtension_apply_borelExtension_inv_sqrt Φ hf a]
  congr 1
  exact Subtype.ext ha.symm

/-- The unbounded extension is symmetric. -/
theorem isFormalAdjoint_unboundedExtension (hf : Measurable f) :
    (unboundedExtension Φ f).IsFormalAdjoint (unboundedExtension Φ f) := by
  intro u v
  obtain ⟨a, ha⟩ := exists_borelExtension_inv_sqrt_eq Φ hf u.2
  obtain ⟨b, hb⟩ := exists_borelExtension_inv_sqrt_eq Φ hf v.2
  have hC := isSelfAdjoint_borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
  have hA := isSelfAdjoint_borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2))
  have hCA : Commute (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)))
      (borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2))) :=
    commute_borelExtension Φ (measurable_inv_sqrt_one_add_sq hf) ⟨1, abs_inv_sqrt_one_add_sq_le f⟩
      (measurable_div_sqrt_one_add_sq hf) ⟨1, abs_div_sqrt_one_add_sq_le f⟩
  have hCs : ∀ y z, inner ℂ (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) y) z
      = inner ℂ y (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)) z) :=
    isSelfAdjoint_iff_isSymmetric.mp hC
  have hAs : ∀ y z, inner ℂ (borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2)) y) z
      = inner ℂ y (borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2)) z) :=
    isSelfAdjoint_iff_isSymmetric.mp hA
  rw [unboundedExtension_apply_of_eq Φ hf u ha, unboundedExtension_apply_of_eq Φ hf v hb,
    ← ha, ← hb, ← hCs, ← hAs]
  congr 1
  change (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
    * borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2))) a = _
  rw [hCA.eq]
  rfl

/-- The unbounded extension of a real Borel function is self-adjoint:
its transform pair `C = Φ~((1+f²)^{-1/2})`, `A = Φ~(f (1+f²)^{-1/2})` consists of commuting
self-adjoint operators with `C² + A² = 1` (`LinearPMap.adjoint_eq_of_transform_pair`). -/
theorem isSelfAdjoint_unboundedExtension (hf : Measurable f) :
    IsSelfAdjoint (unboundedExtension Φ f) := by
  have hC := isSelfAdjoint_borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2))
  have hA := isSelfAdjoint_borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2))
  have hCA : Commute (borelExtension Φ (fun t => 1 / Real.sqrt (1 + f t ^ 2)))
      (borelExtension Φ (fun t => f t / Real.sqrt (1 + f t ^ 2))) :=
    commute_borelExtension Φ (measurable_inv_sqrt_one_add_sq hf) ⟨1, abs_inv_sqrt_one_add_sq_le f⟩
      (measurable_div_sqrt_one_add_sq hf) ⟨1, abs_div_sqrt_one_add_sq_le f⟩
  refine LinearPMap.isSelfAdjoint_def.mpr (LinearPMap.adjoint_eq_of_transform_pair hC
    (dense_unboundedDomain Φ hf) (range_borelExtension_inv_sqrt Φ hf).symm
    (range_borelExtension_inv_sqrt Φ hf).symm (fun a h => ?_) (fun b h => ?_) hCA
    (by rw [hA.adjoint_eq]; exact hCA) (by rw [hA.adjoint_eq]) ?_)
  · exact unboundedExtension_apply_of_eq Φ hf _ rfl
  · rw [hA.adjoint_eq]; exact unboundedExtension_apply_of_eq Φ hf _ rfl
  · rw [hA.adjoint_eq]; exact borelExtension_inv_sqrt_sq_add_sq Φ hf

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

/-! ## Dominated convergence, additivity and composition -/

/-- Domination `|f| ≤ h` gives `D_h ⊆ D_f`. -/
theorem mem_unboundedDomain_of_abs_le {f h : X → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hfh : ∀ t, |f t| ≤ h t) {x : H} (hx : x ∈ unboundedDomain Φ h) :
    x ∈ unboundedDomain Φ f := by
  rw [mem_unboundedDomain_iff Φ hh] at hx
  rw [mem_unboundedDomain_iff Φ hf]
  refine lt_of_le_of_lt (lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_) hx
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hfh t) 2

/-- `(c + |f|)²` is integrable against `μ_x` for `x ∈ D_f`. -/
theorem integrable_add_abs_sq {f : X → ℝ} (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) (c : ℝ) :
    Integrable (fun t => (c + |f t|) ^ 2) (spectralMeasure Φ x) :=
  ((integrable_const (2 * c ^ 2)).add
    ((integrable_sq_of_mem_unboundedDomain Φ hf hx).const_mul 2)).mono'
    (((measurable_const.add (continuous_abs.measurable.comp hf)).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (c - |f t|), sq_abs (f t)])

/-- `‖Φ~(g) x − Ψ(f) x‖² = ∫ (g − f)² dμ_x` for bounded `g` and `x ∈ D_f`. -/
theorem norm_sq_borelExtension_sub_unboundedExtension {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) {c : ℝ} (hc : ∀ t, |g t| ≤ c) (x : (unboundedExtension Φ f).domain) :
    ‖borelExtension Φ g x - unboundedExtension Φ f x‖ ^ 2
      = ∫ t, (g t - f t) ^ 2 ∂spectralMeasure Φ (x : H) := by
  have h1 : Tendsto (fun n => ‖borelExtension Φ g x - borelExtension Φ (truncation f n) x‖ ^ 2)
      atTop (𝓝 (‖borelExtension Φ g x - unboundedExtension Φ f x‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp
      (tendsto_const_nhds.sub (tendsto_borelExtension_truncation Φ hf x))).pow 2
  have h2 : Tendsto (fun n => ‖borelExtension Φ g x - borelExtension Φ (truncation f n) x‖ ^ 2)
      atTop (𝓝 (∫ t, (g t - f t) ^ 2 ∂spectralMeasure Φ (x : H))) := by
    have hsq : ∀ n, ‖borelExtension Φ g x - borelExtension Φ (truncation f n) x‖ ^ 2
        = ∫ t, (g t - truncation f n t) ^ 2 ∂spectralMeasure Φ (x : H) := fun n => by
      rw [← _root_.sub_apply, ← borelExtension_sub Φ hg ⟨c, hc⟩ (measurable_truncation hf n)
        ⟨n, abs_truncation_le f n⟩, norm_sq_borelExtension_apply Φ
        (by exact hg.sub (measurable_truncation hf n) : Measurable (g - truncation f n))
        (c := c + n) (fun t => by
          rw [Pi.sub_apply]
          exact (abs_sub _ _).trans (add_le_add (hc t) (abs_truncation_le f n t)))]
      rfl
    simp_rw [hsq]
    refine tendsto_integral_of_dominated_convergence (fun t => (c + |f t|) ^ 2)
      (fun n => ((hg.sub (measurable_truncation hf n)).pow_const 2).aestronglyMeasurable)
      (integrable_add_abs_sq Φ hf x.2 c) (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hc t) (abs_truncation_le_abs f n t))) 2)
      (Eventually.of_forall fun t => (tendsto_const_nhds.sub (tendsto_truncation f t)).pow 2)
  exact tendsto_nhds_unique h1 h2

/-- `‖Ψ(f) x − Ψ(g) x‖² = ∫ (f − g)² dμ_x` on `D_f ∩ D_g`. -/
theorem norm_sq_unboundedExtension_sub {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ unboundedDomain Φ f) (hxg : x ∈ unboundedDomain Φ g) :
    ‖unboundedExtension Φ f ⟨x, hxf⟩ - unboundedExtension Φ g ⟨x, hxg⟩‖ ^ 2
      = ∫ t, (f t - g t) ^ 2 ∂spectralMeasure Φ x := by
  have h1 : Tendsto (fun n => ‖borelExtension Φ (truncation g n) x
        - unboundedExtension Φ f ⟨x, hxf⟩‖ ^ 2) atTop
      (𝓝 (‖unboundedExtension Φ g ⟨x, hxg⟩ - unboundedExtension Φ f ⟨x, hxf⟩‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp
      ((tendsto_borelExtension_truncation Φ hg ⟨x, hxg⟩).sub tendsto_const_nhds)).pow 2
  have h2 : Tendsto (fun n => ‖borelExtension Φ (truncation g n) x
        - unboundedExtension Φ f ⟨x, hxf⟩‖ ^ 2) atTop
      (𝓝 (∫ t, (g t - f t) ^ 2 ∂spectralMeasure Φ x)) := by
    simp_rw [fun n => norm_sq_borelExtension_sub_unboundedExtension Φ hf
      (measurable_truncation hg n) (abs_truncation_le g n) ⟨x, hxf⟩]
    refine tendsto_integral_of_dominated_convergence (fun t => (|g t| + |f t|) ^ 2)
      (fun n => (((measurable_truncation hg n).sub hf).pow_const 2).aestronglyMeasurable)
      ?_ (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (abs_truncation_le_abs g n t) le_rfl)) 2)
      (Eventually.of_forall fun t => ((tendsto_truncation g t).sub tendsto_const_nhds).pow 2)
    refine (((integrable_sq_of_mem_unboundedDomain Φ hg hxg).const_mul 2).add
      ((integrable_sq_of_mem_unboundedDomain Φ hf hxf).const_mul 2)).mono'
      (((continuous_abs.measurable.comp hg).add
        (continuous_abs.measurable.comp hf)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (|g t| - |f t|), sq_abs (f t), sq_abs (g t)])
  rw [norm_sub_rev, tendsto_nhds_unique h1 h2]
  congr 1
  funext t
  ring

/-- `D_f ∩ D_g ⊆ D_{f + g}`. -/
theorem mem_unboundedDomain_add {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ unboundedDomain Φ f) (hxg : x ∈ unboundedDomain Φ g) :
    x ∈ unboundedDomain Φ (f + g) := by
  rw [mem_unboundedDomain_iff Φ hf] at hxf
  rw [mem_unboundedDomain_iff Φ hg] at hxg
  rw [mem_unboundedDomain_iff Φ (by exact hf.add hg : Measurable (f + g))]
  calc ∫⁻ t, ENNReal.ofReal ((f + g) t ^ 2) ∂spectralMeasure Φ x
      ≤ ∫⁻ t, ENNReal.ofReal (2 * f t ^ 2) + ENNReal.ofReal (2 * g t ^ 2)
          ∂spectralMeasure Φ x := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), Pi.add_apply]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f t - g t)])
    _ = 2 * ∫⁻ t, ENNReal.ofReal (f t ^ 2) ∂spectralMeasure Φ x
          + 2 * ∫⁻ t, ENNReal.ofReal (g t ^ 2) ∂spectralMeasure Φ x := by
        rw [lintegral_add_left ((hf.pow_const 2).const_mul 2).ennreal_ofReal]
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [lintegral_const_mul _ (hf.pow_const 2).ennreal_ofReal,
          lintegral_const_mul _ (hg.pow_const 2).ennreal_ofReal]
        norm_num
    _ < ⊤ := by
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hxf,
          ENNReal.mul_lt_top (by simp) hxg⟩

/-- Additivity of the unbounded extension on `D_f ∩ D_g`. -/
theorem unboundedExtension_add_apply {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ unboundedDomain Φ f) (hxg : x ∈ unboundedDomain Φ g) :
    unboundedExtension Φ (f + g) ⟨x, mem_unboundedDomain_add Φ hf hg hxf hxg⟩
      = unboundedExtension Φ f ⟨x, hxf⟩ + unboundedExtension Φ g ⟨x, hxg⟩ := by
  have hsum : x ∈ unboundedDomain Φ (f + g) := mem_unboundedDomain_add Φ hf hg hxf hxg
  -- `Φ~(fₙ + gₙ) x → Ψ(f) x + Ψ(g) x`
  have h1 : Tendsto (fun n => borelExtension Φ (truncation f n + truncation g n) x) atTop
      (𝓝 (unboundedExtension Φ f ⟨x, hxf⟩ + unboundedExtension Φ g ⟨x, hxg⟩)) := by
    have : ∀ n, borelExtension Φ (truncation f n + truncation g n) x
        = borelExtension Φ (truncation f n) x + borelExtension Φ (truncation g n) x := fun n => by
      rw [borelExtension_add Φ (measurable_truncation hf n) (measurable_truncation hg n)
        ⟨n, abs_truncation_le f n⟩ ⟨n, abs_truncation_le g n⟩]
      rfl
    simp_rw [this]
    exact (tendsto_borelExtension_truncation Φ hf ⟨x, hxf⟩).add
      (tendsto_borelExtension_truncation Φ hg ⟨x, hxg⟩)
  -- `Φ~(fₙ + gₙ) x → Ψ(f + g) x`
  have h2 : Tendsto (fun n => borelExtension Φ (truncation f n + truncation g n) x) atTop
      (𝓝 (unboundedExtension Φ (f + g) ⟨x, hsum⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ n, ‖borelExtension Φ (truncation f n + truncation g n) x
        - unboundedExtension Φ (f + g) ⟨x, hsum⟩‖
        = Real.sqrt (∫ t, ((truncation f n + truncation g n) t - (f + g) t) ^ 2
            ∂spectralMeasure Φ x) := fun n => by
      have := norm_sq_borelExtension_sub_unboundedExtension Φ
        (by exact hf.add hg : Measurable (f + g))
        (by exact (measurable_truncation hf n).add (measurable_truncation hg n) :
          Measurable (truncation f n + truncation g n))
        (c := n + n) (fun t => by
          rw [Pi.add_apply]
          exact (abs_add_le _ _).trans (add_le_add (abs_truncation_le f n t)
            (abs_truncation_le g n t))) ⟨x, hsum⟩
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact congrArg Real.sqrt this
    simp_rw [hsq]
    have h0 : Tendsto (fun n => ∫ t, ((truncation f n + truncation g n) t - (f + g) t) ^ 2
        ∂spectralMeasure Φ x) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := spectralMeasure Φ x)
        (F := fun n t => ((truncation f n + truncation g n) t - (f + g) t) ^ 2)
        (f := fun _ => (0 : ℝ)) (fun t => (2 * |f t| + 2 * |g t|) ^ 2)
        (fun n => ((((measurable_truncation hf n).add (measurable_truncation hg n)).sub
          (hf.add hg)).pow_const 2).aestronglyMeasurable)
        ((((integrable_sq_of_mem_unboundedDomain Φ hf hxf).const_mul 8).add
          ((integrable_sq_of_mem_unboundedDomain Φ hg hxg).const_mul 8)).mono'
          ((((continuous_abs.measurable.comp hf).const_mul 2).add
            ((continuous_abs.measurable.comp hg).const_mul 2)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
            nlinarith [sq_nonneg (|f t| - |g t|), sq_abs (f t), sq_abs (g t)]))
        (fun n => Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, Pi.add_apply,
            Pi.add_apply]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |truncation f n t + truncation g n t - (f t + g t)|
              = |(truncation f n t - f t) + (truncation g n t - g t)| := by ring_nf
            _ ≤ |truncation f n t - f t| + |truncation g n t - g t| := abs_add_le _ _
            _ ≤ (|truncation f n t| + |f t|) + (|truncation g n t| + |g t|) :=
                add_le_add (abs_sub _ _) (abs_sub _ _)
            _ ≤ (|f t| + |f t|) + (|g t| + |g t|) :=
                add_le_add (add_le_add (abs_truncation_le_abs f n t) le_rfl)
                  (add_le_add (abs_truncation_le_abs g n t) le_rfl)
            _ = 2 * |f t| + 2 * |g t| := by ring)
        (Eventually.of_forall fun t => by
          have := (((tendsto_truncation f t).add (tendsto_truncation g t)).sub
            (tendsto_const_nhds (x := f t + g t))).pow 2
          simpa using this)
      simpa using this
    have h := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at h
    exact h
  exact (tendsto_nhds_unique h2 h1)

/-- Dominated convergence for the unbounded extension: if
`fₙ → f₀` pointwise with `|fₙ| ≤ h`, then `Ψ(fₙ) x → Ψ(f₀) x` for every `x ∈ D_h`. -/
theorem tendsto_unboundedExtension_of_dominated {f : ℕ → X → ℝ} {f₀ h : X → ℝ}
    (hfm : ∀ n, Measurable (f n)) (hh : Measurable h) (hdom : ∀ n t, |f n t| ≤ h t)
    (hlim : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (f₀ t))) {x : H}
    (hx : x ∈ unboundedDomain Φ h) :
    Tendsto (fun n => unboundedExtension Φ (f n)
        ⟨x, mem_unboundedDomain_of_abs_le Φ (hfm n) hh (hdom n) hx⟩) atTop
      (𝓝 (unboundedExtension Φ f₀ ⟨x, mem_unboundedDomain_of_abs_le Φ
        (measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.mpr hlim)) hh
        (fun t => le_of_tendsto ((hlim t).abs) (Eventually.of_forall fun n => hdom n t)) hx⟩)) := by
  have hf₀ : Measurable f₀ := measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.mpr hlim)
  have hf₀h : ∀ t, |f₀ t| ≤ h t := fun t =>
    le_of_tendsto ((hlim t).abs) (Eventually.of_forall fun n => hdom n t)
  have hh0 : ∀ t, 0 ≤ h t := fun t => (abs_nonneg _).trans (hf₀h t)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ n, ‖unboundedExtension Φ (f n)
        ⟨x, mem_unboundedDomain_of_abs_le Φ (hfm n) hh (hdom n) hx⟩
      - unboundedExtension Φ f₀ ⟨x, mem_unboundedDomain_of_abs_le Φ hf₀ hh hf₀h hx⟩‖
      = Real.sqrt (∫ t, (f n t - f₀ t) ^ 2 ∂spectralMeasure Φ x) := fun n => by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_unboundedExtension_sub Φ (hfm n) hf₀]
  simp_rw [hsq]
  have h0 : Tendsto (fun n => ∫ t, (f n t - f₀ t) ^ 2 ∂spectralMeasure Φ x) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := spectralMeasure Φ x)
      (F := fun n t => (f n t - f₀ t) ^ 2) (f := fun _ => (0 : ℝ)) (fun t => (2 * h t) ^ 2)
      (fun n => (((hfm n).sub hf₀).pow_const 2).aestronglyMeasurable)
      (by
        have := (integrable_sq_of_mem_unboundedDomain Φ hh hx).const_mul 4
        refine this.congr (Eventually.of_forall fun t => ?_)
        ring)
      (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |f n t - f₀ t| ≤ |f n t| + |f₀ t| := abs_sub _ _
          _ ≤ h t + h t := add_le_add (hdom n t) (hf₀h t)
          _ = 2 * h t := by ring)
      (Eventually.of_forall fun t => by
        have := ((hlim t).sub (tendsto_const_nhds (x := f₀ t))).pow 2
        simpa using this)
    simpa using this
  have h := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h
  exact h

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- `(μ.withDensity (ofReal g²)).real s = ∫_s g² dμ` when `g²` is integrable. -/
theorem real_withDensity_ofReal_sq {μ : Measure X} {g : X → ℝ}
    (hint : Integrable (fun t => g t ^ 2) μ) {s : Set X} (hs : MeasurableSet s) :
    (μ.withDensity (fun t => ENNReal.ofReal (g t ^ 2))).real s = ∫ t in s, g t ^ 2 ∂μ := by
  rw [measureReal_def, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
    hint.integrableOn (Eventually.of_forall fun t => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun t => sq_nonneg _)]

/-- The spectral measure of `Ψ(f) x` is `f² · μ_x`. -/
theorem spectralMeasure_unboundedExtension_apply {f : X → ℝ} (hf : Measurable f)
    (x : (unboundedExtension Φ f).domain) :
    spectralMeasure Φ (unboundedExtension Φ f x)
      = (spectralMeasure Φ x).withDensity (fun t => ENNReal.ofReal (f t ^ 2)) := by
  have hint := integrable_sq_of_mem_unboundedDomain Φ hf x.2
  ext s hs
  have hind : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator hs
  -- `‖E(s) Ψ(f) x‖² = ∫_s f² dμ_x` by passing to the limit in the bounded case
  have hlim : ‖borelExtension Φ (s.indicator 1) (unboundedExtension Φ f x)‖ ^ 2
      = ∫ t in s, f t ^ 2 ∂spectralMeasure Φ (x : H) := by
    have h1 : Tendsto (fun n => ‖borelExtension Φ (s.indicator 1)
          (borelExtension Φ (truncation f n) x)‖ ^ 2) atTop
        (𝓝 (‖borelExtension Φ (s.indicator 1) (unboundedExtension Φ f x)‖ ^ 2)) :=
      ((continuous_norm.tendsto _).comp
        (((borelExtension Φ (s.indicator 1)).continuous.tendsto _).comp
          (tendsto_borelExtension_truncation Φ hf x))).pow 2
    have h2 : Tendsto (fun n => ‖borelExtension Φ (s.indicator 1)
          (borelExtension Φ (truncation f n) x)‖ ^ 2) atTop
        (𝓝 (∫ t in s, f t ^ 2 ∂spectralMeasure Φ (x : H))) := by
      have hn : ∀ n, ‖borelExtension Φ (s.indicator 1) (borelExtension Φ (truncation f n) x)‖ ^ 2
          = ∫ t, s.indicator (fun t => truncation f n t ^ 2) t ∂spectralMeasure Φ (x : H) := by
        intro n
        rw [← real_spectralMeasure_eq_norm_sq Φ hs, spectralMeasure_borelExtension_apply Φ
          (measurable_truncation hf n) (abs_truncation_le f n),
          real_withDensity_ofReal_sq
            (integrable_spectralMeasure_of_bound Φ ((measurable_truncation hf n).pow_const 2)
              (c := (n : ℝ) ^ 2) (fun t => by
                rw [abs_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncation_le f n t) 2) _) hs,
          integral_indicator hs]
      simp_rw [hn]
      rw [← integral_indicator hs]
      refine tendsto_integral_of_dominated_convergence (fun t => f t ^ 2)
        (fun n => (((measurable_truncation hf n).pow_const 2).indicator hs).aestronglyMeasurable)
        hint (fun n => Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs]
          classical
          by_cases ht : t ∈ s
          · rw [Set.indicator_of_mem ht, abs_of_nonneg (sq_nonneg _)]
            exact truncation_sq_le f n t
          · rw [Set.indicator_of_notMem ht, abs_zero]
            exact sq_nonneg _)
        (Eventually.of_forall fun t => by
          classical
          by_cases ht : t ∈ s
          · simp only [Set.indicator_of_mem ht]
            exact (tendsto_truncation f t).pow 2
          · simp only [Set.indicator_of_notMem ht]
            exact tendsto_const_nhds)
    exact tendsto_nhds_unique h1 h2
  rw [withDensity_apply _ hs, ← ofReal_measureReal, real_spectralMeasure_eq_norm_sq Φ hs, hlim,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall fun t => sq_nonneg _)]

/-- `Ψ(f) x ∈ D_g ↔ x ∈ D_{g f}` for `x ∈ D_f`. -/
theorem unboundedExtension_apply_mem_unboundedDomain_iff {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) (x : (unboundedExtension Φ f).domain) :
    unboundedExtension Φ f x ∈ unboundedDomain Φ g ↔ (x : H) ∈ unboundedDomain Φ (g * f) := by
  rw [mem_unboundedDomain_iff Φ hg,
    mem_unboundedDomain_iff Φ (by exact hg.mul hf : Measurable (g * f)),
    spectralMeasure_unboundedExtension_apply Φ hf x,
    lintegral_withDensity_eq_lintegral_mul _ (hf.pow_const 2).ennreal_ofReal
      (hg.pow_const 2).ennreal_ofReal]
  simp_rw [Pi.mul_apply, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, mul_comm]

/-- On a bounded Borel function the unbounded extension is the bounded Borel operator. -/
theorem unboundedExtension_apply_of_bounded (k : X → ℝ) {c : ℝ}
    (hkc : ∀ t, |k t| ≤ c) (x : (unboundedExtension Φ k).domain) :
    unboundedExtension Φ k x = borelExtension Φ k x := by
  rw [unboundedExtension_apply]
  refine Tendsto.limUnder_eq (tendsto_atTop_of_eventually_const (i₀ := ⌈c⌉₊) fun n hn => ?_)
  congr 2
  funext t
  unfold truncation
  rw [ite_eq_left ((hkc t).trans ((Nat.le_ceil c).trans (by exact_mod_cast hn)))]

/-- Composition: for `x ∈ D_f` with
`Ψ(f) x ∈ D_g`, `Ψ(g) (Ψ(f) x) = Ψ(g f) x`. -/
theorem unboundedExtension_apply_unboundedExtension_apply {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) (x : (unboundedExtension Φ f).domain)
    (hx : unboundedExtension Φ f x ∈ unboundedDomain Φ g) :
    unboundedExtension Φ g ⟨_, hx⟩ = unboundedExtension Φ (g * f)
      ⟨x, (unboundedExtension_apply_mem_unboundedDomain_iff Φ hf hg x).mp hx⟩ := by
  have hgf : Measurable (g * f) := hg.mul hf
  have habs : Measurable fun t => |g t * f t| := continuous_abs.measurable.comp hgf
  have hxabs : (x : H) ∈ unboundedDomain Φ (fun t => |g t * f t|) := by
    have := (unboundedExtension_apply_mem_unboundedDomain_iff Φ hf hg x).mp hx
    rw [mem_unboundedDomain_iff Φ hgf] at this
    rw [mem_unboundedDomain_iff Φ habs]
    simp only [sq_abs]
    exact this
  -- `Φ~(gₘ) (Ψ(f) x) = Ψ(gₘ f) x`
  have hA : ∀ m, borelExtension Φ (truncation g m) (unboundedExtension Φ f x)
      = unboundedExtension Φ (truncation g m * f)
        ⟨x, mem_unboundedDomain_of_abs_le Φ ((measurable_truncation hg m).mul hf) habs
          (fun t => by
            simp only [Pi.mul_apply, abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_truncation_le_abs g m t) (abs_nonneg _))
          hxabs⟩ := by
    intro m
    have h1 : Tendsto (fun n => borelExtension Φ (truncation g m)
        (borelExtension Φ (truncation f n) x)) atTop
        (𝓝 (borelExtension Φ (truncation g m) (unboundedExtension Φ f x))) :=
      ((borelExtension Φ (truncation g m)).continuous.tendsto _).comp
        (tendsto_borelExtension_truncation Φ hf x)
    have hmn : ∀ n, Measurable (truncation g m * truncation f n) := fun n =>
      (measurable_truncation hg m).mul (measurable_truncation hf n)
    have hdom : ∀ n t, |(truncation g m * truncation f n) t| ≤ |g t * f t| := fun n t => by
      simp only [Pi.mul_apply, abs_mul]
      exact mul_le_mul (abs_truncation_le_abs g m t) (abs_truncation_le_abs f n t)
        (abs_nonneg _) (abs_nonneg _)
    have h2 := tendsto_unboundedExtension_of_dominated Φ
      (f := fun n => truncation g m * truncation f n) (f₀ := truncation g m * f)
      (h := fun t => |g t * f t|) hmn habs hdom
      (fun t => by
        simp only [Pi.mul_apply]
        exact (tendsto_const_nhds (x := truncation g m t)).mul (tendsto_truncation f t))
      hxabs
    have h3 : ∀ n, unboundedExtension Φ (truncation g m * truncation f n)
        ⟨x, mem_unboundedDomain_of_abs_le Φ (hmn n) habs (hdom n) hxabs⟩
        = borelExtension Φ (truncation g m) (borelExtension Φ (truncation f n) x) := fun n => by
      rw [unboundedExtension_apply_of_bounded Φ _ (c := m * n) (fun t => by
          rw [Pi.mul_apply, abs_mul]
          exact mul_le_mul (abs_truncation_le g m t) (abs_truncation_le f n t) (abs_nonneg _)
            (by positivity)),
        borelExtension_mul Φ (measurable_truncation hg m) ⟨m, abs_truncation_le g m⟩
          (measurable_truncation hf n) ⟨n, abs_truncation_le f n⟩]
      rfl
    simp_rw [h3] at h2
    exact tendsto_nhds_unique h1 h2
  -- pass to the limit in `m`
  have h1 : Tendsto (fun m => borelExtension Φ (truncation g m) (unboundedExtension Φ f x)) atTop
      (𝓝 (unboundedExtension Φ g ⟨_, hx⟩)) := tendsto_borelExtension_truncation Φ hg ⟨_, hx⟩
  have h2 := tendsto_unboundedExtension_of_dominated Φ (f := fun m => truncation g m * f)
    (f₀ := g * f) (h := fun t => |g t * f t|) (fun m => (measurable_truncation hg m).mul hf) habs
    (fun m t => by
      simp only [Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_truncation_le_abs g m t) (abs_nonneg _))
    (fun t => by
      simp only [Pi.mul_apply]
      exact (tendsto_truncation g t).mul tendsto_const_nhds)
    hxabs
  simp_rw [hA] at h1
  exact tendsto_nhds_unique h1 h2

/-! ## Adjoint, closedness and norm of the complex unbounded extension -/

section Complex

variable {f : X → ℂ}

/-- `D(Ψ(f)) = range Φ~((1 + |f|²)^{-1/2})`. -/
theorem complexExtension_domain_eq_range (hf : Measurable f) :
    (complexExtension Φ f).domain
      = LinearMap.range
          (borelExtension Φ (fun t => 1 / Real.sqrt (1 + ‖f t‖ ^ 2)) : H →ₗ[ℂ] H) := by
  rw [range_borelExtension_inv_sqrt Φ hf.norm]
  ext x
  rw [mem_complexExtension_domain_iff Φ hf, mem_unboundedDomain_iff Φ hf.norm]

theorem dense_complexExtension_domain (hf : Measurable f) :
    Dense ((complexExtension Φ f).domain : Set H) := by
  rw [complexExtension_domain_eq_range Φ hf, range_borelExtension_inv_sqrt Φ hf.norm]
  exact dense_unboundedDomain Φ hf.norm

/-- `Ψ(f) (Φ~(c) a) = Φ~((re f) c) a + i Φ~((im f) c) a` when `f c` is bounded. -/
theorem complexExtension_apply_borelExtension (hf : Measurable f) {c : X → ℝ}
    (hc : Measurable c) (hcb : ∃ k, ∀ t, |c t| ≤ k) {k : ℝ} (hfc : ∀ t, ‖f t‖ * |c t| ≤ k)
    (a : H) (h : borelExtension Φ c a ∈ (complexExtension Φ f).domain) :
    complexExtension Φ f ⟨_, h⟩
      = borelExtension Φ ((fun t => (f t).re) * c) a
        + Complex.I • borelExtension Φ ((fun t => (f t).im) * c) a := by
  have hre : ∀ t, |(f t).re * c t| ≤ k := fun t => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)).trans (hfc t)
  have him : ∀ t, |(f t).im * c t| ≤ k := fun t => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)).trans (hfc t)
  have h1 : borelExtension Φ c a ∈ unboundedDomain Φ (fun t => (f t).re) := h.1
  have h2 : borelExtension Φ c a ∈ unboundedDomain Φ (fun t => (f t).im) := h.2
  change unboundedExtension Φ (fun t => (f t).re) ⟨_, h1⟩
    + Complex.I • unboundedExtension Φ (fun t => (f t).im) ⟨_, h2⟩ = _
  rw [unboundedExtension_apply_borelExtension Φ (f := fun t => (f t).re)
      (Complex.measurable_re.comp hf) hc hcb hre a h1,
    unboundedExtension_apply_borelExtension Φ (f := fun t => (f t).im)
      (Complex.measurable_im.comp hf) hc hcb him a h2]

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem norm_mul_inv_sqrt_one_add_sq_le (f : X → ℂ) (t : X) :
    ‖f t‖ * |1 / Real.sqrt (1 + ‖f t‖ ^ 2)| ≤ 1 := by
  have := abs_div_sqrt_one_add_sq_le (fun t => ‖f t‖) t
  rw [abs_div, abs_norm] at this
  rwa [abs_div, abs_one, ← mul_div_assoc, mul_one]

/-- The adjoint of the complex unbounded extension is the extension of the conjugate
`Ψ(f)⋆ = Ψ(conj f)`.  Both are given by the
transform pair `C = Φ~((1+|f|²)^{-1/2})`, `A = Φ~((re f) C) + i Φ~((im f) C)` and `A⋆`. -/
theorem adjoint_complexExtension (hf : Measurable f) :
    (complexExtension Φ f)† = complexExtension Φ (fun t => star (f t)) := by
  set c : X → ℝ := fun t => 1 / Real.sqrt (1 + ‖f t‖ ^ 2) with hc
  set u : X → ℝ := fun t => (f t).re with hu
  set v : X → ℝ := fun t => (f t).im with hv
  have hfs : Measurable fun t => star (f t) := continuous_star.measurable.comp hf
  have hcs : (fun t => 1 / Real.sqrt (1 + ‖star (f t)‖ ^ 2)) = c := by
    funext t; simp [hc]
  have hus : (fun t => (star (f t)).re) = u := by funext t; simp [hu]
  have hvs : (fun t => (star (f t)).im) = -v := by funext t; simp [hv]
  have hcm : Measurable c := measurable_inv_sqrt_one_add_sq hf.norm
  have hcb : ∀ t, |c t| ≤ 1 := abs_inv_sqrt_one_add_sq_le (fun t => ‖f t‖)
  have hfc : ∀ t, ‖f t‖ * |c t| ≤ 1 := norm_mul_inv_sqrt_one_add_sq_le f
  have hum : Measurable (u * c) := (Complex.measurable_re.comp hf).mul hcm
  have hvm : Measurable (v * c) := (Complex.measurable_im.comp hf).mul hcm
  have hub : ∀ t, |(u * c) t| ≤ 1 := fun t => by
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)).trans (hfc t)
  have hvb : ∀ t, |(v * c) t| ≤ 1 := fun t => by
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)).trans (hfc t)
  set C := borelExtension Φ c with hC
  set A₁ := borelExtension Φ (u * c) with hA₁
  set A₂ := borelExtension Φ (v * c) with hA₂
  have hCsa := isSelfAdjoint_borelExtension Φ c
  have hA₁sa := isSelfAdjoint_borelExtension Φ (u * c)
  have hA₂sa := isSelfAdjoint_borelExtension Φ (v * c)
  have hCA₁ : Commute C A₁ := commute_borelExtension Φ hcm ⟨1, hcb⟩ hum ⟨1, hub⟩
  have hCA₂ : Commute C A₂ := commute_borelExtension Φ hcm ⟨1, hcb⟩ hvm ⟨1, hvb⟩
  have h12 : Commute A₁ A₂ := commute_borelExtension Φ hum ⟨1, hub⟩ hvm ⟨1, hvb⟩
  have hadj : adjoint (A₁ + Complex.I • A₂) = A₁ - Complex.I • A₂ := by
    rw [← star_eq_adjoint, star_add, star_smul, hA₁sa.star_eq, hA₂sa.star_eq, Complex.star_def,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  -- `A⋆ A = A₁² + A₂²`
  have hAA : (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂) = A₁ * A₁ + A₂ * A₂ := by
    set i : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) Complex.I with hi
    have hsm : ∀ B : H →L[ℂ] H, Complex.I • B = i * B := fun B => Algebra.smul_def _ _
    have hi2 : i * i = -1 := by
      rw [hi, ← _root_.map_mul, Complex.I_mul_I, _root_.map_neg, _root_.map_one]
    have hiA₁ : i * A₁ = A₁ * i := Algebra.commutes _ _
    have hiA₂ : i * A₂ = A₂ * i := Algebra.commutes _ _
    rw [hsm]
    calc (A₁ - i * A₂) * (A₁ + i * A₂)
        = A₁ * A₁ + A₁ * i * A₂ - i * A₂ * A₁ - i * A₂ * (i * A₂) := by noncomm_ring
      _ = A₁ * A₁ + i * (A₁ * A₂) - i * (A₁ * A₂) - (i * i) * (A₂ * A₂) := by
          rw [← hiA₁, mul_assoc i A₁ A₂, mul_assoc i A₂ A₁, h12.eq,
            show i * A₂ * (i * A₂) = i * (A₂ * i) * A₂ by noncomm_ring, ← hiA₂]
          noncomm_ring
      _ = A₁ * A₁ + A₂ * A₂ := by rw [hi2]; noncomm_ring
  have hb1 : ∀ {g : X → ℝ}, (∀ t, |g t| ≤ 1) → ∀ t, |(g * g) t| ≤ 1 := fun hg t => by
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul (hg t) (hg t) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsum : C * C + (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂) = 1 := by
    have hg : c * c + (u * c * (u * c) + v * c * (v * c)) = fun _ => 1 := by
      funext t
      simp only [Pi.add_apply, Pi.mul_apply, hc, hu, hv]
      have hn : ‖f t‖ ^ 2 = (f t).re * (f t).re + (f t).im * (f t).im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      rw [hn]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    have hcc : Measurable (c * c) := hcm.mul hcm
    have huu : Measurable (u * c * (u * c)) := hum.mul hum
    have hvv : Measurable (v * c * (v * c)) := hvm.mul hvm
    have huv : Measurable (u * c * (u * c) + v * c * (v * c)) := huu.add hvv
    rw [hAA]
    calc C * C + (A₁ * A₁ + A₂ * A₂)
        = borelExtension Φ (c * c + (u * c * (u * c) + v * c * (v * c))) := by
          rw [borelExtension_add Φ hcc huv ⟨1, hb1 hcb⟩ ⟨2, fun t => by
              rw [Pi.add_apply]
              exact (abs_add_le _ _).trans (by linarith [hb1 hub t, hb1 hvb t])⟩,
            borelExtension_add Φ huu hvv ⟨1, hb1 hub⟩ ⟨1, hb1 hvb⟩,
            borelExtension_mul Φ hcm ⟨1, hcb⟩ hcm ⟨1, hcb⟩,
            borelExtension_mul Φ hum ⟨1, hub⟩ hum ⟨1, hub⟩,
            borelExtension_mul Φ hvm ⟨1, hvb⟩ hvm ⟨1, hvb⟩]
      _ = 1 := by rw [hg, borelExtension_one]
  -- assemble
  refine LinearPMap.adjoint_eq_of_transform_pair hCsa (dense_complexExtension_domain Φ hf)
    (complexExtension_domain_eq_range Φ hf) (by rw [complexExtension_domain_eq_range Φ hfs, hcs])
    (fun a h => complexExtension_apply_borelExtension Φ hf hcm ⟨1, hcb⟩ hfc a h)
    (fun b h => ?_) (hCA₁.add_right (hCA₂.smul_right _)) ?_ ?_ (by rw [hadj]; exact hsum)
  · rw [complexExtension_apply_borelExtension Φ hfs hcm ⟨1, hcb⟩
      (fun t => by rw [norm_star]; exact hfc t) b h, hadj, hus, hvs,
      show (-v) * c = -(v * c) by rw [neg_mul], borelExtension_neg Φ hvm ⟨1, hvb⟩]
    simp only [hA₁, hA₂, sub_eq_add_neg, _root_.add_apply, _root_.neg_apply, _root_.smul_apply,
      smul_neg]
  · rw [hadj]; exact hCA₁.sub_right (hCA₂.smul_right _)
  · rw [hadj]
    have c1 : Commute A₁ (A₁ - Complex.I • A₂) := (Commute.refl A₁).sub_right (h12.smul_right _)
    have c2 : Commute (Complex.I • A₂) (A₁ - Complex.I • A₂) :=
      (h12.symm.sub_right ((Commute.refl A₂).smul_right _)).smul_left _
    exact c1.add_left c2

/-- The complex unbounded extension is closed: it is the adjoint of `Ψ(conj f)`. -/
theorem isClosed_complexExtension (hf : Measurable f) : (complexExtension Φ f).IsClosed := by
  have hfs : Measurable fun t => star (f t) := continuous_star.measurable.comp hf
  have : complexExtension Φ f = (complexExtension Φ (fun t => star (f t)))† := by
    rw [adjoint_complexExtension Φ hfs]; simp only [star_star]
  rw [this]
  exact LinearPMap.adjoint_isClosed (dense_complexExtension_domain Φ hfs)

/-- `‖Ψ(f) x‖² = ∫ |f|² dμ_x`: the real and imaginary parts are
orthogonal in the sense `⟪Ψ(re f) x, Ψ(im f) x⟫ ∈ ℝ`, so
`‖Ψ(u) x + i Ψ(v) x‖² = ‖Ψ(u) x‖² + ‖Ψ(v) x‖²`. -/
theorem norm_sq_complexExtension_apply (hf : Measurable f) (x : (complexExtension Φ f).domain) :
    ‖complexExtension Φ f x‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂spectralMeasure Φ (x : H) := by
  set c : X → ℝ := fun t => 1 / Real.sqrt (1 + ‖f t‖ ^ 2) with hc
  have hcm : Measurable c := measurable_inv_sqrt_one_add_sq hf.norm
  have hcb : ∀ t, |c t| ≤ 1 := abs_inv_sqrt_one_add_sq_le (fun t => ‖f t‖)
  have hfc : ∀ t, ‖f t‖ * |c t| ≤ 1 := norm_mul_inv_sqrt_one_add_sq_le f
  have hre : Measurable fun t => (f t).re := Complex.measurable_re.comp hf
  have him : Measurable fun t => (f t).im := Complex.measurable_im.comp hf
  have hum : Measurable ((fun t => (f t).re) * c) := hre.mul hcm
  have hvm : Measurable ((fun t => (f t).im) * c) := him.mul hcm
  have hub : ∀ t, |((fun t => (f t).re) * c) t| ≤ 1 := fun t => by
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)).trans (hfc t)
  have hvb : ∀ t, |((fun t => (f t).im) * c) t| ≤ 1 := fun t => by
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)).trans (hfc t)
  obtain ⟨a, ha⟩ : (x : H) ∈ LinearMap.range (borelExtension Φ c : H →ₗ[ℂ] H) :=
    (complexExtension_domain_eq_range Φ hf) ▸ x.2
  have hx : x = ⟨borelExtension Φ c a, ha ▸ x.2⟩ := Subtype.ext ha.symm
  have h1 : (x : H) ∈ unboundedDomain Φ (fun t => (f t).re) := x.2.1
  have h2 : (x : H) ∈ unboundedDomain Φ (fun t => (f t).im) := x.2.2
  -- the cross term is real
  have hcross : ∃ r : ℝ, inner ℂ (unboundedExtension Φ (fun t => (f t).re) ⟨x, h1⟩)
      (unboundedExtension Φ (fun t => (f t).im) ⟨x, h2⟩) = (r : ℂ) := by
    have e1 : unboundedExtension Φ (fun t => (f t).re) ⟨x, h1⟩
        = borelExtension Φ ((fun t => (f t).re) * c) a := by
      have h1' : borelExtension Φ c a ∈ unboundedDomain Φ (fun t => (f t).re) := ha ▸ h1
      rw [show (⟨x, h1⟩ : (unboundedExtension Φ (fun t => (f t).re)).domain) = ⟨_, h1'⟩ from
        Subtype.ext ha.symm]
      exact unboundedExtension_apply_borelExtension Φ (f := fun t => (f t).re) hre hcm ⟨1, hcb⟩
        (fun t => hub t) a h1'
    have e2 : unboundedExtension Φ (fun t => (f t).im) ⟨x, h2⟩
        = borelExtension Φ ((fun t => (f t).im) * c) a := by
      have h2' : borelExtension Φ c a ∈ unboundedDomain Φ (fun t => (f t).im) := ha ▸ h2
      rw [show (⟨x, h2⟩ : (unboundedExtension Φ (fun t => (f t).im)).domain) = ⟨_, h2'⟩ from
        Subtype.ext ha.symm]
      exact unboundedExtension_apply_borelExtension Φ (f := fun t => (f t).im) him hcm ⟨1, hcb⟩
        (fun t => hvb t) a h2'
    refine ⟨∫ t, ((fun t => (f t).re) * c) t * ((fun t => (f t).im) * c) t
      ∂spectralMeasure Φ a, ?_⟩
    have hsym : ∀ y z, inner ℂ (borelExtension Φ ((fun t => (f t).re) * c) y) z
        = inner ℂ y (borelExtension Φ ((fun t => (f t).re) * c) z) :=
      isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_borelExtension Φ _)
    rw [e1, e2, hsym, ← inner_conj_symm]
    change (starRingEnd ℂ) (inner ℂ ((borelExtension Φ ((fun t => (f t).re) * c)
      * borelExtension Φ ((fun t => (f t).im) * c)) a) a) = _
    rw [inner_borelExtension_mul_borelExtension_apply_self Φ hum hub hvm hvb, Complex.conj_ofReal]
  obtain ⟨r, hr⟩ := hcross
  rw [complexExtension_apply]
  change ‖unboundedExtension Φ (fun t => (f t).re) ⟨x, h1⟩
    + Complex.I • unboundedExtension Φ (fun t => (f t).im) ⟨x, h2⟩‖ ^ 2 = _
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, hr, norm_smul, Complex.norm_I,
    one_mul, norm_sq_unboundedExtension_apply Φ hre, norm_sq_unboundedExtension_apply Φ him]
  change ∫ t, (f t).re ^ 2 ∂spectralMeasure Φ (x : H) + _
    + ∫ t, (f t).im ^ 2 ∂spectralMeasure Φ (x : H) = _
  rw [add_right_comm, ← integral_add (integrable_sq_of_mem_unboundedDomain Φ hre h1)
      (integrable_sq_of_mem_unboundedDomain Φ him h2)]
  have : ∀ t, ‖f t‖ ^ 2 = (f t).re ^ 2 + (f t).im ^ 2 := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hI : RCLike.re (Complex.I * (r : ℂ)) = 0 := by simp
  simp only [this, hI]
  ring

end Complex

/-! ## Polarization, the spectral measure of `Ψ(f) x` and composition for the complex calculus -/

/-- Bounded functions have full domain. -/
theorem mem_unboundedDomain_of_bounded {k : X → ℝ} (hk : Measurable k) {c : ℝ}
    (hkc : ∀ t, |k t| ≤ c) (x : H) : x ∈ unboundedDomain Φ k := by
  rw [mem_unboundedDomain_iff Φ hk]
  refine lt_of_le_of_lt (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (show k t ^ 2 ≤ c ^ 2 by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hkc t) 2)) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The polarized norm identity:
`⟪Ψ(a) x, Ψ(b) x⟫ = ∫ a b dμ_x` on `D_a ∩ D_b`. -/
theorem inner_unboundedExtension_apply {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    {x : H} (hxa : x ∈ unboundedDomain Φ a) (hxb : x ∈ unboundedDomain Φ b) :
    inner ℂ (unboundedExtension Φ a ⟨x, hxa⟩) (unboundedExtension Φ b ⟨x, hxb⟩)
      = ((∫ t, a t * b t ∂spectralMeasure Φ x : ℝ) : ℂ) := by
  have h1 : Tendsto (fun n => inner ℂ (borelExtension Φ (truncation a n) x)
      (borelExtension Φ (truncation b n) x)) atTop
      (𝓝 (inner ℂ (unboundedExtension Φ a ⟨x, hxa⟩) (unboundedExtension Φ b ⟨x, hxb⟩))) :=
    (tendsto_borelExtension_truncation Φ ha ⟨x, hxa⟩).inner
      (tendsto_borelExtension_truncation Φ hb ⟨x, hxb⟩)
  have h2 : Tendsto (fun n => inner ℂ (borelExtension Φ (truncation a n) x)
      (borelExtension Φ (truncation b n) x)) atTop
      (𝓝 (((∫ t, a t * b t ∂spectralMeasure Φ x : ℝ) : ℂ))) := by
    have hn : ∀ n, inner ℂ (borelExtension Φ (truncation a n) x)
        (borelExtension Φ (truncation b n) x)
        = ((∫ t, truncation a n t * truncation b n t ∂spectralMeasure Φ x : ℝ) : ℂ) := fun n => by
      have hsym : ∀ y z, inner ℂ (borelExtension Φ (truncation a n) y) z
          = inner ℂ y (borelExtension Φ (truncation a n) z) :=
        isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_borelExtension Φ _)
      rw [hsym, ← inner_conj_symm]
      change (starRingEnd ℂ) (inner ℂ ((borelExtension Φ (truncation a n)
        * borelExtension Φ (truncation b n)) x) x) = _
      rw [inner_borelExtension_mul_borelExtension_apply_self Φ (measurable_truncation ha n)
        (abs_truncation_le a n) (measurable_truncation hb n) (abs_truncation_le b n),
        Complex.conj_ofReal]
    simp_rw [hn]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have hint : Integrable (fun t => a t * b t) (spectralMeasure Φ x) :=
      (((integrable_sq_of_mem_unboundedDomain Φ ha hxa).add
        (integrable_sq_of_mem_unboundedDomain Φ hb hxb))).mono'
        (ha.mul hb).aestronglyMeasurable (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, Pi.add_apply, abs_mul]
          nlinarith [sq_nonneg (|a t| - |b t|), sq_abs (a t), sq_abs (b t), abs_nonneg (a t),
            abs_nonneg (b t)])
    exact tendsto_integral_of_dominated_convergence (fun t => |a t * b t|)
      (fun n => ((measurable_truncation ha n).mul
        (measurable_truncation hb n)).aestronglyMeasurable)
      hint.abs
      (fun n => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (abs_truncation_le_abs a n t) (abs_truncation_le_abs b n t)
          (abs_nonneg _) (abs_nonneg _))
      (Eventually.of_forall fun t => (tendsto_truncation a t).mul (tendsto_truncation b t))
  exact tendsto_nhds_unique h1 h2

theorem mem_unboundedDomain_neg {f : X → ℝ} (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) : x ∈ unboundedDomain Φ (-f) := by
  rw [mem_unboundedDomain_iff Φ (by exact hf.neg : Measurable (-f))]
  rw [mem_unboundedDomain_iff Φ hf] at hx
  simpa only [Pi.neg_apply, neg_sq] using hx

/-- `Ψ(-f) x = -Ψ(f) x`. -/
theorem unboundedExtension_neg_apply {f : X → ℝ} (hf : Measurable f) {x : H}
    (hx : x ∈ unboundedDomain Φ f) :
    unboundedExtension Φ (-f) ⟨x, mem_unboundedDomain_neg Φ hf hx⟩
      = -unboundedExtension Φ f ⟨x, hx⟩ := by
  have htr : ∀ n, truncation (-f) n = -truncation f n := fun n => by
    funext t
    unfold truncation
    simp only [Pi.neg_apply, abs_neg]
    split_ifs <;> simp
  rw [unboundedExtension_apply]
  refine Tendsto.limUnder_eq ?_
  simp_rw [htr]
  have : ∀ n, borelExtension Φ (-truncation f n) x = -borelExtension Φ (truncation f n) x :=
    fun n => by
      rw [borelExtension_neg Φ (measurable_truncation hf n) ⟨n, abs_truncation_le f n⟩]; rfl
  simp_rw [this]
  exact (tendsto_borelExtension_truncation Φ hf ⟨x, hx⟩).neg

/-- A bounded Borel operator composed with the unbounded extension: `Φ~(k) (Ψ(f) x) = Ψ(k f) x`. -/
theorem borelExtension_unboundedExtension_apply {f k : X → ℝ} (hf : Measurable f)
    (hk : Measurable k) {c : ℝ} (hkc : ∀ t, |k t| ≤ c) (x : (unboundedExtension Φ f).domain) :
    borelExtension Φ k (unboundedExtension Φ f x)
      = unboundedExtension Φ (k * f) ⟨x, (unboundedExtension_apply_mem_unboundedDomain_iff Φ hf hk
          x).mp (mem_unboundedDomain_of_bounded Φ hk hkc _)⟩ := by
  rw [← unboundedExtension_apply_unboundedExtension_apply Φ hf hk x
    (mem_unboundedDomain_of_bounded Φ hk hkc _), unboundedExtension_apply_of_bounded Φ k hkc]

/-- The spectral measure of `Ψ(f) x` for complex `f`: `|f|² · μ_x`. -/
theorem spectralMeasure_complexExtension_apply {f : X → ℂ} (hf : Measurable f)
    (x : (complexExtension Φ f).domain) :
    spectralMeasure Φ (complexExtension Φ f x)
      = (spectralMeasure Φ x).withDensity (fun t => ENNReal.ofReal (‖f t‖ ^ 2)) := by
  have hre : Measurable fun t => (f t).re := Complex.measurable_re.comp hf
  have him : Measurable fun t => (f t).im := Complex.measurable_im.comp hf
  have h1 : (x : H) ∈ unboundedDomain Φ (fun t => (f t).re) := x.2.1
  have h2 : (x : H) ∈ unboundedDomain Φ (fun t => (f t).im) := x.2.2
  have hint : Integrable (fun t => ‖f t‖ ^ 2) (spectralMeasure Φ x) := by
    have := (integrable_sq_of_mem_unboundedDomain Φ hre h1).add
      (integrable_sq_of_mem_unboundedDomain Φ him h2)
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Complex.sq_norm, Complex.normSq_apply]
    ring
  ext s hs
  have hind : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator hs
  have hb1 := Set.abs_indicator_one_le s
  -- `‖E(s) Ψ(f) x‖² = ∫_s |f|² dμ_x`
  have hlim : ‖borelExtension Φ (s.indicator 1) (complexExtension Φ f x)‖ ^ 2
      = ∫ t in s, ‖f t‖ ^ 2 ∂spectralMeasure Φ (x : H) := by
    rw [complexExtension_apply]
    change ‖borelExtension Φ (s.indicator 1) (unboundedExtension Φ (fun t => (f t).re) ⟨x, h1⟩
      + Complex.I • unboundedExtension Φ (fun t => (f t).im) ⟨x, h2⟩)‖ ^ 2 = _
    have hu : (x : H) ∈ unboundedDomain Φ (s.indicator 1 * fun t => (f t).re) :=
      (unboundedExtension_apply_mem_unboundedDomain_iff Φ hre hind ⟨x, h1⟩).mp
        (mem_unboundedDomain_of_bounded Φ hind hb1 _)
    have hv : (x : H) ∈ unboundedDomain Φ (s.indicator 1 * fun t => (f t).im) :=
      (unboundedExtension_apply_mem_unboundedDomain_iff Φ him hind ⟨x, h2⟩).mp
        (mem_unboundedDomain_of_bounded Φ hind hb1 _)
    rw [map_add, map_smul, borelExtension_unboundedExtension_apply Φ hre hind hb1,
      borelExtension_unboundedExtension_apply Φ him hind hb1]
    change ‖unboundedExtension Φ (s.indicator 1 * fun t => (f t).re) ⟨x, hu⟩
      + Complex.I • unboundedExtension Φ (s.indicator 1 * fun t => (f t).im) ⟨x, hv⟩‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right,
      inner_unboundedExtension_apply Φ (a := s.indicator 1 * fun t => (f t).re)
        (b := s.indicator 1 * fun t => (f t).im) (hind.mul hre) (hind.mul him) hu hv,
      norm_smul, Complex.norm_I, one_mul,
      norm_sq_unboundedExtension_apply Φ (f := s.indicator 1 * fun t => (f t).re) (hind.mul hre),
      norm_sq_unboundedExtension_apply Φ (f := s.indicator 1 * fun t => (f t).im) (hind.mul him)]
    have hI : RCLike.re (Complex.I * ((∫ t, (s.indicator (1 : X → ℝ) * fun t => (f t).re) t
        * (s.indicator (1 : X → ℝ) * fun t => (f t).im) t ∂spectralMeasure Φ (x : H) : ℝ) : ℂ))
        = 0 := by simp
    rw [hI, mul_zero, add_zero]
    change ∫ t, _ ∂spectralMeasure Φ (x : H) + ∫ t, _ ∂spectralMeasure Φ (x : H) = _
    rw [← integral_add (integrable_sq_of_mem_unboundedDomain Φ
        (f := s.indicator 1 * fun t => (f t).re) (hind.mul hre) hu)
      (integrable_sq_of_mem_unboundedDomain Φ (f := s.indicator 1 * fun t => (f t).im)
        (hind.mul him) hv), ← integral_indicator hs]
    congr 1
    funext t
    classical
    by_cases ht : t ∈ s
    · simp [Set.indicator_of_mem ht, Complex.sq_norm, Complex.normSq_apply]; ring
    · simp [Set.indicator_of_notMem ht]
  rw [withDensity_apply _ hs, ← ofReal_measureReal, real_spectralMeasure_eq_norm_sq Φ hs, hlim,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall fun t => sq_nonneg _)]

theorem unboundedExtension_congr {f g : X → ℝ} (h : f = g) {x : H} (hx : x ∈ unboundedDomain Φ f) :
    unboundedExtension Φ f ⟨x, hx⟩ = unboundedExtension Φ g ⟨x, h ▸ hx⟩ := by
  subst h; rfl

theorem complexExtension_congr {f g : X → ℂ} (h : f = g) {x : H}
    (hx : x ∈ (complexExtension Φ f).domain) :
    complexExtension Φ f ⟨x, hx⟩ = complexExtension Φ g ⟨x, h ▸ hx⟩ := by
  subst h; rfl

theorem mem_unboundedDomain_sub {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ unboundedDomain Φ f) (hxg : x ∈ unboundedDomain Φ g) :
    x ∈ unboundedDomain Φ (f - g) := by
  rw [sub_eq_add_neg]
  exact mem_unboundedDomain_add Φ hf (by exact hg.neg) hxf (mem_unboundedDomain_neg Φ hg hxg)

theorem unboundedExtension_sub_apply {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ unboundedDomain Φ f) (hxg : x ∈ unboundedDomain Φ g) :
    unboundedExtension Φ (f - g) ⟨x, mem_unboundedDomain_sub Φ hf hg hxf hxg⟩
      = unboundedExtension Φ f ⟨x, hxf⟩ - unboundedExtension Φ g ⟨x, hxg⟩ := by
  rw [unboundedExtension_congr Φ (sub_eq_add_neg f g),
    unboundedExtension_add_apply Φ hf (by exact hg.neg) hxf (mem_unboundedDomain_neg Φ hg hxg),
    unboundedExtension_neg_apply Φ hg hxg, sub_eq_add_neg]

/-- `Ψ(f) x ∈ D(Ψ(g)) ↔ x ∈ D(Ψ(g f))` for complex `f`, `g`. -/
theorem complexExtension_apply_mem_domain_iff {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) (x : (complexExtension Φ f).domain) :
    complexExtension Φ f x ∈ (complexExtension Φ g).domain
      ↔ (x : H) ∈ (complexExtension Φ (g * f)).domain := by
  rw [mem_complexExtension_domain_iff Φ hg,
    mem_complexExtension_domain_iff Φ (by exact hg.mul hf : Measurable (g * f)),
    spectralMeasure_complexExtension_apply Φ hf x,
    lintegral_withDensity_eq_lintegral_mul _ (hf.norm.pow_const 2).ennreal_ofReal
      (hg.norm.pow_const 2).ennreal_ofReal]
  simp_rw [Pi.mul_apply, ← ENNReal.ofReal_mul (sq_nonneg _), norm_mul, mul_pow, mul_comm]

/-- Composition for the complex calculus:
`Ψ(g) (Ψ(f) x) = Ψ(g f) x` whenever `x ∈ D(Ψ(f))` and `Ψ(f) x ∈ D(Ψ(g))`. -/
theorem complexExtension_apply_complexExtension_apply {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) (x : (complexExtension Φ f).domain)
    (hx : complexExtension Φ f x ∈ (complexExtension Φ g).domain) :
    complexExtension Φ g ⟨_, hx⟩ = complexExtension Φ (g * f)
      ⟨x, (complexExtension_apply_mem_domain_iff Φ hf hg x).mp hx⟩ := by
  set u : X → ℝ := fun t => (f t).re with hu
  set v : X → ℝ := fun t => (f t).im with hv
  set p : X → ℝ := fun t => (g t).re with hp
  set q : X → ℝ := fun t => (g t).im with hq
  have hum : Measurable u := Complex.measurable_re.comp hf
  have hvm : Measurable v := Complex.measurable_im.comp hf
  have hpm : Measurable p := Complex.measurable_re.comp hg
  have hqm : Measurable q := Complex.measurable_im.comp hg
  have hxu : (x : H) ∈ unboundedDomain Φ u := x.2.1
  have hxv : (x : H) ∈ unboundedDomain Φ v := x.2.2
  -- `x ∈ D_{‖g f‖}`
  have hgf : (x : H) ∈ (complexExtension Φ (g * f)).domain :=
    (complexExtension_apply_mem_domain_iff Φ hf hg x).mp hx
  have hnm : Measurable fun t => ‖g t * f t‖ := (hg.mul hf).norm
  have hxn : (x : H) ∈ unboundedDomain Φ (fun t => ‖g t * f t‖) := by
    rw [mem_unboundedDomain_iff Φ hnm]
    rw [mem_complexExtension_domain_iff Φ (by exact hg.mul hf : Measurable (g * f))] at hgf
    exact hgf
  -- the four real products are dominated by `‖g f‖`
  have hdom : ∀ (a b : X → ℝ), (∀ t, |a t| ≤ ‖g t‖) → (∀ t, |b t| ≤ ‖f t‖) →
      ∀ t, |(a * b) t| ≤ ‖g t * f t‖ := fun a b ha hb t => by
    rw [Pi.mul_apply, abs_mul, norm_mul]
    exact mul_le_mul (ha t) (hb t) (abs_nonneg _) (norm_nonneg _)
  have hpb : ∀ t, |p t| ≤ ‖g t‖ := fun t => Complex.abs_re_le_norm _
  have hqb : ∀ t, |q t| ≤ ‖g t‖ := fun t => Complex.abs_im_le_norm _
  have hub : ∀ t, |u t| ≤ ‖f t‖ := fun t => Complex.abs_re_le_norm _
  have hvb : ∀ t, |v t| ≤ ‖f t‖ := fun t => Complex.abs_im_le_norm _
  have hpum : Measurable (p * u) := hpm.mul hum
  have hpvm : Measurable (p * v) := hpm.mul hvm
  have hqum : Measurable (q * u) := hqm.mul hum
  have hqvm : Measurable (q * v) := hqm.mul hvm
  have hpu : (x : H) ∈ unboundedDomain Φ (p * u) :=
    mem_unboundedDomain_of_abs_le Φ hpum hnm (hdom p u hpb hub) hxn
  have hpv : (x : H) ∈ unboundedDomain Φ (p * v) :=
    mem_unboundedDomain_of_abs_le Φ hpvm hnm (hdom p v hpb hvb) hxn
  have hqu : (x : H) ∈ unboundedDomain Φ (q * u) :=
    mem_unboundedDomain_of_abs_le Φ hqum hnm (hdom q u hqb hub) hxn
  have hqv : (x : H) ∈ unboundedDomain Φ (q * v) :=
    mem_unboundedDomain_of_abs_le Φ hqvm hnm (hdom q v hqb hvb) hxn
  -- `Ψ(u) x`, `Ψ(v) x` lie in `D_p` and `D_q`
  have hup : unboundedExtension Φ u ⟨x, hxu⟩ ∈ unboundedDomain Φ p :=
    (unboundedExtension_apply_mem_unboundedDomain_iff Φ hum hpm _).mpr hpu
  have hvp : unboundedExtension Φ v ⟨x, hxv⟩ ∈ unboundedDomain Φ p :=
    (unboundedExtension_apply_mem_unboundedDomain_iff Φ hvm hpm _).mpr hpv
  have huq : unboundedExtension Φ u ⟨x, hxu⟩ ∈ unboundedDomain Φ q :=
    (unboundedExtension_apply_mem_unboundedDomain_iff Φ hum hqm _).mpr hqu
  have hvq : unboundedExtension Φ v ⟨x, hxv⟩ ∈ unboundedDomain Φ q :=
    (unboundedExtension_apply_mem_unboundedDomain_iff Φ hvm hqm _).mpr hqv
  -- `Ψ(p) (Ψ(f) x) = Ψ(p u) x + i Ψ(p v) x` and likewise for `q`
  have hy : complexExtension Φ f x
      = unboundedExtension Φ u ⟨x, hxu⟩ + Complex.I • unboundedExtension Φ v ⟨x, hxv⟩ :=
    complexExtension_apply Φ f x
  have key : ∀ (r : X → ℝ) (hr : Measurable r)
      (hur : unboundedExtension Φ u ⟨x, hxu⟩ ∈ unboundedDomain Φ r)
      (hvr : unboundedExtension Φ v ⟨x, hxv⟩ ∈ unboundedDomain Φ r)
      (hm : complexExtension Φ f x ∈ unboundedDomain Φ r),
      unboundedExtension Φ r ⟨_, hm⟩
        = unboundedExtension Φ (r * u)
            ⟨x, (unboundedExtension_apply_mem_unboundedDomain_iff Φ hum hr _).mp hur⟩
          + Complex.I • unboundedExtension Φ (r * v)
            ⟨x, (unboundedExtension_apply_mem_unboundedDomain_iff Φ hvm hr _).mp hvr⟩ := by
    intro r hr hur hvr hm
    have : (⟨_, hm⟩ : (unboundedExtension Φ r).domain)
        = ⟨_, hur⟩ + Complex.I • ⟨_, hvr⟩ := Subtype.ext hy
    rw [this, LinearPMap.map_add, LinearPMap.map_smul,
      unboundedExtension_apply_unboundedExtension_apply Φ hum hr _ hur,
      unboundedExtension_apply_unboundedExtension_apply Φ hvm hr _ hvr]
  rw [complexExtension_apply, key p hpm hup hvp, key q hqm huq hvq, complexExtension_apply]
  -- regroup: `re (g f) = p u - q v`, `im (g f) = p v + q u`
  have hre : (fun t => ((g * f) t).re) = p * u - q * v := by
    funext t; simp [hp, hq, hu, hv, Complex.mul_re]
  have him : (fun t => ((g * f) t).im) = p * v + q * u := by
    funext t; simp [hp, hq, hu, hv, Complex.mul_im]
  change _ = unboundedExtension Φ (fun t => ((g * f) t).re) ⟨x, mem_unboundedDomain_re Φ hgf⟩
    + Complex.I • unboundedExtension Φ (fun t => ((g * f) t).im) ⟨x, mem_unboundedDomain_im Φ hgf⟩
  rw [unboundedExtension_congr Φ hre, unboundedExtension_congr Φ him,
    unboundedExtension_sub_apply Φ hpum hqvm hpu hqv,
    unboundedExtension_add_apply Φ hpvm hqum hpv hqu]
  simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-! ## The quadratic form of the complex calculus; bounded real factors -/

theorem unboundedExtension_zero_apply (x : (unboundedExtension Φ (0 : X → ℝ)).domain) :
    unboundedExtension Φ 0 x = 0 := by
  have h0 : borelExtension Φ (0 : X → ℝ) = 0 := by
    rw [show (0 : X → ℝ) = ⇑(0 : C(X, ℝ)) from rfl, borelExtension_coe, map_zero]
  rw [unboundedExtension_apply_of_bounded Φ 0 (c := 0) (fun t => by simp), h0]
  rfl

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

/-- Bounded complex functions have full domain. -/
theorem mem_complexExtension_domain_of_bounded {k : X → ℂ} (hk : Measurable k) {c : ℝ}
    (hkc : ∀ t, ‖k t‖ ≤ c) (x : H) : x ∈ (complexExtension Φ k).domain := by
  rw [mem_complexExtension_domain_iff Φ hk]
  refine lt_of_le_of_lt (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (hkc t) 2)) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Domination `‖g‖ ≤ ‖f‖` gives `D(Ψ(f)) ⊆ D(Ψ(g))`. -/
theorem mem_complexExtension_domain_of_norm_le {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hgf : ∀ t, ‖g t‖ ≤ ‖f t‖) {x : H}
    (hx : x ∈ (complexExtension Φ f).domain) : x ∈ (complexExtension Φ g).domain := by
  rw [mem_complexExtension_domain_iff Φ hf] at hx
  rw [mem_complexExtension_domain_iff Φ hg]
  exact lt_of_le_of_lt (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (hgf t) 2)) hx

/-- The complex extension of a real function is the real one. -/
theorem complexExtension_ofReal_apply (k : X → ℝ) {x : H}
    (hx : x ∈ (complexExtension Φ (fun t => (k t : ℂ))).domain) :
    complexExtension Φ (fun t => (k t : ℂ)) ⟨x, hx⟩
      = unboundedExtension Φ k ⟨x, mem_unboundedDomain_re Φ hx⟩ := by
  rw [complexExtension_apply]
  change unboundedExtension Φ (fun t => ((k t : ℂ)).re) ⟨x, mem_unboundedDomain_re Φ hx⟩
    + Complex.I • unboundedExtension Φ (fun t => ((k t : ℂ)).im)
      ⟨x, mem_unboundedDomain_im Φ hx⟩ = _
  have h0 : (fun t => ((k t : ℂ)).im) = 0 := by funext t; simp
  rw [unboundedExtension_congr Φ h0, unboundedExtension_zero_apply, smul_zero, add_zero]
  rfl

theorem unboundedDomain_zero : unboundedDomain Φ (0 : X → ℝ) = ⊤ := by
  ext x
  rw [mem_unboundedDomain_iff Φ (f := (0 : X → ℝ)) measurable_const]
  simp

/-- `complexExtension_ofReal_apply` as an equality of operators. -/
theorem complexExtension_ofReal (k : X → ℝ) :
    complexExtension Φ (fun t => (k t : ℂ)) = unboundedExtension Φ k := by
  refine LinearPMap.ext ?_ fun x hx _ => complexExtension_ofReal_apply Φ k hx
  rw [complexExtension_domain, show (fun t => ((k t : ℂ)).re) = k from by funext t; simp,
    show (fun t => ((k t : ℂ)).im) = (0 : X → ℝ) from by funext t; simp,
    unboundedDomain_zero, inf_top_eq]
  rfl

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem measurable_ofReal_comp {k : X → ℝ} (hk : Measurable k) :
    Measurable fun t => (k t : ℂ) := Complex.measurable_ofReal.comp hk

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem norm_ofReal_le {k : X → ℝ} {c : ℝ} (hkc : ∀ t, |k t| ≤ c) (t : X) :
    ‖(k t : ℂ)‖ ≤ c := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hkc t

/-- `Φ~(k) (Ψ(f) x) = Ψ(k f) x` for bounded real `k` and complex `f`. -/
theorem borelExtension_complexExtension_apply {f : X → ℂ} (hf : Measurable f) {k : X → ℝ}
    (hk : Measurable k) {c : ℝ} (hkc : ∀ t, |k t| ≤ c) (x : (complexExtension Φ f).domain) :
    borelExtension Φ k (complexExtension Φ f x)
      = complexExtension Φ ((fun t => (k t : ℂ)) * f)
          ⟨x, (complexExtension_apply_mem_domain_iff Φ hf (measurable_ofReal_comp hk) x).mp
            (mem_complexExtension_domain_of_bounded Φ (measurable_ofReal_comp hk)
              (norm_ofReal_le hkc) _)⟩ := by
  rw [← complexExtension_apply_complexExtension_apply Φ hf (measurable_ofReal_comp hk) x
    (mem_complexExtension_domain_of_bounded Φ (measurable_ofReal_comp hk) (norm_ofReal_le hkc) _),
    complexExtension_ofReal_apply Φ k, unboundedExtension_apply_of_bounded Φ k hkc]

/-! ## Linearity of the calculus -/

theorem mem_unboundedDomain_const_mul {f : X → ℝ} (hf : Measurable f) (r : ℝ) {x : H}
    (hx : x ∈ unboundedDomain Φ f) : x ∈ unboundedDomain Φ (r • f) := by
  rw [mem_unboundedDomain_iff Φ (hf.const_smul r)]
  rw [mem_unboundedDomain_iff Φ hf] at hx
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg r)]
  rw [lintegral_const_mul _ (hf.pow_const 2).ennreal_ofReal]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

/-- `Ψ(r f) x = r • Ψ(f) x` for a real scalar `r`. -/
theorem unboundedExtension_const_smul_apply {f : X → ℝ} (hf : Measurable f) (r : ℝ) {x : H}
    (hx : x ∈ unboundedDomain Φ f) :
    unboundedExtension Φ (r • f) ⟨x, mem_unboundedDomain_const_mul Φ hf r hx⟩
      = (r : ℂ) • unboundedExtension Φ f ⟨x, hx⟩ := by
  have habs : Measurable fun t => |r| * |f t| :=
    (continuous_abs.measurable.comp hf).const_mul |r|
  have hxabs : x ∈ unboundedDomain Φ (fun t => |r| * |f t|) := by
    have := mem_unboundedDomain_const_mul Φ hf r hx
    rw [mem_unboundedDomain_iff Φ (hf.const_smul r)] at this
    rw [mem_unboundedDomain_iff Φ habs]
    simpa only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs] using this
  -- `Φ~(r fₙ) x → Ψ(r f) x` (dominated by `|r| |f|`) and `Φ~(r fₙ) x = r Φ~(fₙ) x → r Ψ(f) x`
  have h1 := tendsto_unboundedExtension_of_dominated Φ (f := fun n => r • truncation f n)
    (f₀ := r • f) (h := fun t => |r| * |f t|)
    (fun n => (measurable_truncation hf n).const_smul r) habs
    (fun n t => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_truncation_le_abs f n t) (abs_nonneg r))
    (fun t => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (tendsto_truncation f t).const_mul r) hxabs
  have h2 : ∀ n, unboundedExtension Φ (r • truncation f n)
      ⟨x, mem_unboundedDomain_of_abs_le Φ ((measurable_truncation hf n).const_smul r) habs
        (fun t => by
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_truncation_le_abs f n t) (abs_nonneg r)) hxabs⟩
      = (r : ℂ) • borelExtension Φ (truncation f n) x := fun n => by
    rw [unboundedExtension_apply_of_bounded Φ _ (c := |r| * n) (fun t => by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_truncation_le f n t) (abs_nonneg r)),
      borelExtension_smul Φ (measurable_truncation hf n) ⟨n, abs_truncation_le f n⟩]
    change r • borelExtension Φ (truncation f n) x = _
    rw [Complex.coe_smul]
  simp_rw [h2] at h1
  have h3 : Tendsto (fun n => (r : ℂ) • borelExtension Φ (truncation f n) x) atTop
      (𝓝 ((r : ℂ) • unboundedExtension Φ f ⟨x, hx⟩)) :=
    (tendsto_borelExtension_truncation Φ hf ⟨x, hx⟩).const_smul _
  exact tendsto_nhds_unique h1 h3

/-! ### Linearity of the complex calculus -/

theorem mem_complexExtension_domain_add {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ (complexExtension Φ f).domain) (hxg : x ∈ (complexExtension Φ g).domain) :
    x ∈ (complexExtension Φ (f + g)).domain := by
  have hre : (fun t => ((f + g) t).re) = (fun t => (f t).re) + fun t => (g t).re := by
    funext t; simp
  have him : (fun t => ((f + g) t).im) = (fun t => (f t).im) + fun t => (g t).im := by
    funext t; simp
  refine ⟨?_, ?_⟩
  · change x ∈ unboundedDomain Φ (fun t => ((f + g) t).re)
    rw [hre]
    exact mem_unboundedDomain_add Φ (Complex.measurable_re.comp hf) (Complex.measurable_re.comp hg)
      hxf.1 hxg.1
  · change x ∈ unboundedDomain Φ (fun t => ((f + g) t).im)
    rw [him]
    exact mem_unboundedDomain_add Φ (Complex.measurable_im.comp hf) (Complex.measurable_im.comp hg)
      hxf.2 hxg.2

/-- Additivity of the complex calculus on `D(Ψ f) ∩ D(Ψ g)`. -/
theorem complexExtension_add_apply {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ (complexExtension Φ f).domain) (hxg : x ∈ (complexExtension Φ g).domain) :
    complexExtension Φ (f + g) ⟨x, mem_complexExtension_domain_add Φ hf hg hxf hxg⟩
      = complexExtension Φ f ⟨x, hxf⟩ + complexExtension Φ g ⟨x, hxg⟩ := by
  have hre : (fun t => ((f + g) t).re) = (fun t => (f t).re) + fun t => (g t).re := by
    funext t; simp
  have him : (fun t => ((f + g) t).im) = (fun t => (f t).im) + fun t => (g t).im := by
    funext t; simp
  simp only [complexExtension_apply]
  change unboundedExtension Φ (fun t => ((f + g) t).re) ⟨x, _⟩
    + Complex.I • unboundedExtension Φ (fun t => ((f + g) t).im) ⟨x, _⟩
    = (unboundedExtension Φ (fun t => (f t).re) ⟨x, mem_unboundedDomain_re Φ hxf⟩
        + Complex.I • unboundedExtension Φ (fun t => (f t).im) ⟨x, mem_unboundedDomain_im Φ hxf⟩)
      + (unboundedExtension Φ (fun t => (g t).re) ⟨x, mem_unboundedDomain_re Φ hxg⟩
        + Complex.I • unboundedExtension Φ (fun t => (g t).im) ⟨x, mem_unboundedDomain_im Φ hxg⟩)
  rw [unboundedExtension_congr Φ hre, unboundedExtension_congr Φ him,
    unboundedExtension_add_apply Φ (f := fun t => (f t).re) (g := fun t => (g t).re)
      (Complex.measurable_re.comp hf) (Complex.measurable_re.comp hg) hxf.1 hxg.1,
    unboundedExtension_add_apply Φ (f := fun t => (f t).im) (g := fun t => (g t).im)
      (Complex.measurable_im.comp hf) (Complex.measurable_im.comp hg) hxf.2 hxg.2, smul_add]
  abel

theorem mem_complexExtension_domain_const_smul {f : X → ℂ} (hf : Measurable f) (c : ℂ) {x : H}
    (hx : x ∈ (complexExtension Φ f).domain) : x ∈ (complexExtension Φ (c • f)).domain := by
  rw [mem_complexExtension_domain_iff Φ (hf.const_smul c)]
  rw [mem_complexExtension_domain_iff Φ hf] at hx
  simp_rw [Pi.smul_apply, norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul _ (hf.norm.pow_const 2).ennreal_ofReal]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

/-- Homogeneity of the complex calculus: `Ψ(c f) x = c • Ψ(f) x`. -/
theorem complexExtension_const_smul_apply {f : X → ℂ} (hf : Measurable f) (c : ℂ) {x : H}
    (hx : x ∈ (complexExtension Φ f).domain) :
    complexExtension Φ (c • f) ⟨x, mem_complexExtension_domain_const_smul Φ hf c hx⟩
      = c • complexExtension Φ f ⟨x, hx⟩ := by
  set u : X → ℝ := fun t => (f t).re with hu
  set v : X → ℝ := fun t => (f t).im with hv
  have hum : Measurable u := Complex.measurable_re.comp hf
  have hvm : Measurable v := Complex.measurable_im.comp hf
  have hxu : x ∈ unboundedDomain Φ u := hx.1
  have hxv : x ∈ unboundedDomain Φ v := hx.2
  have hre : (fun t => ((c • f) t).re) = c.re • u - c.im • v := by
    funext t; simp [hu, hv, Complex.mul_re]
  have him : (fun t => ((c • f) t).im) = c.re • v + c.im • u := by
    funext t; simp [hu, hv, Complex.mul_im]
  rw [complexExtension_apply]
  change unboundedExtension Φ (fun t => ((c • f) t).re) ⟨x, _⟩
    + Complex.I • unboundedExtension Φ (fun t => ((c • f) t).im) ⟨x, _⟩ = _
  rw [unboundedExtension_congr Φ hre, unboundedExtension_congr Φ him,
    unboundedExtension_sub_apply Φ (hum.const_smul _) (hvm.const_smul _)
      (mem_unboundedDomain_const_mul Φ hum _ hxu) (mem_unboundedDomain_const_mul Φ hvm _ hxv),
    unboundedExtension_add_apply Φ (hvm.const_smul _) (hum.const_smul _)
      (mem_unboundedDomain_const_mul Φ hvm _ hxv) (mem_unboundedDomain_const_mul Φ hum _ hxu),
    unboundedExtension_const_smul_apply Φ hum c.re hxu,
    unboundedExtension_const_smul_apply Φ hvm c.im hxv,
    unboundedExtension_const_smul_apply Φ hvm c.re hxv,
    unboundedExtension_const_smul_apply Φ hum c.im hxu, complexExtension_apply]
  change _ = c • (unboundedExtension Φ u ⟨x, hxu⟩ + Complex.I • unboundedExtension Φ v ⟨x, hxv⟩)
  have hc : c = (c.re : ℂ) + Complex.I * c.im := by
    rw [mul_comm]; exact (Complex.re_add_im c).symm
  conv_rhs => rw [hc]
  simp only [smul_add, add_smul, smul_smul, mul_comm Complex.I]
  rw [show ((c.re : ℂ) + c.im * Complex.I) * Complex.I = c.re * Complex.I - c.im by
    ring_nf; rw [Complex.I_sq]; ring, sub_smul, sub_eq_add_neg, sub_eq_add_neg]
  abel

theorem mem_complexExtension_domain_const (c : ℂ) (x : H) :
    x ∈ (complexExtension Φ (fun _ => c)).domain :=
  mem_complexExtension_domain_of_bounded Φ measurable_const (c := ‖c‖) (fun _ => le_rfl) x

/-- `Ψ(c) x = c • x` for a constant `c`. -/
theorem complexExtension_const_apply (c : ℂ) (x : H) :
    complexExtension Φ (fun _ => c) ⟨x, mem_complexExtension_domain_const Φ c x⟩ = c • x := by
  have hfun : (fun _ : X => c) = c • fun _ : X => ((1 : ℝ) : ℂ) := by funext t; simp
  have hone : borelExtension Φ (fun _ : X => (1 : ℝ)) = 1 := by
    rw [show (fun _ : X => (1 : ℝ)) = ⇑(1 : C(X, ℝ)) from rfl, borelExtension_coe, map_one]
  have h1 : ∀ h, complexExtension Φ (fun _ : X => ((1 : ℝ) : ℂ)) ⟨x, h⟩ = x := fun h => by
    rw [complexExtension_ofReal_apply Φ (fun _ => 1), unboundedExtension_apply_of_bounded Φ _
      (c := 1) (fun _ => by simp), hone]
    rfl
  rw [complexExtension_congr Φ hfun, complexExtension_const_smul_apply Φ measurable_const c
    (mem_complexExtension_domain_const Φ _ x), h1]

theorem integrable_norm_sq_of_mem_complexExtension_domain {f : X → ℂ} (hf : Measurable f)
    {x : H} (hx : x ∈ (complexExtension Φ f).domain) :
    Integrable (fun t => ‖f t‖ ^ 2) (spectralMeasure Φ x) :=
  ⟨(hf.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
      ((mem_complexExtension_domain_iff Φ hf).mp hx)⟩

/-- On a bounded complex function the complex extension is `Φ~(re k) + i Φ~(im k)`. -/
theorem complexExtension_apply_of_bounded (k : X → ℂ) {c : ℝ}
    (hkc : ∀ t, ‖k t‖ ≤ c) {x : H} (h : x ∈ (complexExtension Φ k).domain) :
    complexExtension Φ k ⟨x, h⟩
      = borelExtension Φ (fun t => (k t).re) x
        + Complex.I • borelExtension Φ (fun t => (k t).im) x := by
  rw [complexExtension_apply]
  change unboundedExtension Φ (fun t => (k t).re) ⟨x, mem_unboundedDomain_re Φ h⟩
    + Complex.I • unboundedExtension Φ (fun t => (k t).im) ⟨x, mem_unboundedDomain_im Φ h⟩ = _
  rw [unboundedExtension_apply_of_bounded Φ _ (c := c)
      (fun t => (Complex.abs_re_le_norm _).trans (hkc t)),
    unboundedExtension_apply_of_bounded Φ _ (c := c)
      (fun t => (Complex.abs_im_le_norm _).trans (hkc t))]

theorem mem_complexExtension_domain_sub {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ (complexExtension Φ f).domain) (hxg : x ∈ (complexExtension Φ g).domain) :
    x ∈ (complexExtension Φ (f - g)).domain := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact mem_complexExtension_domain_add Φ hf (hg.const_smul _) hxf
    (mem_complexExtension_domain_const_smul Φ hg _ hxg)

theorem complexExtension_sub_apply {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {x : H} (hxf : x ∈ (complexExtension Φ f).domain) (hxg : x ∈ (complexExtension Φ g).domain) :
    complexExtension Φ (f - g) ⟨x, mem_complexExtension_domain_sub Φ hf hg hxf hxg⟩
      = complexExtension Φ f ⟨x, hxf⟩ - complexExtension Φ g ⟨x, hxg⟩ := by
  rw [complexExtension_congr Φ (show f - g = f + (-1 : ℂ) • g by rw [neg_one_smul, sub_eq_add_neg]),
    complexExtension_add_apply Φ hf (hg.const_smul _) hxf
      (mem_complexExtension_domain_const_smul Φ hg _ hxg),
    complexExtension_const_smul_apply Φ hg (-1) hxg, neg_one_smul, sub_eq_add_neg]

/-! ## The a.e. class of the symbol -/

/-- The domain depends only on the a.e. class of the symbol. -/
theorem unboundedDomain_congr_ae {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x : H, f =ᵐ[spectralMeasure Φ x] g) :
    unboundedDomain Φ f = unboundedDomain Φ g := by
  ext x
  rw [mem_unboundedDomain_iff Φ hf, mem_unboundedDomain_iff Φ hg,
    lintegral_congr_ae (by filter_upwards [h x] with t ht; rw [ht])]

/-- The unbounded calculus sees only the a.e. class of its symbol.

The descent of `borelExtension_congr_ae` to unbounded symbols and the statement that the
*unbounded* calculus too is a function on a.e. classes rather than on functions.  It is the layer
no algebra-level functional calculus reaches — an unbounded operator is not an element of the
algebra — so this is where the fact is worth the most. -/
theorem unboundedExtension_congr_ae {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x : H, f =ᵐ[spectralMeasure Φ x] g) :
    unboundedExtension Φ f = unboundedExtension Φ g := by
  refine LinearPMap.ext (unboundedDomain_congr_ae Φ hf hg h) fun x hx hy => ?_
  simp only [unboundedExtension_apply]
  refine congrArg (limUnder atTop) (funext fun n => ?_)
  refine congrArg (fun T : H →L[ℂ] H => T x) (borelExtension_congr_ae Φ
    (measurable_truncation hf n) ⟨n, abs_truncation_le f n⟩
    (measurable_truncation hg n) ⟨n, abs_truncation_le g n⟩ fun y => ?_)
  filter_upwards [h y] with t ht
  simp only [truncation, ht]

section ChangeOfMeasure

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem unboundedDomain_comp (e : C(X, Y)) {f : Y → ℝ} (hf : Measurable f) :
    unboundedDomain (Φ.comp (e.compStarAlgHom' ℝ ℝ)) f = unboundedDomain Φ (f ∘ e) := by
  ext x
  rw [mem_unboundedDomain_iff _ hf, mem_unboundedDomain_iff Φ (hf.comp e.continuous.measurable),
    spectralMeasure_comp Φ e x,
    lintegral_map (hf.pow_const 2).ennreal_ofReal e.continuous.measurable]
  exact Iff.rfl

/-- The change of measure principle for the unbounded calculus
([Rudin, *Functional Analysis*, 13.28][rudin1991functional]). -/
theorem unboundedExtension_comp (e : C(X, Y)) {f : Y → ℝ} (hf : Measurable f) :
    (Φ.comp (e.compStarAlgHom' ℝ ℝ)).unboundedExtension f = Φ.unboundedExtension (f ∘ e) := by
  refine LinearPMap.ext (unboundedDomain_comp Φ e hf) ?_
  intro x hx hy
  simp only [unboundedExtension_apply]
  exact congrArg (limUnder atTop) (funext fun n => by
    rw [borelExtension_comp Φ e (measurable_truncation hf n) ⟨n, abs_truncation_le f n⟩]
    rfl)

theorem complexExtension_comp (e : C(X, Y)) {f : Y → ℂ} (hf : Measurable f) :
    (Φ.comp (e.compStarAlgHom' ℝ ℝ)).complexExtension f = Φ.complexExtension (f ∘ e) := by
  simp only [complexExtension,
    unboundedExtension_comp Φ e (f := fun t => (f t).re) (Complex.measurable_re.comp hf),
    unboundedExtension_comp Φ e (f := fun t => (f t).im) (Complex.measurable_im.comp hf)]
  rfl

end ChangeOfMeasure

end StarAlgHom
