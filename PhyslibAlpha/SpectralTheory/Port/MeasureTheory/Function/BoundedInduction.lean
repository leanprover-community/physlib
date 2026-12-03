/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Induction on bounded Borel functions

On a pseudo-metric space with its Borel σ-algebra, the bounded Borel functions are generated from
the bounded continuous functions by real linear combinations and bounded pointwise limits:
`Measurable.induction_bounded`.  This is the functional form of the monotone class theorem, in
the shape used to extend constructions from continuous functions to Borel functions -- a Borel
functional calculus from a continuous one, a measure from its values on continuous functions.

Mathlib has the set-level π-λ theorem (`MeasurableSpace.induction_on_inter`), the approximation
of bounded strongly measurable functions by bounded simple functions
(`StronglyMeasurable.approxBounded`) and the simple-function induction (`SimpleFunc.induction`);
this principle is their composite, with the open sets reached from continuous functions through
`Metric.infDist`.

## Main results

* `Measurable.induction_bounded`, `eq_of_sequentiallyNormal`, `eq_of_agree_on_ofReal`

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/MeasureTheory/Function/BoundedInduction.lean`, with the author's permission.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Induction principle for bounded Borel functions on a pseudo-metric space: a predicate
holding for bounded continuous functions and closed under real linear combinations and under
bounded pointwise limits holds for every bounded Borel function.

Indicators of open sets are bounded limits of `min 1 (n · infDist (·, Uᶜ))`, the π-λ theorem
(`MeasurableSpace.induction_on_inter`) extends to all Borel indicators, `SimpleFunc.induction` to
simple functions and `StronglyMeasurable.approxBounded` to every bounded Borel function.

(`Min.min`/`Max.max` are written explicitly: inside a declaration named `Measurable.…` the bare
names resolve to the lemmas `Measurable.min`/`Measurable.max`.) -/
theorem Measurable.induction_bounded {P : (X → ℝ) → Prop}
    (h_cont : ∀ f : X →ᵇ ℝ, P f)
    (h_add : ∀ f g : X → ℝ, Measurable f → Measurable g → (∃ c, ∀ x, |f x| ≤ c) →
      (∃ c, ∀ x, |g x| ≤ c) → P f → P g → P (f + g))
    (h_smul : ∀ (f : X → ℝ) (r : ℝ), Measurable f → (∃ c, ∀ x, |f x| ≤ c) → P f → P (r • f))
    (h_lim : ∀ (f : ℕ → X → ℝ) (g : X → ℝ) (c : ℝ), (∀ n, Measurable (f n)) →
      (∀ n x, |f n x| ≤ c) → (∀ n, P (f n)) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → P g)
    {f : X → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) : P f := by
  -- the working class: bounded Borel functions satisfying `P`
  let Q : (X → ℝ) → Prop := fun f => Measurable f ∧ (∃ c, ∀ x, |f x| ≤ c) ∧ P f
  have Q_cont : ∀ f : X →ᵇ ℝ, Q f := fun f =>
    ⟨f.continuous.measurable, ⟨‖f‖, fun x => by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x⟩, h_cont f⟩
  have Q_add : ∀ f g, Q f → Q g → Q (f + g) := by
    rintro f g ⟨hfm, ⟨cf, hcf⟩, hfP⟩ ⟨hgm, ⟨cg, hcg⟩, hgP⟩
    exact ⟨hfm.add hgm, ⟨cf + cg, fun x => (abs_add_le _ _).trans (add_le_add (hcf x) (hcg x))⟩,
      h_add f g hfm hgm ⟨cf, hcf⟩ ⟨cg, hcg⟩ hfP hgP⟩
  have Q_smul : ∀ f (r : ℝ), Q f → Q (r • f) := by
    rintro f r ⟨hfm, ⟨cf, hcf⟩, hfP⟩
    exact ⟨hfm.const_smul r, ⟨|r| * cf, fun x => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hcf x) (abs_nonneg r)⟩, h_smul f r hfm ⟨cf, hcf⟩ hfP⟩
  have Q_lim : ∀ (f : ℕ → X → ℝ) (g : X → ℝ) (c : ℝ), (∀ n, Q (f n)) → (∀ n x, |f n x| ≤ c) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → Q g := by
    intro f g c hf hc hlim
    refine ⟨measurable_of_tendsto_metrizable (fun n => (hf n).1) (tendsto_pi_nhds.mpr hlim),
      ⟨c, fun x => le_of_tendsto (hlim x).abs (Eventually.of_forall fun n => hc n x)⟩,
      h_lim f g c (fun n => (hf n).1) hc (fun n => (hf n).2.2) hlim⟩
  have Q_const : ∀ r : ℝ, Q (fun _ => r) := fun r => Q_cont (BoundedContinuousFunction.const X r)
  -- indicators of open sets
  have Q_open : ∀ {U : Set X}, IsOpen U → Q (U.indicator 1) := by
    intro U hU
    by_cases hUc : Uᶜ = ∅
    · rw [Set.compl_empty_iff.mp hUc, Set.indicator_univ]
      exact Q_const 1
    · have hne : (Uᶜ).Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
      refine Q_lim (f := fun n x => Min.min 1 ((n : ℝ) * Metric.infDist x Uᶜ)) (g := U.indicator 1)
        (c := 1) (fun n => ?_) (fun n x => ?_) (fun x => ?_)
      · refine Q_cont (BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x => Min.min 1 ((n : ℝ) * Metric.infDist x Uᶜ))
          (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))) 1
          fun x => ?_)
        rw [Real.norm_eq_abs, abs_le]
        have h0 := le_min zero_le_one (mul_nonneg n.cast_nonneg
          (Metric.infDist_nonneg (s := Uᶜ) (x := x)))
        exact ⟨by linarith, min_le_left _ _⟩
      · rw [abs_le]
        exact ⟨by linarith [le_min zero_le_one (mul_nonneg n.cast_nonneg
          (Metric.infDist_nonneg (s := Uᶜ) (x := x)))], min_le_left _ _⟩
      · by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          have hpos : 0 < Metric.infDist x Uᶜ :=
            (Metric.infDist_pos_iff_notMem_closure hne).mp
              (by rw [hU.isClosed_compl.closure_eq]; exact fun h => h hx)
          refine tendsto_atTop_of_eventually_const (i₀ := ⌈1 / Metric.infDist x Uᶜ⌉₊)
            fun n hn => ?_
          have h1 : 1 / Metric.infDist x Uᶜ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
          rw [div_le_iff₀ hpos] at h1
          exact min_eq_left h1
        · rw [Set.indicator_of_notMem hx]
          have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
          simp only [h0, mul_zero, min_eq_right (zero_le_one' ℝ)]
          exact tendsto_const_nhds
  -- indicators of Borel sets (π-λ)
  have Q_ind : ∀ {s : Set X}, MeasurableSet s → Q (s.indicator 1) := by
    intro s hs
    refine MeasurableSpace.induction_on_inter (C := fun s _ => Q (s.indicator (1 : X → ℝ)))
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ s hs
    · simpa using Q_const 0
    · intro t ht
      exact Q_open ht
    · intro t _ ih
      have : tᶜ.indicator (1 : X → ℝ) = (fun _ => (1 : ℝ)) + (-1 : ℝ) • t.indicator 1 := by
        funext x
        by_cases hx : x ∈ t <;> simp [hx]
      rw [this]
      exact Q_add _ _ (Q_const 1) (Q_smul _ _ ih)
    · intro f hdisj _ ih
      have hfin : ∀ n, Q ((⋃ i ∈ Finset.range n, f i).indicator (1 : X → ℝ)) := by
        intro n
        induction n with
        | zero => simpa using Q_const 0
        | succ n ihn =>
          rw [Finset.range_add_one, Finset.set_biUnion_insert,
            Set.indicator_union_of_disjoint (Set.disjoint_iUnion₂_right.mpr fun i hi =>
              hdisj (Finset.mem_range.mp hi).ne')]
          exact Q_add _ _ (ih n) ihn
      refine Q_lim (f := fun n => (⋃ i ∈ Finset.range n, f i).indicator (1 : X → ℝ))
        (g := (⋃ i, f i).indicator 1) (c := 1) hfin (fun n x => ?_) (fun x => ?_)
      · classical
        rw [Set.indicator_apply]; split_ifs <;> simp
      · by_cases hx : x ∈ ⋃ i, f i
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
          rw [Set.indicator_of_mem hx]
          refine tendsto_atTop_of_eventually_const (i₀ := i₀ + 1) fun n hn => ?_
          rw [Set.indicator_of_mem]
          exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_range.mpr (by omega), hi₀⟩
        · rw [Set.indicator_of_notMem hx]
          refine tendsto_const_nhds.congr fun n => ?_
          rw [Set.indicator_of_notMem]
          exact fun h => hx (by
            obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.mp h
            exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  -- simple functions
  have Q_simple : ∀ s : SimpleFunc X ℝ, Q s := by
    intro s
    refine SimpleFunc.induction (motive := fun s => Q ⇑s) ?_ ?_ s
    · intro c t ht
      have : ⇑(SimpleFunc.piecewise t ht (SimpleFunc.const _ c) (SimpleFunc.const _ 0))
          = c • t.indicator (1 : X → ℝ) := by
        funext x
        by_cases hx : x ∈ t <;> simp [SimpleFunc.piecewise_apply, hx]
      rw [this]
      exact Q_smul _ _ (Q_ind ht)
    · intro f g _ hf hg
      rw [FunLike.coe_add]
      exact Q_add _ _ hf hg
  -- bounded Borel functions
  have hsm : StronglyMeasurable f := hf.stronglyMeasurable
  exact (Q_lim (f := fun n => hsm.approxBounded (Max.max c 0) n) (g := f) (c := Max.max c 0)
    (fun n => Q_simple _)
    (fun n x => by simpa [Real.norm_eq_abs] using hsm.norm_approxBounded_le (le_max_right c 0) n x)
    (fun x => hsm.tendsto_approxBounded_of_norm_le
      (by rw [Real.norm_eq_abs]; exact (hc x).trans (le_max_left _ _)))).2.2

/-! ### Uniqueness of a sequentially normal extension -/

section Uniqueness

variable {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [T2Space A]

/-- A sequentially normal linear extension from the bounded continuous functions to the bounded
Borel functions is unique.

Two maps that agree on `X →ᵇ ℝ`, are additive and `ℝ`-homogeneous on bounded measurable functions,
and carry uniformly bounded pointwise-convergent sequences to convergent nets, agree on every
bounded measurable function.

This is the Borel analogue of the Stone–Weierstrass uniqueness behind
`ContinuousMap.UniqueHom`: there, two *norm-continuous* homs agreeing on the identity agree
everywhere; here, continuity is replaced by sequential normality and Stone–Weierstrass by the
monotone class principle `Measurable.induction_bounded`. It is what makes a Borel functional
calculus a *calculus*: it is the ingredient a composition law `bfc (g ∘ f) a = bfc g (bfc f a)` is
proved from, by applying it to `h ↦ bfc (h ∘ f) a` and `h ↦ bfc h (bfc f a)` — both sequentially
normal in `h`. That application still needs the two to agree on *continuous* `h`, which is a
separate argument and not a consequence of this theorem.

Stated for real-valued functions, because that is the generality of
`Measurable.induction_bounded`. The complex case reduces to it by
`eq_of_agree_on_ofReal` below. -/
theorem eq_of_sequentiallyNormal {φ ψ : (X → ℝ) → A}
    (hcont : ∀ f : X →ᵇ ℝ, φ f = ψ f)
    (hφadd : ∀ f g : X → ℝ, Measurable f → Measurable g → (∃ c, ∀ x, |f x| ≤ c) →
      (∃ c, ∀ x, |g x| ≤ c) → φ (f + g) = φ f + φ g)
    (hψadd : ∀ f g : X → ℝ, Measurable f → Measurable g → (∃ c, ∀ x, |f x| ≤ c) →
      (∃ c, ∀ x, |g x| ≤ c) → ψ (f + g) = ψ f + ψ g)
    (hφsmul : ∀ (f : X → ℝ) (r : ℝ), Measurable f → (∃ c, ∀ x, |f x| ≤ c) → φ (r • f) = r • φ f)
    (hψsmul : ∀ (f : X → ℝ) (r : ℝ), Measurable f → (∃ c, ∀ x, |f x| ≤ c) → ψ (r • f) = r • ψ f)
    (hφlim : ∀ (f : ℕ → X → ℝ) (g : X → ℝ) (c : ℝ), (∀ n, Measurable (f n)) →
      (∀ n x, |f n x| ≤ c) → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      Tendsto (fun n => φ (f n)) atTop (𝓝 (φ g)))
    (hψlim : ∀ (f : ℕ → X → ℝ) (g : X → ℝ) (c : ℝ), (∀ n, Measurable (f n)) →
      (∀ n x, |f n x| ≤ c) → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      Tendsto (fun n => ψ (f n)) atTop (𝓝 (ψ g)))
    {f : X → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    φ f = ψ f := by
  refine Measurable.induction_bounded (P := fun f => φ f = ψ f) hcont ?_ ?_ ?_ hf hc
  · intro f g hfm hgm hfb hgb hf' hg'
    rw [hφadd f g hfm hgm hfb hgb, hψadd f g hfm hgm hfb hgb, hf', hg']
  · intro f r hfm hfb hf'
    rw [hφsmul f r hfm hfb, hψsmul f r hfm hfb, hf']
  · intro f g c hfm hfb hP hlim
    refine tendsto_nhds_unique (hφlim f g c hfm hfb hlim) ?_
    exact (hψlim f g c hfm hfb hlim).congr fun n => (hP n).symm


omit [PseudoMetricSpace X] [BorelSpace X] in
/-- The complex case reduces to the real one. Two maps that are additive and `ℂ`-homogeneous on
bounded measurable functions and agree on every real-valued one agree everywhere, by
`f = (re ∘ f) + I • (im ∘ f)`. -/
theorem eq_of_agree_on_ofReal {A : Type*} [AddCommGroup A] [Module ℂ A]
    {φ ψ : (X → ℂ) → A}
    (hre : ∀ g : X → ℝ, Measurable g → (∃ c, ∀ x, |g x| ≤ c) →
      φ (fun x => (g x : ℂ)) = ψ (fun x => (g x : ℂ)))
    (hφadd : ∀ f g : X → ℂ, Measurable f → Measurable g → (∃ c, ∀ x, ‖f x‖ ≤ c) →
      (∃ c, ∀ x, ‖g x‖ ≤ c) → φ (f + g) = φ f + φ g)
    (hψadd : ∀ f g : X → ℂ, Measurable f → Measurable g → (∃ c, ∀ x, ‖f x‖ ≤ c) →
      (∃ c, ∀ x, ‖g x‖ ≤ c) → ψ (f + g) = ψ f + ψ g)
    (hφsmul : ∀ (f : X → ℂ) (z : ℂ), Measurable f → (∃ c, ∀ x, ‖f x‖ ≤ c) → φ (z • f) = z • φ f)
    (hψsmul : ∀ (f : X → ℂ) (z : ℂ), Measurable f → (∃ c, ∀ x, ‖f x‖ ≤ c) → ψ (z • f) = z • ψ f)
    {f : X → ℂ} (hf : Measurable f) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) :
    φ f = ψ f := by
  have hre_m : Measurable fun x => (f x).re := by fun_prop
  have him_m : Measurable fun x => (f x).im := by fun_prop
  have hre_b : ∃ c', ∀ x, |(f x).re| ≤ c' :=
    ⟨c, fun x => (Complex.abs_re_le_norm (f x)).trans (hc x)⟩
  have him_b : ∃ c', ∀ x, |(f x).im| ≤ c' :=
    ⟨c, fun x => (Complex.abs_im_le_norm (f x)).trans (hc x)⟩
  set u : X → ℂ := fun x => (((f x).re : ℝ) : ℂ) with hu
  set v : X → ℂ := fun x => (((f x).im : ℝ) : ℂ) with hv
  have hum : Measurable u := by rw [hu]; fun_prop
  have hvm : Measurable v := by rw [hv]; fun_prop
  have hub : ∃ c', ∀ x, ‖u x‖ ≤ c' := by
    obtain ⟨c', hc'⟩ := hre_b
    exact ⟨c', fun x => by simpa [hu] using hc' x⟩
  have hvb : ∃ c', ∀ x, ‖v x‖ ≤ c' := by
    obtain ⟨c', hc'⟩ := him_b
    exact ⟨c', fun x => by simpa [hv] using hc' x⟩
  have hIvm : Measurable (Complex.I • v) := hvm.const_smul _
  have hIvb : ∃ c', ∀ x, ‖(Complex.I • v) x‖ ≤ c' := by
    obtain ⟨c', hc'⟩ := hvb
    exact ⟨c', fun x => by simpa [norm_smul] using hc' x⟩
  have hdecomp : f = u + Complex.I • v := by
    funext x
    simp only [hu, hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (f x)).symm
  rw [hdecomp, hφadd u (Complex.I • v) hum hIvm hub hIvb,
    hψadd u (Complex.I • v) hum hIvm hub hIvb,
    hφsmul v Complex.I hvm hvb, hψsmul v Complex.I hvm hvb,
    hre (fun x => (f x).re) hre_m hre_b, hre (fun x => (f x).im) him_m him_b]

end Uniqueness
