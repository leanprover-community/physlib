/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.UnboundedExtension
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SpectralResolution
public import Physlib.Mathematics.ForMathlib.LinearPMap

/-!
# The complex unbounded Borel calculus: algebra, convergence and cores

General theory of `Φ.complexExtension` for a unital ⋆-representation
`Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H)` of the continuous functions on a compact metric space:
linearity in `f`, the composition law as an identity of partial operators, powers, dominated
convergence and cores ([Bourbaki, *Théories spectrales*, IV §3 Prop. 6 and §5 Prop. 5,
Prop. 6, Cor. 1][bourbaki2023spectral]).

Products are taken in the monoid of partial linear maps (`LinearPMap.compRestricted`), so
`Ψ(g) * Ψ(f) = Ψ(g f)` and `Ψ(f) ^ k = Ψ(f ^ k)` are equalities of operators, not inclusions.
A subspace `S ≤ D(Ψ f)` is a core (`LinearPMap.HasCore`) as soon as it absorbs the spectral
truncations `E(Aₙ) x`; in particular `D(Ψ g)` is a core of `Ψ(f)` whenever `‖f‖ ≤ 1 + ‖g‖`.

## Main results

* `StarAlgHom.complexExtension_congr_of_eqOn`,
  `StarAlgHom.mem_complexExtension_domain_of_norm_le_add`
* `StarAlgHom.complexExtension_mul_complexExtension`, `StarAlgHom.complexExtension_one`,
  `StarAlgHom.complexExtension_pow`
* `StarAlgHom.tendsto_complexExtension_of_dominated`,
  `StarAlgHom.tendsto_borelExtension_indicator_apply`
* `StarAlgHom.hasCore_complexExtension`, `StarAlgHom.hasCore_complexExtension_domain`,
  `StarAlgHom.hasCore_complexExtension_domain_of_norm_le_add`
* `StarAlgHom.boundedComplexCalculus`: the bounded operator of a bounded complex symbol, with
  multiplicativity, adjoint, norm bound, unitarity of unimodular symbols and strong continuity
* `StarAlgHom.complexExtension_boundedComplexCalculus_apply`: the bounded calculus preserves
  `D(Ψ f)` and commutes with `Ψ f`

## References

* [N. Bourbaki, *Théories spectrales*, IV §3 Prop. 6, §5 Prop. 5–6 and Cor. 1][bourbaki2023spectral]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/ComplexCalculus.lean`, with the author's permission.
-/

@[expose] public section

open Filter Topology MeasureTheory ContinuousLinearMap Function
open scoped ENNReal LinearPMap

namespace StarAlgHom

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H))

/-- Null-set congruence for bounded complex functions. -/
theorem complexExtension_congr_of_eqOn {f g : X → ℂ} (hf : Measurable f) {c : ℝ}
    (hfc : ∀ t, ‖f t‖ ≤ c) (hg : Measurable g) {d : ℝ} (hgc : ∀ t, ‖g t‖ ≤ d)
    {N : Set X} (hN : MeasurableSet N) (hEN : borelExtension Φ (N.indicator 1) = 0)
    (h : ∀ t ∉ N, f t = g t) {x : H} (hx : x ∈ (complexExtension Φ f).domain)
    (hx' : x ∈ (complexExtension Φ g).domain) :
    complexExtension Φ f ⟨x, hx⟩ = complexExtension Φ g ⟨x, hx'⟩ := by
  rw [complexExtension_apply_of_bounded Φ f hfc, complexExtension_apply_of_bounded Φ g hgc,
    borelExtension_congr_of_eqOn Φ (f := fun t => (f t).re) (g := fun t => (g t).re)
      (Complex.measurable_re.comp hf)
      ⟨c, fun t => (Complex.abs_re_le_norm _).trans (hfc t)⟩ (Complex.measurable_re.comp hg)
      ⟨d, fun t => (Complex.abs_re_le_norm _).trans (hgc t)⟩ hN hEN (fun t ht => by rw [h t ht]),
    borelExtension_congr_of_eqOn Φ (f := fun t => (f t).im) (g := fun t => (g t).im)
      (Complex.measurable_im.comp hf)
      ⟨c, fun t => (Complex.abs_im_le_norm _).trans (hfc t)⟩ (Complex.measurable_im.comp hg)
      ⟨d, fun t => (Complex.abs_im_le_norm _).trans (hgc t)⟩ hN hEN (fun t ht => by rw [h t ht])]

/-- `‖f‖ ≤ a + ‖g‖` pointwise gives `D(Ψ g) ⊆ D(Ψ f)`. -/
theorem mem_complexExtension_domain_of_norm_le_add {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) (a : ℝ) (hfg : ∀ t, ‖f t‖ ≤ a + ‖g t‖) {x : H}
    (hx : x ∈ (complexExtension Φ g).domain) : x ∈ (complexExtension Φ f).domain := by
  rw [mem_complexExtension_domain_iff Φ hg] at hx
  rw [mem_complexExtension_domain_iff Φ hf]
  calc ∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂spectralMeasure Φ x
      ≤ ∫⁻ t, ENNReal.ofReal (2 * a ^ 2) + ENNReal.ofReal (2 * ‖g t‖ ^ 2) ∂spectralMeasure Φ x := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖f t‖ ^ 2 ≤ (a + ‖g t‖) ^ 2 := by
          rw [← sq_abs (a + ‖g t‖)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hfg t).trans (le_abs_self _)) 2
        nlinarith [sq_nonneg (a - ‖g t‖)]
    _ = ENNReal.ofReal (2 * a ^ 2) * spectralMeasure Φ x Set.univ
          + 2 * ∫⁻ t, ENNReal.ofReal (‖g t‖ ^ 2) ∂spectralMeasure Φ x := by
        rw [lintegral_add_left measurable_const, lintegral_const]
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [lintegral_const_mul _ (hg.norm.pow_const 2).ennreal_ofReal]
        norm_num
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
          ENNReal.mul_lt_top (by simp) hx⟩

/-- The composition law as an equality of operators: `Ψ(g) Ψ(f) = Ψ(g f)` whenever
`D(Ψ(g f)) ⊆ D(Ψ f)` (with equality of domains). -/
theorem complexExtension_mul_complexExtension {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g)
    (hle : ∀ x, x ∈ (complexExtension Φ (g * f)).domain → x ∈ (complexExtension Φ f).domain) :
    complexExtension Φ g * complexExtension Φ f = complexExtension Φ (g * f) := by
  refine LinearPMap.ext ?_ ?_
  · ext x
    rw [LinearPMap.mul_def, LinearPMap.mem_compRestricted_domain_iff]
    constructor
    · rintro ⟨hx, hgx⟩
      exact (complexExtension_apply_mem_domain_iff Φ hf hg ⟨x, hx⟩).mp hgx
    · intro hx
      exact ⟨hle x hx, (complexExtension_apply_mem_domain_iff Φ hf hg ⟨x, hle x hx⟩).mpr hx⟩
  · intro x hx hx'
    change (complexExtension Φ g ∘ᵣ complexExtension Φ f) ⟨x, hx⟩ = _
    rw [LinearPMap.compRestricted_apply, complexExtension_apply_complexExtension_apply Φ hf hg]

/-- `Ψ(1) = 1`. -/
theorem complexExtension_one : complexExtension Φ (fun _ => (1 : ℂ)) = 1 := by
  refine LinearPMap.ext ?_ ?_
  · ext x
    simp only [LinearPMap.one_domain, Submodule.mem_top, iff_true]
    exact mem_complexExtension_domain_const Φ 1 x
  · intro x hx hx'
    rw [complexExtension_const_apply, one_smul]
    rfl

/-- Powers of the calculus: `Ψ(f) ^ k = Ψ(f ^ k)`. -/
theorem complexExtension_pow {f : X → ℂ} (hf : Measurable f) (k : ℕ) :
    complexExtension Φ f ^ k = complexExtension Φ (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (complexExtension_one Φ).symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, complexExtension_mul_complexExtension Φ hf
      (by exact hf.pow_const k : Measurable (f ^ k))]
    intro x hx
    refine mem_complexExtension_domain_of_norm_le_add Φ hf
      (by exact (hf.pow_const k).mul hf : Measurable (f ^ k * f)) 1 (fun t => ?_) hx
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
    rcases le_or_gt ‖f t‖ 1 with h | h
    · linarith [mul_nonneg (pow_nonneg (norm_nonneg (f t)) k) (norm_nonneg (f t))]
    · have : 1 ≤ ‖f t‖ ^ k := one_le_pow₀ h.le
      nlinarith [norm_nonneg (f t)]

theorem mem_unboundedDomain_norm_of_mem_complexExtension_domain {f : X → ℂ} (hf : Measurable f)
    {x : H} (hx : x ∈ (complexExtension Φ f).domain) :
    x ∈ unboundedDomain Φ (fun t => ‖f t‖) := by
  rw [mem_unboundedDomain_iff Φ hf.norm]
  rw [mem_complexExtension_domain_iff Φ hf] at hx
  exact hx

/-- Dominated convergence for the complex calculus: if `fₙ → f₀` pointwise with
`‖fₙ‖ ≤ ‖h‖`, then `Ψ(fₙ) x → Ψ(f₀) x` for every `x ∈ D(Ψ h)`. -/
theorem tendsto_complexExtension_of_dominated {f : ℕ → X → ℂ} {f₀ h : X → ℂ}
    (hfm : ∀ n, Measurable (f n)) (hh : Measurable h) (hdom : ∀ n t, ‖f n t‖ ≤ ‖h t‖)
    (hlim : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (f₀ t))) {x : H}
    (hx : x ∈ (complexExtension Φ h).domain) :
    Tendsto (fun n => complexExtension Φ (f n)
        ⟨x, mem_complexExtension_domain_of_norm_le Φ hh (hfm n) (hdom n) hx⟩) atTop
      (𝓝 (complexExtension Φ f₀ ⟨x, mem_complexExtension_domain_of_norm_le Φ hh
        (measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.mpr hlim))
        (fun t => le_of_tendsto ((hlim t).norm) (Eventually.of_forall fun n => hdom n t))
        hx⟩)) := by
  have hf₀ : Measurable f₀ := measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.mpr hlim)
  have hxh : x ∈ unboundedDomain Φ (fun t => ‖h t‖) :=
    mem_unboundedDomain_norm_of_mem_complexExtension_domain Φ hh hx
  have hre := tendsto_unboundedExtension_of_dominated Φ (f := fun n t => (f n t).re)
    (f₀ := fun t => (f₀ t).re) (h := fun t => ‖h t‖)
    (fun n => Complex.measurable_re.comp (hfm n)) hh.norm
    (fun n t => (Complex.abs_re_le_norm _).trans (hdom n t))
    (fun t => (Complex.continuous_re.tendsto _).comp (hlim t)) hxh
  have him := tendsto_unboundedExtension_of_dominated Φ (f := fun n t => (f n t).im)
    (f₀ := fun t => (f₀ t).im) (h := fun t => ‖h t‖)
    (fun n => Complex.measurable_im.comp (hfm n)) hh.norm
    (fun n t => (Complex.abs_im_le_norm _).trans (hdom n t))
    (fun t => (Complex.continuous_im.tendsto _).comp (hlim t)) hxh
  exact hre.add ((him.const_smul Complex.I))

/-- `Φ~(1_{Aₙ}) x → x` for an increasing sequence of Borel sets covering `X`. -/
theorem tendsto_borelExtension_indicator_apply {A : ℕ → Set X} (hAm : ∀ n, MeasurableSet (A n))
    (hmono : Monotone A) (hcover : ⋃ n, A n = Set.univ) (x : H) :
    Tendsto (fun n => borelExtension Φ ((A n).indicator 1) x) atTop (𝓝 x) := by
  have hone : borelExtension Φ (fun _ : X => (1 : ℝ)) = 1 := by
    rw [show (fun _ : X => (1 : ℝ)) = ⇑(1 : C(X, ℝ)) from rfl, borelExtension_coe, map_one]
  have := tendsto_borelExtension_apply Φ (g := fun n => (A n).indicator 1)
    (g₀ := fun _ => (1 : ℝ)) (c := 1) (fun n => measurable_one.indicator (hAm n))
    (fun n t => Set.abs_indicator_one_le _ t)
    (fun t => by
      have ht : ∃ n, t ∈ A n := by
        have : t ∈ ⋃ n, A n := by rw [hcover]; exact Set.mem_univ t
        simpa using this
      obtain ⟨n₀, hn₀⟩ := ht
      refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn => ?_
      rw [Set.indicator_of_mem (hmono hn hn₀)]
      rfl) x
  rw [hone] at this
  exact this

/-- On the range of a spectral projection `E(A)` the calculus of any `g` bounded on `A` is
defined: `E(A) x ∈ D(Ψ g)`. -/
theorem borelExtension_indicator_mem_complexExtension_domain {g : X → ℂ} (hg : Measurable g)
    {c : ℝ} {A : Set X} (hA : MeasurableSet A) (hbd : ∀ t ∈ A, ‖g t‖ ≤ c) (x : H) :
    borelExtension Φ (A.indicator 1) x ∈ (complexExtension Φ g).domain := by
  classical
  have hind : Measurable (A.indicator (1 : X → ℝ)) := measurable_one.indicator hA
  rw [mem_complexExtension_domain_iff Φ hg,
    spectralMeasure_borelExtension_apply Φ hind (Set.abs_indicator_one_le A),
    lintegral_withDensity_eq_lintegral_mul _ (hind.pow_const 2).ennreal_ofReal
      (hg.norm.pow_const 2).ennreal_ofReal]
  have hbound : ∀ t, (fun t => ENNReal.ofReal (A.indicator (1 : X → ℝ) t ^ 2)) t
      * ENNReal.ofReal (‖g t‖ ^ 2) ≤ ENNReal.ofReal (c ^ 2) := by
    intro t
    change ENNReal.ofReal (A.indicator (1 : X → ℝ) t ^ 2) * ENNReal.ofReal (‖g t‖ ^ 2)
      ≤ ENNReal.ofReal (c ^ 2)
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht]
      simp only [Pi.one_apply, one_pow, ENNReal.ofReal_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (g t), hbd t ht])
    · rw [Set.indicator_of_notMem ht]
      simp
  calc ∫⁻ t, (fun t => ENNReal.ofReal (A.indicator (1 : X → ℝ) t ^ 2)) t
        * ENNReal.ofReal (‖g t‖ ^ 2) ∂spectralMeasure Φ x
      ≤ ∫⁻ _, ENNReal.ofReal (c ^ 2) ∂spectralMeasure Φ x := lintegral_mono hbound
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Core criterion for the unbounded calculus: a subspace `S ≤ D(Ψ f)` containing every
`E(Aₙ) x` (`x ∈ D(Ψ f)`), for an increasing sequence of Borel sets covering `X`, is a core
of `Ψ(f)`. -/
theorem hasCore_complexExtension {f : X → ℂ} (hf : Measurable f)
    {A : ℕ → Set X} (hAm : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n, A n = Set.univ) {S : Submodule ℂ H} (hS : S ≤ (complexExtension Φ f).domain)
    (hSmem : ∀ x ∈ (complexExtension Φ f).domain, ∀ n,
      borelExtension Φ ((A n).indicator 1) x ∈ S) :
    (complexExtension Φ f).HasCore S := by
  classical
  refine ⟨hS, ?_⟩
  have hcl : (complexExtension Φ f).IsClosed := isClosed_complexExtension Φ hf
  have hgle : (complexExtension Φ f).domRestrict S ≤ complexExtension Φ f :=
    LinearPMap.domRestrict_le
  have hclosable : ((complexExtension Φ f).domRestrict S).IsClosable :=
    hcl.isClosable.leIsClosable hgle
  refine LinearPMap.eq_of_eq_graph ?_
  rw [← hclosable.graph_closure_eq_closure_graph]
  refine le_antisymm
    (Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hgle) hcl) ?_
  rintro p hp
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hp
  -- the truncations `E(Aₙ) x` lie in `S`, converge to `x` and their images converge
  set x : H := (y : H) with hxdef
  have hxD : x ∈ (complexExtension Φ f).domain := y.2
  set k : ℕ → X → ℝ := fun n => (A n).indicator 1 with hk
  have hkm : ∀ n, Measurable (k n) := fun n => measurable_one.indicator (hAm n)
  have hkb : ∀ n t, |k n t| ≤ 1 := fun n t => Set.abs_indicator_one_le _ t
  set kC : ℕ → X → ℂ := fun n t => ((k n t : ℝ) : ℂ) with hkC
  have hkCm : ∀ n, Measurable (kC n) := fun n => measurable_ofReal_comp (hkm n)
  have hkCb : ∀ n t, ‖kC n t‖ ≤ 1 := fun n t => norm_ofReal_le (hkb n) t
  have hfull : ∀ n, x ∈ (complexExtension Φ (kC n)).domain := fun n =>
    mem_complexExtension_domain_of_bounded Φ (hkCm n) (hkCb n) x
  have hprod : ∀ n, x ∈ (complexExtension Φ (f * kC n)).domain := fun n =>
    mem_complexExtension_domain_of_norm_le Φ hf (hf.mul (hkCm n)) (fun t => by
      change ‖f t * kC n t‖ ≤ ‖f t‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hkCb n t)) hxD
  have hmem : ∀ n, complexExtension Φ (kC n) ⟨x, hfull n⟩ ∈ (complexExtension Φ f).domain :=
    fun n => (complexExtension_apply_mem_domain_iff Φ (hkCm n) hf ⟨x, hfull n⟩).mpr (hprod n)
  have hval : ∀ n, complexExtension Φ (kC n) ⟨x, hfull n⟩ = borelExtension Φ (k n) x := fun n => by
    rw [complexExtension_ofReal_apply Φ (k n), unboundedExtension_apply_of_bounded Φ (k n) (hkb n)]
  have hSx : ∀ n, borelExtension Φ (k n) x ∈ S := fun n => hSmem x hxD n
  have hgraph : ∀ n, ((borelExtension Φ (k n) x,
      complexExtension Φ f ⟨borelExtension Φ (k n) x, hS (hSx n)⟩) : H × H)
      ∈ ((complexExtension Φ f).domRestrict S).graph := fun n =>
    (LinearPMap.mem_graph_iff _).mpr ⟨⟨borelExtension Φ (k n) x, ⟨hSx n, hS (hSx n)⟩⟩, rfl,
      LinearPMap.domRestrict_apply rfl⟩
  -- convergence of the pairs
  have h1 : Tendsto (fun n => borelExtension Φ (k n) x) atTop (𝓝 x) :=
    tendsto_borelExtension_indicator_apply Φ hAm hmono hcover x
  have h2 : Tendsto (fun n => complexExtension Φ f
      ⟨borelExtension Φ (k n) x, hS (hSx n)⟩) atTop (𝓝 (complexExtension Φ f ⟨x, hxD⟩)) := by
    have hcomp : ∀ n, complexExtension Φ f ⟨borelExtension Φ (k n) x, hS (hSx n)⟩
        = complexExtension Φ (f * kC n) ⟨x, hprod n⟩ := fun n => by
      rw [← complexExtension_apply_complexExtension_apply Φ (hkCm n) hf ⟨x, hfull n⟩ (hmem n)]
      congr 1
      exact Subtype.ext (hval n).symm
    simp_rw [hcomp]
    have hdom : ∀ n t, ‖(f * kC n) t‖ ≤ ‖f t‖ := fun n t => by
      change ‖f t * kC n t‖ ≤ ‖f t‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hkCb n t)
    have hlim : ∀ t, Tendsto (fun n => (f * kC n) t) atTop (𝓝 (f t)) := fun t => by
      have ht : ∃ n₀, t ∈ A n₀ := by
        have : t ∈ ⋃ n, A n := by rw [hcover]; exact Set.mem_univ t
        simpa using this
      obtain ⟨n₀, hn₀⟩ := ht
      refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn => ?_
      simp only [Pi.mul_apply, hkC, hk, Set.indicator_of_mem (hmono hn hn₀)]
      simp
    have := tendsto_complexExtension_of_dominated Φ (f := fun n => f * kC n) (f₀ := f) (h := f)
      (fun n => hf.mul (hkCm n)) hf hdom hlim hxD
    convert this using 2
  have hpair : Tendsto (fun n => ((borelExtension Φ (k n) x,
      complexExtension Φ f ⟨borelExtension Φ (k n) x, hS (hSx n)⟩) : H × H)) atTop
      (𝓝 (x, complexExtension Φ f ⟨x, hxD⟩)) := h1.prodMk_nhds h2
  have hlimit : ((x, complexExtension Φ f ⟨x, hxD⟩) : H × H)
      ∈ ((complexExtension Φ f).domRestrict S).graph.topologicalClosure :=
    mem_closure_of_tendsto hpair (Eventually.of_forall hgraph)
  have hpx : p = (x, complexExtension Φ f ⟨x, hxD⟩) := by
    refine Prod.ext hy1.symm ?_
    rw [← hy2]
  rw [hpx]
  exact hlimit

/-- Cores from domination (Bourbaki, *Théories spectrales*, IV §3 Prop. 6 (a)): if
`‖f‖ ≤ ‖h‖` then `D(Ψ h) ⊆ D(Ψ f)` and `D(Ψ h)` is a core of `Ψ(f)`. -/
theorem hasCore_complexExtension_domain {f h : X → ℂ} (hf : Measurable f) (hh : Measurable h)
    (hfh : ∀ t, ‖f t‖ ≤ ‖h t‖) :
    (complexExtension Φ f).HasCore (complexExtension Φ h).domain := by
  refine hasCore_complexExtension Φ hf (A := fun n => {t | ‖h t‖ ≤ n})
    (fun n => measurableSet_le hh.norm measurable_const)
    (fun m n hmn t ht => show ‖h t‖ ≤ (n : ℝ) from le_trans ht (by exact_mod_cast hmn))
    (Set.eq_univ_of_forall fun t => ?_)
    (fun x hx => mem_complexExtension_domain_of_norm_le Φ hh hf hfh hx) ?_
  · exact Set.mem_iUnion.mpr ⟨⌈‖h t‖⌉₊, show ‖h t‖ ≤ (⌈‖h t‖⌉₊ : ℝ) from Nat.le_ceil _⟩
  · intro x _ n
    exact borelExtension_indicator_mem_complexExtension_domain Φ hh
      (measurableSet_le hh.norm measurable_const) (fun t ht => ht) x

/-- Cores in Bourbaki's form (TS IV §5 Cor. 1 (e)): if `‖f‖ ≤ 1 + ‖g‖` then `D(Ψ g)` is a
core of `Ψ(f)`. -/
theorem hasCore_complexExtension_domain_of_norm_le_add {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) (hfg : ∀ t, ‖f t‖ ≤ 1 + ‖g t‖) :
    (complexExtension Φ f).HasCore (complexExtension Φ g).domain := by
  refine hasCore_complexExtension Φ hf (A := fun n => {t | ‖g t‖ ≤ n})
    (fun n => measurableSet_le hg.norm measurable_const)
    (fun m n hmn t ht => show ‖g t‖ ≤ (n : ℝ) from le_trans ht (by exact_mod_cast hmn))
    (Set.eq_univ_of_forall fun t => ?_)
    (fun x hx => mem_complexExtension_domain_of_norm_le_add Φ hf hg 1 hfg hx) ?_
  · exact Set.mem_iUnion.mpr ⟨⌈‖g t‖⌉₊, show ‖g t‖ ≤ (⌈‖g t‖⌉₊ : ℝ) from Nat.le_ceil _⟩
  · intro x _ n
    exact borelExtension_indicator_mem_complexExtension_domain Φ hg
      (measurableSet_le hg.norm measurable_const) (fun t ht => ht) x

/-! ## The bounded complex calculus as a family of operators -/

/-- The bounded operator of a bounded complex Borel symbol: `Φ~(re f) + i Φ~(im f)`.
Total: `0` off the bounded Borel functions. -/
noncomputable def boundedComplexCalculus (f : X → ℂ) : H →L[ℂ] H :=
  borelExtension Φ (fun t => (f t).re) + Complex.I • borelExtension Φ (fun t => (f t).im)

/-- On its domain of validity the bounded calculus is the complex unbounded extension. -/
theorem boundedComplexCalculus_apply {f : X → ℂ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ t, ‖f t‖ ≤ c) (y : H) :
    boundedComplexCalculus Φ f y = complexExtension Φ f
      ⟨y, mem_complexExtension_domain_of_bounded Φ hf hc y⟩ :=
  (complexExtension_apply_of_bounded Φ f hc _).symm

theorem boundedComplexCalculus_one : boundedComplexCalculus Φ (fun _ => (1 : ℂ)) = 1 := by
  have h1 : borelExtension Φ (fun _ : X => (1 : ℝ)) = 1 := by
    rw [show (fun _ : X => (1 : ℝ)) = ⇑(1 : C(X, ℝ)) from rfl, borelExtension_coe, map_one]
  have h0 : borelExtension Φ (fun _ : X => (0 : ℝ)) = 0 := borelExtension_zero Φ
  unfold boundedComplexCalculus
  simp only [Complex.one_re, Complex.one_im, h1, h0, smul_zero, add_zero]

/-- The bounded calculus is multiplicative. -/
theorem boundedComplexCalculus_mul {f g : X → ℂ} (hf : Measurable f) {c : ℝ}
    (hcf : ∀ t, ‖f t‖ ≤ c) (hg : Measurable g) {d : ℝ} (hcg : ∀ t, ‖g t‖ ≤ d) :
    boundedComplexCalculus Φ (f * g)
      = boundedComplexCalculus Φ f * boundedComplexCalculus Φ g := by
  ext y
  have hfg : ∀ t, ‖(f * g) t‖ ≤ c * d := fun t => by
    have h0 : (0 : ℝ) ≤ ‖g t‖ := norm_nonneg _
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hcf t) (hcg t) h0 ((norm_nonneg (f t)).trans (hcf t))
  have hmul : Measurable (f * g) := hf.mul hg
  have h1 : boundedComplexCalculus Φ (f * g) y = complexExtension Φ (f * g)
      ⟨y, mem_complexExtension_domain_of_bounded Φ hmul hfg y⟩ :=
    boundedComplexCalculus_apply Φ hmul hfg y
  change _ = boundedComplexCalculus Φ f (boundedComplexCalculus Φ g y)
  rw [h1, boundedComplexCalculus_apply Φ hg hcg, boundedComplexCalculus_apply Φ hf hcf,
    complexExtension_apply_complexExtension_apply Φ hg hf _
      (mem_complexExtension_domain_of_bounded Φ hf hcf _)]

/-- The Borel extension of a junk (non-measurable or unbounded) symbol is `0`. -/
theorem borelExtension_of_not (f : X → ℝ) (h : ¬ (Measurable f ∧ ∃ c, ∀ t, |f t| ≤ c)) :
    borelExtension Φ f = 0 := by
  rw [borelExtension, dite_eq_right h]

/-- The adjoint of the bounded calculus is the calculus of the conjugate. -/
theorem adjoint_boundedComplexCalculus (f : X → ℂ) :
    ContinuousLinearMap.adjoint (boundedComplexCalculus Φ f)
      = boundedComplexCalculus Φ (fun t => (starRingEnd ℂ) (f t)) := by
  unfold boundedComplexCalculus
  rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_smul,
    (isSelfAdjoint_borelExtension Φ _).star_eq, (isSelfAdjoint_borelExtension Φ _).star_eq,
    Complex.star_def, Complex.conj_I, neg_smul]
  have hre : (fun t => ((starRingEnd ℂ) (f t)).re) = fun t => (f t).re := by
    funext t; simp
  have him : (fun t => ((starRingEnd ℂ) (f t)).im) = fun t => -(f t).im := by
    funext t; simp
  rw [hre, him, show (fun t => -(f t).im) = -(fun t => (f t).im) from rfl]
  by_cases hm : Measurable fun t => (f t).im
  · by_cases hb : ∃ c, ∀ t, |(f t).im| ≤ c
    · rw [borelExtension_neg Φ hm hb, smul_neg, ← sub_eq_add_neg]
    · have h1 : borelExtension Φ (fun t => (f t).im) = 0 :=
        borelExtension_of_not Φ _ (fun h => hb h.2)
      have h2 : borelExtension Φ (-(fun t => (f t).im)) = 0 :=
        borelExtension_of_not Φ _ (fun h => hb (by
          obtain ⟨c, hc⟩ := h.2
          exact ⟨c, fun t => by simpa using hc t⟩))
      rw [h1, h2, smul_zero, neg_zero, add_zero]
  · have h1 : borelExtension Φ (fun t => (f t).im) = 0 :=
      borelExtension_of_not Φ _ (fun h => hm h.1)
    have h2 : borelExtension Φ (-(fun t => (f t).im)) = 0 :=
      borelExtension_of_not Φ _ (fun h => hm (by simpa using h.1.neg))
    rw [h1, h2, smul_zero, neg_zero, add_zero]

/-- `‖Φ(f)‖ ≤ sup ‖f‖`. -/
theorem norm_boundedComplexCalculus_le {f : X → ℂ} (hf : Measurable f) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ t, ‖f t‖ ≤ c) : ‖boundedComplexCalculus Φ f‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun y => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [boundedComplexCalculus_apply Φ hf hc, norm_sq_complexExtension_apply Φ hf, mul_pow]
  calc ∫ t, ‖f t‖ ^ 2 ∂spectralMeasure Φ y
      ≤ ∫ _, c ^ 2 ∂spectralMeasure Φ y :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
          (Eventually.of_forall fun t => pow_le_pow_left₀ (norm_nonneg _) (hc t) 2)
    _ = c ^ 2 * ‖y‖ ^ 2 := by
        rw [integral_const, smul_eq_mul, real_spectralMeasure_univ, mul_comm]

/-- A unimodular symbol gives a unitary operator. -/
theorem boundedComplexCalculus_mem_unitary {f : X → ℂ} (hf : Measurable f)
    (hc : ∀ t, ‖f t‖ = 1) : boundedComplexCalculus Φ f ∈ unitary (H →L[ℂ] H) := by
  have hb : ∀ t, ‖f t‖ ≤ 1 := fun t => (hc t).le
  have hconjm : Measurable fun t => (starRingEnd ℂ) (f t) := by
    exact continuous_star.measurable.comp hf
  have hcb : ∀ t, ‖(starRingEnd ℂ) (f t)‖ ≤ 1 := fun t => by
    rw [RCLike.norm_conj]; exact hb t
  have hone : (fun t => (starRingEnd ℂ) (f t)) * f = fun _ => (1 : ℂ) := by
    funext t
    rw [Pi.mul_apply, Complex.conj_mul', hc t]
    norm_num
  have hone' : f * (fun t => (starRingEnd ℂ) (f t)) = fun _ => (1 : ℂ) := by
    rw [mul_comm]; exact hone
  constructor
  · rw [ContinuousLinearMap.star_eq_adjoint, adjoint_boundedComplexCalculus,
      ← boundedComplexCalculus_mul Φ hconjm hcb hf hb, hone,
      boundedComplexCalculus_one]
  · rw [ContinuousLinearMap.star_eq_adjoint, adjoint_boundedComplexCalculus,
      ← boundedComplexCalculus_mul Φ hf hb hconjm hcb, hone',
      boundedComplexCalculus_one]

/-- Strong continuity of the bounded calculus under dominated pointwise convergence. -/
theorem tendsto_boundedComplexCalculus_apply {f : ℕ → X → ℂ} {f₀ : X → ℂ} {c : ℝ}
    (hfm : ∀ n, Measurable (f n)) (hc : ∀ n t, ‖f n t‖ ≤ c)
    (hlim : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (f₀ t))) (x : H) :
    Tendsto (fun n => boundedComplexCalculus Φ (f n) x) atTop
      (𝓝 (boundedComplexCalculus Φ f₀ x)) := by
  have hre := tendsto_borelExtension_apply Φ (g := fun n t => (f n t).re)
    (g₀ := fun t => (f₀ t).re) (c := c) (fun n => Complex.measurable_re.comp (hfm n))
    (fun n t => (Complex.abs_re_le_norm _).trans (hc n t))
    (fun t => (Complex.continuous_re.tendsto _).comp (hlim t)) x
  have him := tendsto_borelExtension_apply Φ (g := fun n t => (f n t).im)
    (g₀ := fun t => (f₀ t).im) (c := c) (fun n => Complex.measurable_im.comp (hfm n))
    (fun n t => (Complex.abs_im_le_norm _).trans (hc n t))
    (fun t => (Complex.continuous_im.tendsto _).comp (hlim t)) x
  exact hre.add (him.const_smul Complex.I)

/-- A bounded symbol does not enlarge the domain: `D(Ψ f) ⊆ D(Ψ (f g))` when `‖g‖ ≤ c`. -/
theorem mem_complexExtension_domain_mul_of_bounded {f g : X → ℂ} (hf : Measurable f)
    (hg : Measurable g) {c : ℝ} (hc : ∀ t, ‖g t‖ ≤ c) {x : H}
    (hx : x ∈ (complexExtension Φ f).domain) : x ∈ (complexExtension Φ (f * g)).domain := by
  rw [mem_complexExtension_domain_iff Φ hf] at hx
  rw [mem_complexExtension_domain_iff Φ (by exact hf.mul hg : Measurable (f * g))]
  calc ∫⁻ t, ENNReal.ofReal (‖(f * g) t‖ ^ 2) ∂spectralMeasure Φ x
      ≤ ∫⁻ t, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖f t‖ ^ 2) ∂spectralMeasure Φ x := by
        refine lintegral_mono fun t => ?_
        rw [← ENNReal.ofReal_mul (by positivity), Pi.mul_apply, norm_mul, mul_pow]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc t) 2)
          (by positivity)
    _ < ⊤ := by
        rw [lintegral_const_mul _ (by fun_prop)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

/-- The bounded calculus preserves the domain of the unbounded one. -/
theorem boundedComplexCalculus_apply_mem_complexExtension_domain {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) {c : ℝ} (hc : ∀ t, ‖g t‖ ≤ c) {x : H}
    (hx : x ∈ (complexExtension Φ f).domain) :
    boundedComplexCalculus Φ g x ∈ (complexExtension Φ f).domain := by
  rw [boundedComplexCalculus_apply Φ hg hc]
  rw [complexExtension_apply_mem_domain_iff Φ hg hf]
  exact mem_complexExtension_domain_mul_of_bounded Φ hf hg hc hx

/-- The bounded calculus commutes with the unbounded one:
`Ψ f (Φ(g) x) = Φ(g) (Ψ f x)` for `x ∈ D(Ψ f)` and bounded `g`. -/
theorem complexExtension_boundedComplexCalculus_apply {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) {c : ℝ} (hc : ∀ t, ‖g t‖ ≤ c) {x : H}
    (hx : x ∈ (complexExtension Φ f).domain) :
    complexExtension Φ f
        ⟨boundedComplexCalculus Φ g x,
          boundedComplexCalculus_apply_mem_complexExtension_domain Φ hf hg hc hx⟩
      = boundedComplexCalculus Φ g (complexExtension Φ f ⟨x, hx⟩) := by
  have hfull := mem_complexExtension_domain_of_bounded Φ hg hc x
  have hgx : complexExtension Φ g ⟨x, hfull⟩ ∈ (complexExtension Φ f).domain := by
    rw [← boundedComplexCalculus_apply Φ hg hc]
    exact boundedComplexCalculus_apply_mem_complexExtension_domain Φ hf hg hc hx
  have hfx : complexExtension Φ f ⟨x, hx⟩ ∈ (complexExtension Φ g).domain :=
    mem_complexExtension_domain_of_bounded Φ hg hc _
  have h1 : complexExtension Φ f ⟨boundedComplexCalculus Φ g x,
        boundedComplexCalculus_apply_mem_complexExtension_domain Φ hf hg hc hx⟩
      = complexExtension Φ f ⟨_, hgx⟩ := by
    congr 1
    exact Subtype.ext (boundedComplexCalculus_apply Φ hg hc x)
  rw [h1, complexExtension_apply_complexExtension_apply Φ hg hf ⟨x, hfull⟩ hgx,
    complexExtension_congr Φ (mul_comm f g),
    ← complexExtension_apply_complexExtension_apply Φ hf hg ⟨x, hx⟩ hfx,
    boundedComplexCalculus_apply Φ hg hc]

end StarAlgHom
