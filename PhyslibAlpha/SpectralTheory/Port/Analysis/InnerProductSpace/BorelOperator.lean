/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SpectralMeasure
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.WeakOperatorLimit
public import PhyslibAlpha.SpectralTheory.Port.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.Function.BoundedInduction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The bounded Borel functional calculus of a representation of `C(X)`

For a unital ⋆-representation `Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H)` on a compact metric space and
a bounded Borel function `f : X → ℝ`, `Φ.borelExtension f` is the unique self-adjoint operator
with quadratic form `⟪Φ~(f) x, x⟫ = ∫ f dμ_x` against the scalar spectral measures
([Rudin, *Functional Analysis*, 12.21–12.22][rudin1991functional]).  It is total (`0` off the
bounded Borel functions), extends `Φ`, is a unital ⋆-homomorphism of the bounded Borel
functions with `‖Φ~(f)‖ ≤ sup |f|` and is continuous from bounded pointwise convergence to the
weak operator topology.  Indicators give orthogonal projections.

## Implementation notes

The operator is produced by a monotone-class argument (`Measurable.induction_bounded`), so no
complex measures or vector-valued integration are involved.

## Main declarations

* `StarAlgHom.borelExtension`
* `StarAlgHom.inner_borelExtension_apply_self`, `StarAlgHom.borelExtension_coe`,
  `StarAlgHom.norm_borelExtension_le`, `StarAlgHom.tendsto_inner_borelExtension`
* `StarAlgHom.borelExtension_mul`, `StarAlgHom.isStarProjection_borelExtension_indicator`
* `StarAlgHom.borelExtension_congr_of_eqOn`, `StarAlgHom.borelExtension_indicator_eq_zero_iff`,
  `StarAlgHom.borelExtension_congr_ae`: the calculus sees only the a.e. class of its symbol
* `StarAlgHom.ae_eq_of_borelExtension_eq`: and it is faithful on those classes
* `StarAlgHom.norm_borelExtension_le_of_ae`: an a.e. bound on the symbol bounds the operator
* `StarAlgHom.le_norm_borelExtension_of_indicator_ne_zero`: and a non-null level set bounds it
  from below — together, the operator norm is the `Φ`-essential supremum of the symbol
* `StarAlgHom.eq_borelExtension_of_sequentiallyNormal` (uniqueness),
  `StarAlgHom.borelExtension_comp` (change of measure)
* `StarAlgHom.norm_sq_borelExtension_apply`, `StarAlgHom.spectralMeasure_borelExtension_apply`

## References

* [W. Rudin, *Functional Analysis*, 12.21–12.22 and 13.28][rudin1991functional]
* [N. Bourbaki, *Théories spectrales*, IV §5 no. 3][bourbaki2023spectral]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/BorelOperator.lean`, with the author's permission.
-/

@[expose] public section

open Filter Topology MeasureTheory CompactlySupported CompactlySupportedContinuousMap
open ContinuousLinearMap
open scoped BoundedContinuousFunction

/-- Indicators are bounded by `1`. -/
theorem Set.abs_indicator_one_le {α : Type*} (s : Set α) (t : α) :
    |s.indicator (1 : α → ℝ) t| ≤ 1 := by
  classical
  rw [Set.indicator_apply]; split_ifs <;> simp

namespace StarAlgHom

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H))

/-! ## The scalar measures: total mass and the zero vector -/

/-- The total mass of the scalar spectral measure is `‖x‖²`. -/
theorem real_spectralMeasure_univ (x : H) :
    (spectralMeasure Φ x).real Set.univ = ‖x‖ ^ 2 := by
  have h := integral_spectralMeasure Φ x (continuousMapEquiv (1 : C(X, ℝ)))
  simp only [Equiv.symm_apply_apply, map_one] at h
  rw [one_apply_eq_self, inner_self_eq_norm_sq] at h
  change ∫ _, (1 : ℝ) ∂spectralMeasure Φ x = _ at h
  rwa [integral_const, smul_eq_mul, mul_one] at h

/-- The scalar spectral measure of the zero vector is zero. -/
theorem spectralMeasure_zero : spectralMeasure Φ (0 : H) = 0 := by
  have h := real_spectralMeasure_univ Φ (0 : H)
  rw [norm_zero, zero_pow two_ne_zero, measureReal_eq_zero_iff] at h
  exact Measure.measure_univ_eq_zero.mp h

omit [CompleteSpace H] in
/-- The quadratic form of a real multiple of the identity. -/
theorem _root_.ContinuousLinearMap.re_inner_smul_one_apply_self (c : ℝ) (x : H) :
    RCLike.re (inner ℂ ((c • (1 : H →L[ℂ] H)) x) x) = c * ‖x‖ ^ 2 := by
  rw [_root_.smul_apply, one_apply_eq_self, ← inner_self_eq_norm_sq (𝕜 := ℂ) x,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul]

/-! ## Operators with prescribed quadratic form -/

/-- `f` *has a Borel operator* if some self-adjoint `T` has quadratic form `⟪T x, x⟫ = ∫ f dμ_x`
for every `x`. -/
def HasBorelOperator (f : X → ℝ) : Prop :=
  ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧
    ∀ x, inner ℂ (T x) x = ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ)

/-- An operator is determined by its quadratic form; two operators representing the same
function coincide. -/
theorem eq_of_forall_inner_eq_integral {f : X → ℝ}
    {T S : H →L[ℂ] H}
    (hT : ∀ x, inner ℂ (T x) x = ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ))
    (hS : ∀ x, inner ℂ (S x) x = ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ)) : T = S := by
  have h0 : ∀ x, inner ℂ ((T - S : H →L[ℂ] H) x) x = 0 := fun x => by
    rw [_root_.sub_apply, inner_sub_left, hT, hS, sub_self]
  have := (inner_map_self_eq_zero ((T - S : H →L[ℂ] H) : H →ₗ[ℂ] H)).mp h0
  exact sub_eq_zero.mp (coe_inj.mp this)

/-- The operator of a bounded function is bounded by the bound: its quadratic form is
`∫ f dμ_x`, of size at most `c ‖x‖²`, so `-c • 1 ≤ T ≤ c • 1`. -/
theorem norm_le_of_inner_eq_integral [Nontrivial H]
    {f : X → ℝ} {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hf : ∀ x, inner ℂ (T x) x = ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ))
    {c : ℝ} (hc : ∀ t, |f t| ≤ c) : ‖T‖ ≤ c := by
  have hq : ∀ x, |RCLike.re (inner ℂ (T x) x)| ≤ c * ‖x‖ ^ 2 := by
    intro x
    rw [hf]
    have hre : RCLike.re ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ)
        = ∫ t, f t ∂spectralMeasure Φ x := by simp
    rw [hre, ← real_spectralMeasure_univ Φ x, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact hc t)
  have hsa1 : ∀ r : ℝ, IsSelfAdjoint (r • (1 : H →L[ℂ] H)) :=
    fun r => (IsSelfAdjoint.all r).smul (.one _)
  refine hT.mem_Icc_algebraMap_iff_norm_le.mp ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.le_def, Algebra.algebraMap_eq_smul_one]
    refine ⟨isSelfAdjoint_iff_isSymmetric.mp (hT.sub (hsa1 _)), fun x => ?_⟩
    rw [reApplyInnerSelf_apply, _root_.sub_apply, inner_sub_left, map_sub,
      re_inner_smul_one_apply_self]
    have := (abs_le.mp (hq x)).1
    linarith
  · rw [ContinuousLinearMap.le_def, Algebra.algebraMap_eq_smul_one]
    refine ⟨isSelfAdjoint_iff_isSymmetric.mp ((hsa1 _).sub hT), fun x => ?_⟩
    rw [reApplyInnerSelf_apply, _root_.sub_apply, inner_sub_left, map_sub,
      re_inner_smul_one_apply_self]
    have := (abs_le.mp (hq x)).2
    linarith

/-- The quadratic form of the continuous functional calculus is the integral against the scalar
spectral measure. -/
theorem inner_apply_apply_self (f : C(X, ℝ)) (x : H) :
    inner ℂ (Φ f x) x = ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ) := by
  have hsym := isSelfAdjoint_iff_isSymmetric.mp (Φ.isSelfAdjoint_apply f)
  have h2 : ∀ y z, inner ℂ (Φ f y) z = inner ℂ y (Φ f z) := hsym
  have hreal : ((RCLike.re (inner ℂ x (Φ f x)) : ℝ) : ℂ)
      = inner ℂ x (Φ f x) :=
    RCLike.conj_eq_iff_re.mp (by rw [inner_conj_symm, h2])
  have h3 := integral_spectralMeasure Φ x (continuousMapEquiv f)
  simp only [Equiv.symm_apply_apply] at h3
  change (∫ t, f t ∂spectralMeasure Φ x) = _ at h3
  rw [h2 x x, ← hreal, h3]

/-- Continuous functions have Borel operators: the continuous functional calculus. -/
theorem hasBorelOperator_of_continuous (f : C(X, ℝ)) :
    HasBorelOperator Φ f :=
  ⟨Φ f, Φ.isSelfAdjoint_apply f, inner_apply_apply_self Φ f⟩

/-- A bounded pointwise limit of bounded Borel functions with Borel operators has a Borel
operator: the operators have a weak-operator limit. -/
theorem hasBorelOperator_of_tendsto
    {f : ℕ → X → ℝ} {g : X → ℝ} {c : ℝ} (hfm : ∀ n, Measurable (f n))
    (hc : ∀ n t, |f n t| ≤ c) (hf : ∀ n, HasBorelOperator Φ (f n))
    (hlim : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) : HasBorelOperator Φ g := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine ⟨0, IsSelfAdjoint.zero _, fun x => ?_⟩
    rw [Subsingleton.elim x 0, spectralMeasure_zero, integral_zero_measure]
    simp
  choose T hT hTf using hf
  have hnorm : ∀ n, ‖T n‖ ≤ c := fun n => norm_le_of_inner_eq_integral Φ (hT n) (hTf n) (hc n)
  have hquad : ∀ x, Tendsto (fun n => inner ℂ (T n x) x) atTop
      (𝓝 ((∫ t, g t ∂spectralMeasure Φ x : ℝ) : ℂ)) := by
    intro x
    simp_rw [hTf]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    exact tendsto_integral_of_dominated_convergence (fun _ => c)
      (fun n => (hfm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hc n t)
      (Eventually.of_forall hlim)
  obtain ⟨S, -, hS⟩ := exists_tendsto_inner_of_norm_le_of_tendsto_inner_self
    (Eventually.of_forall hnorm) (fun x => ⟨_, hquad x⟩)
  exact ⟨S, isSelfAdjoint_of_tendsto_inner hT hS, fun x => tendsto_nhds_unique (hS x x) (hquad x)⟩

/-- Sums of bounded Borel functions with Borel operators have Borel operators. -/
theorem HasBorelOperator.add {f g : X → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hfc : ∃ c, ∀ t, |f t| ≤ c)
    (hgc : ∃ c, ∀ t, |g t| ≤ c) (hf : HasBorelOperator Φ f) (hg : HasBorelOperator Φ g) :
    HasBorelOperator Φ (f + g) := by
  obtain ⟨T, hT, hTf⟩ := hf
  obtain ⟨S, hS, hSg⟩ := hg
  obtain ⟨cf, hcf⟩ := hfc
  obtain ⟨cg, hcg⟩ := hgc
  refine ⟨T + S, hT.add hS, fun x => ?_⟩
  rw [_root_.add_apply, inner_add_left, hTf, hSg]
  simp_rw [Pi.add_apply]
  rw [integral_add
    (Integrable.of_bound hfm.aestronglyMeasurable cf
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hcf t))
    (Integrable.of_bound hgm.aestronglyMeasurable cg
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hcg t)),
    Complex.ofReal_add]

/-- Real multiples of functions with Borel operators have Borel operators. -/
theorem HasBorelOperator.smul {f : X → ℝ}
    (hf : HasBorelOperator Φ f) (r : ℝ) : HasBorelOperator Φ (r • f) := by
  obtain ⟨T, hT, hTf⟩ := hf
  refine ⟨r • T, (IsSelfAdjoint.all r).smul hT, fun x => ?_⟩
  rw [_root_.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    RCLike.conj_ofReal, hTf]
  simp_rw [Pi.smul_apply, smul_eq_mul, integral_const_mul, Complex.ofReal_mul]
  rfl

/-- Every bounded Borel function has a Borel operator. -/
theorem hasBorelOperator_of_measurable {f : X → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ t, |f t| ≤ c) : HasBorelOperator Φ f :=
  hf.induction_bounded (P := HasBorelOperator Φ)
    (fun f => hasBorelOperator_of_continuous Φ f.toContinuousMap)
    (fun _ _ hfm hgm hfc hgc hf hg => hf.add Φ hfm hgm hfc hgc hg)
    (fun _ r _ _ hf => hf.smul Φ r)
    (fun _ _ _ hfm hc hf hlim => hasBorelOperator_of_tendsto Φ hfm hc hf hlim) hc

/-! ## The Borel functional calculus -/

open Classical in
/-- The Borel functional calculus of a self-adjoint operator: the unique self-adjoint
operator whose quadratic form is `∫ f dμ_x` for every `x`, for `f` bounded Borel on the spectrum;
`0` otherwise. -/
noncomputable def borelExtension (f : X → ℝ) : H →L[ℂ] H :=
  if h : Measurable f ∧ ∃ c, ∀ t, |f t| ≤ c then
    (hasBorelOperator_of_measurable Φ h.1 h.2.choose_spec).choose else 0

theorem borelExtension_of_not_measurable {f : X → ℝ} (h : ¬ Measurable f) :
    borelExtension Φ f = 0 := dite_eq_right fun hc => h hc.1

theorem borelExtension_of_not_bounded {f : X → ℝ} (h : ¬ ∃ c, ∀ t, |f t| ≤ c) :
    borelExtension Φ f = 0 := dite_eq_right fun hc => h hc.2

theorem isSelfAdjoint_borelExtension (f : X → ℝ) :
    IsSelfAdjoint (borelExtension Φ f) := by
  unfold borelExtension
  split_ifs with h
  · exact (hasBorelOperator_of_measurable Φ h.1 h.2.choose_spec).choose_spec.1
  · exact IsSelfAdjoint.zero _

/-- The defining property of the Borel calculus. -/
theorem inner_borelExtension_apply_self {f : X → ℝ}
    (hf : Measurable f) (hc : ∃ c, ∀ t, |f t| ≤ c) (x : H) :
    inner ℂ (borelExtension Φ f x) x = ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ) := by
  unfold borelExtension
  rw [dite_eq_left ⟨hf, hc⟩]
  exact (hasBorelOperator_of_measurable Φ hf (Exists.choose_spec hc)).choose_spec.2 x

/-- The Borel calculus is characterised by its quadratic form. -/
theorem borelExtension_eq_of_forall_inner_eq {f : X → ℝ}
    (hf : Measurable f) (hc : ∃ c, ∀ t, |f t| ≤ c) {T : H →L[ℂ] H}
    (hT : ∀ x, inner ℂ (T x) x = ((∫ t, f t ∂spectralMeasure Φ x : ℝ) : ℂ)) :
    borelExtension Φ f = T :=
  eq_of_forall_inner_eq_integral Φ (inner_borelExtension_apply_self Φ hf hc) hT

/-- On continuous functions the Borel calculus is the continuous functional calculus. -/
theorem borelExtension_coe (f : C(X, ℝ)) :
    borelExtension Φ f = Φ f := by
  obtain ⟨c, hc⟩ := (isCompact_univ.image_of_continuousOn
    f.continuous.continuousOn).isBounded.exists_norm_le
  exact borelExtension_eq_of_forall_inner_eq Φ f.continuous.measurable
    ⟨c, fun t => by simpa [Real.norm_eq_abs] using hc (f t) ⟨t, Set.mem_univ _, rfl⟩⟩
    (inner_apply_apply_self Φ f)

theorem norm_borelExtension_le [Nontrivial H] {f : X → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ t, |f t| ≤ c) : ‖borelExtension Φ f‖ ≤ c :=
  norm_le_of_inner_eq_integral Φ (isSelfAdjoint_borelExtension Φ f)
    (inner_borelExtension_apply_self Φ hf ⟨c, hc⟩) hc

theorem borelExtension_add {f g : X → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hfc : ∃ c, ∀ t, |f t| ≤ c)
    (hgc : ∃ c, ∀ t, |g t| ≤ c) :
    borelExtension Φ (f + g) = borelExtension Φ f + borelExtension Φ g := by
  obtain ⟨cf, hcf⟩ := hfc
  obtain ⟨cg, hcg⟩ := hgc
  refine borelExtension_eq_of_forall_inner_eq Φ (hfm.fun_add hgm)
    ⟨cf + cg, fun t => (abs_add_le _ _).trans (add_le_add (hcf t) (hcg t))⟩ fun x => ?_
  rw [_root_.add_apply, inner_add_left, inner_borelExtension_apply_self Φ hfm ⟨cf, hcf⟩,
    inner_borelExtension_apply_self Φ hgm ⟨cg, hcg⟩]
  rw [integral_add
    (Integrable.of_bound hfm.aestronglyMeasurable cf
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hcf t))
    (Integrable.of_bound hgm.aestronglyMeasurable cg
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hcg t)),
    Complex.ofReal_add]

theorem borelExtension_smul {f : X → ℝ} (hf : Measurable f)
    (hc : ∃ c, ∀ t, |f t| ≤ c) (r : ℝ) : borelExtension Φ (r • f) = r • borelExtension Φ f := by
  obtain ⟨c, hc⟩ := hc
  refine borelExtension_eq_of_forall_inner_eq Φ (hf.const_smul r)
    ⟨|r| * c, fun t => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hc t) (abs_nonneg r)⟩ fun x => ?_
  rw [_root_.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    RCLike.conj_ofReal, inner_borelExtension_apply_self Φ hf ⟨c, hc⟩]
  simp_rw [Pi.smul_apply, smul_eq_mul, integral_const_mul, Complex.ofReal_mul]
  rfl

/-- Weak-operator continuity of the Borel calculus: a bounded pointwise limit of bounded
Borel functions gives a weak-operator limit of the operators. -/
theorem tendsto_inner_borelExtension {f : ℕ → X → ℝ}
    {g : X → ℝ} {c : ℝ} (hfm : ∀ n, Measurable (f n)) (hc : ∀ n t, |f n t| ≤ c)
    (hlim : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) (x y : H) :
    Tendsto (fun n => inner ℂ (borelExtension Φ (f n) x) y) atTop
      (𝓝 (inner ℂ (borelExtension Φ g x) y)) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · simp [Subsingleton.elim x 0]
  have hnorm : ∀ n, ‖borelExtension Φ (f n)‖ ≤ c := fun n => norm_borelExtension_le Φ (hfm n) (hc n)
  have hgm : Measurable g :=
    measurable_of_tendsto_metrizable hfm (tendsto_pi_nhds.mpr hlim)
  have hgc : ∀ t, |g t| ≤ c := fun t =>
    le_of_tendsto ((hlim t).abs) (Eventually.of_forall fun n => hc n t)
  have hquad : ∀ x, Tendsto (fun n => inner ℂ (borelExtension Φ (f n) x) x) atTop
      (𝓝 ((∫ t, g t ∂spectralMeasure Φ x : ℝ) : ℂ)) := by
    intro x
    simp_rw [fun n => inner_borelExtension_apply_self Φ (hfm n) ⟨c, hc n⟩ x]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    exact tendsto_integral_of_dominated_convergence (fun _ => c)
      (fun n => (hfm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hc n t)
      (Eventually.of_forall hlim)
  obtain ⟨S, -, hS⟩ := exists_tendsto_inner_of_norm_le_of_tendsto_inner_self
    (Eventually.of_forall hnorm) (fun x => ⟨_, hquad x⟩)
  have hSg : borelExtension Φ g = S :=
    borelExtension_eq_of_forall_inner_eq Φ hgm ⟨c, hgc⟩ fun x =>
      tendsto_nhds_unique (hS x x) (hquad x)
  rw [hSg]
  exact hS x y

/-! ## Multiplicativity -/

/-- Bounded measurable functions are integrable against the (finite) scalar spectral measures. -/
theorem integrable_spectralMeasure_of_bound {f : X → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ t, |f t| ≤ c) (x : H) :
    Integrable f (spectralMeasure Φ x) :=
  Integrable.of_bound hf.aestronglyMeasurable c
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hc t)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Continuous functions on a compact space are bounded. -/
theorem exists_abs_le_of_continuous (g : C(X, ℝ)) : ∃ c, ∀ t, |g t| ≤ c :=
  ⟨‖BoundedContinuousFunction.mkOfCompact g‖, fun t => by
    simpa [Real.norm_eq_abs] using (BoundedContinuousFunction.mkOfCompact g).norm_coe_le_norm t⟩

/-- First pass: for bounded Borel `f` and continuous `g`,
`⟪(borelExtension f * cfcHom g) x, x⟫ = ∫ f g dμ_x`.  Linear in `borelExtension f`, so it passes to
weak-operator limits. -/
theorem inner_borelExtension_mul_apply_apply_self {f : X → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ t, |f t| ≤ c) (g : C(X, ℝ)) (x : H) :
    inner ℂ ((borelExtension Φ f * Φ g) x) x
      = ((∫ t, f t * g t ∂spectralMeasure Φ x : ℝ) : ℂ) := by
  obtain ⟨cg, hcg⟩ := exists_abs_le_of_continuous g
  revert x
  refine hf.induction_bounded (P := fun f => ∀ x, inner ℂ ((borelExtension Φ f * Φ g) x) x
    = ((∫ t, f t * g t ∂spectralMeasure Φ x : ℝ) : ℂ)) ?_ ?_ ?_ ?_ hc
  · intro f x
    rw [show (⇑f : X → ℝ) = ⇑f.toContinuousMap from rfl,
      borelExtension_coe Φ f.toContinuousMap, ← map_mul, inner_apply_apply_self]
    rfl
  · intro f₁ f₂ hf₁ hf₂ hc₁ hc₂ h₁ h₂ x
    obtain ⟨c₁, hc₁⟩ := hc₁
    obtain ⟨c₂, hc₂⟩ := hc₂
    rw [borelExtension_add Φ hf₁ hf₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩, add_mul, _root_.add_apply, inner_add_left,
      h₁ x, h₂ x, ← Complex.ofReal_add]
    congr 1
    have hi₁ : Integrable (fun t => f₁ t * g t) (spectralMeasure Φ x) :=
      integrable_spectralMeasure_of_bound Φ (hf₁.fun_mul g.continuous.measurable) (c := c₁ * cg)
        (fun t => by
          rw [abs_mul]
          exact mul_le_mul (hc₁ t) (hcg t) (abs_nonneg _) ((abs_nonneg _).trans (hc₁ t))) x
    have hi₂ : Integrable (fun t => f₂ t * g t) (spectralMeasure Φ x) :=
      integrable_spectralMeasure_of_bound Φ (hf₂.fun_mul g.continuous.measurable) (c := c₂ * cg)
        (fun t => by
          rw [abs_mul]
          exact mul_le_mul (hc₂ t) (hcg t) (abs_nonneg _) ((abs_nonneg _).trans (hc₂ t))) x
    simp_rw [Pi.add_apply, add_mul]
    exact (integral_add hi₁ hi₂).symm
  · intro f r hfm hfc h x
    rw [borelExtension_smul Φ hfm hfc r, smul_mul_assoc, _root_.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal, h x]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, Complex.ofReal_mul]
    rfl
  · intro f g' c' hfm hc' hP hlim x
    have h1 : Tendsto (fun n => inner ℂ ((borelExtension Φ (f n) * Φ g) x) x) atTop
        (𝓝 (inner ℂ ((borelExtension Φ g' * Φ g) x) x)) := by
      simp only [mul_apply_eq_comp]
      exact tendsto_inner_borelExtension Φ hfm hc' hlim (Φ g x) x
    have h2 : Tendsto (fun n => ((∫ t, f n t * g t ∂spectralMeasure Φ x : ℝ) : ℂ)) atTop
        (𝓝 ((∫ t, g' t * g t ∂spectralMeasure Φ x : ℝ) : ℂ)) := by
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      have : IsFiniteMeasure (spectralMeasure Φ x) := inferInstance
      exact tendsto_integral_of_dominated_convergence (fun _ => c' * cg)
        (fun n => ((hfm n).fun_mul g.continuous.measurable).aestronglyMeasurable)
        (integrable_const _)
        (fun n => Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hc' n t) (hcg t) (abs_nonneg _) ((abs_nonneg _).trans (hc' n t)))
        (Eventually.of_forall fun t => (hlim t).mul_const _)
    simp_rw [hP _ x] at h1
    exact tendsto_nhds_unique h1 h2

/-- Second pass: for bounded Borel `f` and `g`,
`⟪(borelExtension f * borelExtension g) x, x⟫ = ∫ f g dμ_x`.  After moving the self-adjoint
`borelExtension f` across the inner product the expression is linear in `borelExtension g`, so it
passes to weak-operator limits. -/
theorem inner_borelExtension_mul_borelExtension_apply_self {f g : X → ℝ}
    (hf : Measurable f) {cf : ℝ} (hcf : ∀ t, |f t| ≤ cf) (hg : Measurable g) {cg : ℝ}
    (hcg : ∀ t, |g t| ≤ cg) (x : H) :
    inner ℂ ((borelExtension Φ f * borelExtension Φ g) x) x
      = ((∫ t, f t * g t ∂spectralMeasure Φ x : ℝ) : ℂ) := by
  revert x
  refine hg.induction_bounded (P := fun g => ∀ x,
    inner ℂ ((borelExtension Φ f * borelExtension Φ g) x) x
      = ((∫ t, f t * g t ∂spectralMeasure Φ x : ℝ) : ℂ)) ?_ ?_ ?_ ?_ hcg
  · intro g x
    rw [show (⇑g : X → ℝ) = ⇑g.toContinuousMap from rfl,
      borelExtension_coe Φ g.toContinuousMap]
    exact inner_borelExtension_mul_apply_apply_self Φ hf hcf g.toContinuousMap x
  · intro g₁ g₂ hg₁ hg₂ hc₁ hc₂ h₁ h₂ x
    obtain ⟨c₁, hc₁⟩ := hc₁
    obtain ⟨c₂, hc₂⟩ := hc₂
    rw [borelExtension_add Φ hg₁ hg₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩, mul_add, _root_.add_apply, inner_add_left,
      h₁ x, h₂ x, ← Complex.ofReal_add]
    congr 1
    have hi₁ : Integrable (fun t => f t * g₁ t) (spectralMeasure Φ x) :=
      integrable_spectralMeasure_of_bound Φ (hf.fun_mul hg₁) (c := cf * c₁)
        (fun t => by
          rw [abs_mul]
          exact mul_le_mul (hcf t) (hc₁ t) (abs_nonneg _) ((abs_nonneg _).trans (hcf t))) x
    have hi₂ : Integrable (fun t => f t * g₂ t) (spectralMeasure Φ x) :=
      integrable_spectralMeasure_of_bound Φ (hf.fun_mul hg₂) (c := cf * c₂)
        (fun t => by
          rw [abs_mul]
          exact mul_le_mul (hcf t) (hc₂ t) (abs_nonneg _) ((abs_nonneg _).trans (hcf t))) x
    simp_rw [Pi.add_apply, mul_add]
    exact (integral_add hi₁ hi₂).symm
  · intro g r hgm hgc h x
    rw [borelExtension_smul Φ hgm hgc r, mul_smul_comm, _root_.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal, h x]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, integral_const_mul,
      Complex.ofReal_mul]
    rfl
  · intro g g' c' hgm hc' hP hlim x
    have hsym : ∀ y z, inner ℂ (borelExtension Φ f y) z = inner ℂ y (borelExtension Φ f z) :=
      isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_borelExtension Φ f)
    have h1 : Tendsto (fun n => inner ℂ ((borelExtension Φ f * borelExtension Φ (g n)) x) x) atTop
        (𝓝 (inner ℂ ((borelExtension Φ f * borelExtension Φ g') x) x)) := by
      simp only [mul_apply_eq_comp, hsym]
      exact tendsto_inner_borelExtension Φ hgm hc' hlim x (borelExtension Φ f x)
    have h2 : Tendsto (fun n => ((∫ t, f t * g n t ∂spectralMeasure Φ x : ℝ) : ℂ)) atTop
        (𝓝 ((∫ t, f t * g' t ∂spectralMeasure Φ x : ℝ) : ℂ)) := by
      refine (Complex.continuous_ofReal.tendsto _).comp ?_
      have : IsFiniteMeasure (spectralMeasure Φ x) := inferInstance
      exact tendsto_integral_of_dominated_convergence (fun _ => cf * c')
        (fun n => (hf.fun_mul (hgm n)).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hcf t) (hc' n t) (abs_nonneg _) ((abs_nonneg _).trans (hcf t)))
        (Eventually.of_forall fun t => (hlim t).const_mul _)
    simp_rw [hP _ x] at h1
    exact tendsto_nhds_unique h1 h2

/-- The Borel calculus is multiplicative. -/
theorem borelExtension_mul {f g : X → ℝ}
    (hf : Measurable f) (hfc : ∃ c, ∀ t, |f t| ≤ c) (hg : Measurable g)
    (hgc : ∃ c, ∀ t, |g t| ≤ c) :
    borelExtension Φ (f * g) = borelExtension Φ f * borelExtension Φ g := by
  obtain ⟨cf, hcf⟩ := hfc
  obtain ⟨cg, hcg⟩ := hgc
  refine borelExtension_eq_of_forall_inner_eq Φ (hf.fun_mul hg) ⟨cf * cg, fun t => by
    rw [abs_mul]
    exact mul_le_mul (hcf t) (hcg t) (abs_nonneg _) ((abs_nonneg _).trans (hcf t))⟩
    fun x => ?_
  rw [inner_borelExtension_mul_borelExtension_apply_self Φ hf hcf hg hcg x]

/-- Borel operators of the same self-adjoint operator commute. -/
theorem commute_borelExtension {f g : X → ℝ}
    (hf : Measurable f) (hfc : ∃ c, ∀ t, |f t| ≤ c) (hg : Measurable g)
    (hgc : ∃ c, ∀ t, |g t| ≤ c) : Commute (borelExtension Φ f) (borelExtension Φ g) := by
  change _ = _
  rw [← borelExtension_mul Φ hf hfc hg hgc, ← borelExtension_mul Φ hg hgc hf hfc, mul_comm]

/-- The Borel operator of the constant function `1` is the identity. -/
theorem borelExtension_one : borelExtension Φ (fun _ => (1 : ℝ)) = 1 := by
  rw [show (fun _ : X => (1 : ℝ)) = ⇑(1 : C(X, ℝ)) from rfl,
    borelExtension_coe, map_one]

/-- The Borel operators of indicators are projections: `E(s) := borelExtension (1_s)` is a star
projection for every Borel set `s`. -/
theorem isStarProjection_borelExtension_indicator {s : Set X}
    (hs : MeasurableSet s) : IsStarProjection (borelExtension Φ (s.indicator 1)) where
  isIdempotentElem := by
    have hm : Measurable (s.indicator (1 : X → ℝ)) :=
      measurable_one.indicator hs
    have hb : ∃ c, ∀ t, |s.indicator (1 : X → ℝ) t| ≤ c :=
      ⟨1, fun t => by
        classical
        rw [Set.indicator_apply]; split_ifs <;> simp⟩
    change borelExtension Φ (s.indicator 1) * borelExtension Φ (s.indicator 1) = _
    rw [← borelExtension_mul Φ hm hb hm hb]
    congr 1
    funext t
    classical
    simp [Set.indicator_apply]
  isSelfAdjoint := isSelfAdjoint_borelExtension Φ _


theorem borelExtension_neg {f : X → ℝ} (hf : Measurable f) (hc : ∃ c, ∀ t, |f t| ≤ c) :
    borelExtension Φ (-f) = -borelExtension Φ f := by
  rw [← neg_one_smul ℝ f, borelExtension_smul Φ hf hc, neg_one_smul]

theorem borelExtension_sub {f g : X → ℝ} (hf : Measurable f) (hfc : ∃ c, ∀ t, |f t| ≤ c)
    (hg : Measurable g) (hgc : ∃ c, ∀ t, |g t| ≤ c) :
    borelExtension Φ (f - g) = borelExtension Φ f - borelExtension Φ g := by
  rw [sub_eq_add_neg, borelExtension_add Φ hf (by exact hg.neg : Measurable (-g)) hfc (by
    obtain ⟨c, hc⟩ := hgc; exact ⟨c, fun t => by rw [Pi.neg_apply, abs_neg]; exact hc t⟩),
    borelExtension_neg Φ hg hgc, sub_eq_add_neg]

/-! ## The norm identity and change of vector -/

/-- The norm identity: `‖Φ~(f) x‖² = ∫ f² dμ_x`. -/
theorem norm_sq_borelExtension_apply {f : X → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ t, |f t| ≤ c) (x : H) :
    ‖borelExtension Φ f x‖ ^ 2 = ∫ t, f t ^ 2 ∂spectralMeasure Φ x := by
  have hsym : ∀ y z, inner ℂ (borelExtension Φ f y) z = inner ℂ y (borelExtension Φ f z) :=
    isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_borelExtension Φ f)
  have h := inner_borelExtension_mul_borelExtension_apply_self Φ hf hc hf hc x
  have h2 : inner ℂ ((borelExtension Φ f * borelExtension Φ f) x) x
      = inner ℂ (borelExtension Φ f x) (borelExtension Φ f x) := by
    change inner ℂ (borelExtension Φ f (borelExtension Φ f x)) x = _
    rw [hsym]
  rw [h2, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖borelExtension Φ f x‖ ^ 2 = ∫ t, f t * f t ∂spectralMeasure Φ x := by
    rw [← RCLike.ofReal_pow] at h
    exact RCLike.ofReal_injective h
  rw [h']
  congr 1
  funext t
  ring

/-- The scalar spectral measure of a Borel set is the squared norm of the projection of `x`. -/
theorem real_spectralMeasure_eq_norm_sq {s : Set X} (hs : MeasurableSet s) (x : H) :
    (spectralMeasure Φ x).real s = ‖borelExtension Φ (s.indicator 1) x‖ ^ 2 := by
  rw [norm_sq_borelExtension_apply Φ (measurable_one.indicator hs) (Set.abs_indicator_one_le s),
    ← integral_indicator_one hs]
  congr 1
  funext t
  classical
  simp [Set.indicator_apply]

/-- Change of vector: the scalar spectral measure of `Φ~(g) x` is `g² · μ_x`. -/
theorem spectralMeasure_borelExtension_apply {g : X → ℝ} (hg : Measurable g) {c : ℝ}
    (hc : ∀ t, |g t| ≤ c) (x : H) :
    spectralMeasure Φ (borelExtension Φ g x)
      = (spectralMeasure Φ x).withDensity (fun t => ENNReal.ofReal (g t ^ 2)) := by
  ext s hs
  rw [withDensity_apply _ hs]
  have hind : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator hs
  have hsym : ∀ y z, inner ℂ (borelExtension Φ g y) z = inner ℂ y (borelExtension Φ g z) :=
    isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_borelExtension Φ g)
  -- `μ_{g x}.real s = ⟪Φ~(1_s) Φ~(g) x, Φ~(g) x⟫ = ⟪Φ~(g · 1_s · g) x, x⟫ = ∫ 1_s g² dμ_x`
  have h1 : ((spectralMeasure Φ (borelExtension Φ g x)).real s : ℂ)
      = inner ℂ (borelExtension Φ (s.indicator 1) (borelExtension Φ g x))
          (borelExtension Φ g x) := by
    rw [inner_borelExtension_apply_self Φ hind ⟨1, Set.abs_indicator_one_le s⟩,
      integral_indicator_one hs]
  have h2 : inner ℂ (borelExtension Φ (s.indicator 1) (borelExtension Φ g x)) (borelExtension Φ g x)
      = inner ℂ ((borelExtension Φ g
          * (borelExtension Φ (s.indicator 1) * borelExtension Φ g)) x) x := by
    rw [← hsym]
    rfl
  have hbg : ∃ c, ∀ t, |g t| ≤ c := ⟨c, hc⟩
  have hb1 : ∃ c, ∀ t, |s.indicator (1 : X → ℝ) t| ≤ c := ⟨1, Set.abs_indicator_one_le s⟩
  have hmul : Measurable (s.indicator (1 : X → ℝ) * g) := hind.mul hg
  have hbmul : ∃ c, ∀ t, |(s.indicator (1 : X → ℝ) * g) t| ≤ c :=
    ⟨1 * c, fun t => by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (Set.abs_indicator_one_le s t) (hc t) (abs_nonneg _) zero_le_one⟩
  have h3 : borelExtension Φ g * (borelExtension Φ (s.indicator 1) * borelExtension Φ g)
      = borelExtension Φ (fun t => s.indicator (1 : X → ℝ) t * g t ^ 2) := by
    have hfun : (fun t => s.indicator (1 : X → ℝ) t * g t ^ 2) = g * (s.indicator 1 * g) := by
      funext t
      simp only [Pi.mul_apply]
      ring
    rw [hfun, borelExtension_mul Φ hg hbg hmul hbmul, borelExtension_mul Φ hind hb1 hg hbg]
  have hint : Integrable (fun t => s.indicator (1 : X → ℝ) t * g t ^ 2) (spectralMeasure Φ x) :=
    Integrable.of_bound ((hind.fun_mul (hg.pow_const 2)).aestronglyMeasurable) (1 * c ^ 2)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (Set.abs_indicator_one_le s t) (pow_le_pow_left₀ (abs_nonneg _) (hc t) 2)
          (by positivity) zero_le_one)
  have h4 : ((spectralMeasure Φ (borelExtension Φ g x)).real s : ℂ)
      = ((∫ t, s.indicator (1 : X → ℝ) t * g t ^ 2 ∂spectralMeasure Φ x : ℝ) : ℂ) := by
    rw [h1, h2, h3, inner_borelExtension_apply_self Φ (hind.fun_mul (hg.pow_const 2))
      ⟨1 * c ^ 2, fun t => by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (Set.abs_indicator_one_le s t) (pow_le_pow_left₀ (abs_nonneg _) (hc t) 2)
          (by positivity) zero_le_one⟩]
  have h5 := Complex.ofReal_injective h4
  -- pass to `ℝ≥0∞`
  have hsq : Integrable (fun t => g t ^ 2) (spectralMeasure Φ x) :=
    Integrable.of_bound ((hg.pow_const 2).aestronglyMeasurable) (c ^ 2)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc t) 2)
  rw [← ofReal_measureReal, h5,
    ← ofReal_integral_eq_lintegral_ofReal hsq.integrableOn
      (Eventually.of_forall fun t => sq_nonneg _)]
  congr 1
  rw [← integral_indicator hs]
  congr 1
  funext t
  classical
  simp [Set.indicator_apply]

/-- Uniqueness of the Borel calculus.  A map agreeing with `Φ` on the continuous functions,
real-linear on the bounded Borel functions and sequentially normal — bounded pointwise
convergence of symbols giving weak-operator convergence — is `Φ.borelExtension`.

This is what makes `borelExtension` a calculus rather than a map: it is pinned by structure
alone, with no reference to the scalar spectral measures it was built from.  It is the Borel
analogue of `ContinuousMap.UniqueHom`, with sequential normality in place of norm continuity and
`Measurable.induction_bounded` in place of Stone–Weierstrass.  It says nothing about a calculus
built by another route until that one is shown sequentially normal. -/
theorem eq_borelExtension_of_sequentiallyNormal {Ψ : (X → ℝ) → (H →L[ℂ] H)}
    (hcont : ∀ f : C(X, ℝ), Ψ f = Φ f)
    (hadd : ∀ f g : X → ℝ, Measurable f → Measurable g → (∃ c, ∀ t, |f t| ≤ c) →
      (∃ c, ∀ t, |g t| ≤ c) → Ψ (f + g) = Ψ f + Ψ g)
    (hsmul : ∀ (f : X → ℝ) (r : ℝ), Measurable f → (∃ c, ∀ t, |f t| ≤ c) → Ψ (r • f) = r • Ψ f)
    (hlim : ∀ (f : ℕ → X → ℝ) (g : X → ℝ) (c : ℝ), (∀ n, Measurable (f n)) →
      (∀ n t, |f n t| ≤ c) → (∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) →
      ∀ x y : H, Tendsto (fun n => inner ℂ (Ψ (f n) x) y) atTop (𝓝 (inner ℂ (Ψ g x) y)))
    {f : X → ℝ} (hf : Measurable f) (hc : ∃ c, ∀ t, |f t| ≤ c) :
    Ψ f = Φ.borelExtension f := by
  obtain ⟨c, hc⟩ := hc
  have hs : ∀ (S : H →L[ℂ] H) (r : ℝ) (x y : H),
      inner ℂ ((r • S) x) y = r • inner ℂ (S x) y := fun S r x y => by
    rw [_root_.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
      RCLike.conj_ofReal]
    rfl
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
  refine eq_of_sequentiallyNormal (φ := fun f => inner ℂ (Ψ f x) y)
    (ψ := fun f => inner ℂ (Φ.borelExtension f x) y)
    (fun f => congrArg (fun S : H →L[ℂ] H => inner ℂ (S x) y)
      ((hcont f.toContinuousMap).trans (borelExtension_coe Φ f.toContinuousMap).symm))
    (fun f g hfm hgm hfb hgb => by rw [hadd f g hfm hgm hfb hgb]; simp [inner_add_left])
    (fun f g hfm hgm hfb hgb => by
      rw [borelExtension_add Φ hfm hgm hfb hgb]; simp [inner_add_left])
    (fun f r hfm hfb => by rw [hsmul f r hfm hfb, hs])
    (fun f r hfm hfb => by rw [borelExtension_smul Φ hfm hfb r, hs])
    (fun f g c hfm hfb hg => hlim f g c hfm hfb hg x y)
    (fun f g c hfm hfb hg => tendsto_inner_borelExtension Φ hfm hfb hg x y) hf hc

/-- `Φ~(0) = 0`. -/
theorem borelExtension_zero : borelExtension Φ (0 : X → ℝ) = 0 := by
  rw [show (0 : X → ℝ) = ⇑(0 : C(X, ℝ)) from rfl, borelExtension_coe,
    map_zero]

/-- Null-set congruence: two bounded Borel functions agreeing off a set `N` with `Φ~(1_N) = 0`
have the same Borel operator. -/
theorem borelExtension_congr_of_eqOn {f g : X → ℝ} (hf : Measurable f)
    (hfc : ∃ c, ∀ t, |f t| ≤ c) (hg : Measurable g) (hgc : ∃ c, ∀ t, |g t| ≤ c)
    {N : Set X} (hN : MeasurableSet N) (hEN : borelExtension Φ (N.indicator 1) = 0)
    (h : ∀ t ∉ N, f t = g t) : borelExtension Φ f = borelExtension Φ g := by
  obtain ⟨cf, hcf⟩ := hfc
  obtain ⟨cg, hcg⟩ := hgc
  rw [← sub_eq_zero, ← borelExtension_sub Φ hf ⟨cf, hcf⟩ hg ⟨cg, hcg⟩]
  have hfun : f - g = (f - g) * N.indicator 1 := by
    funext t
    classical
    by_cases ht : t ∈ N
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht, h t ht]
  have hsub : Measurable (f - g) := hf.sub hg
  rw [hfun, borelExtension_mul Φ hsub ⟨cf + cg, fun t => by
      rw [Pi.sub_apply]; exact (abs_sub _ _).trans (add_le_add (hcf t) (hcg t))⟩
    (measurable_one.indicator hN) ⟨1, Set.abs_indicator_one_le N⟩, hEN, mul_zero]


theorem borelExtension_indicator_empty :
    borelExtension Φ ((∅ : Set (X)).indicator 1) = 0 := by
  rw [Set.indicator_empty]
  exact borelExtension_zero Φ

theorem borelExtension_indicator_univ :
    borelExtension Φ ((Set.univ : Set (X)).indicator 1) = 1 := by
  rw [Set.indicator_univ]; exact borelExtension_one Φ

theorem borelExtension_indicator_inter {s t : Set (X)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    borelExtension Φ ((s ∩ t).indicator 1)
      = borelExtension Φ (s.indicator 1) * borelExtension Φ (t.indicator 1) := by
  rw [Set.inter_indicator_one]
  exact borelExtension_mul Φ (measurable_one.indicator hs) ⟨1, Set.abs_indicator_one_le s⟩
    (measurable_one.indicator ht) ⟨1, Set.abs_indicator_one_le t⟩

theorem borelExtension_indicator_union_of_disjoint {s t : Set (X)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    borelExtension Φ ((s ∪ t).indicator 1)
      = borelExtension Φ (s.indicator 1) + borelExtension Φ (t.indicator 1) := by
  rw [Set.indicator_union_of_disjoint hd]
  exact borelExtension_add Φ (measurable_one.indicator hs) (measurable_one.indicator ht)
    ⟨1, Set.abs_indicator_one_le s⟩ ⟨1, Set.abs_indicator_one_le t⟩

theorem borelExtension_indicator_mul_of_disjoint {s t : Set (X)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    borelExtension Φ (s.indicator 1) * borelExtension Φ (t.indicator 1) = 0 := by
  rw [← borelExtension_indicator_inter Φ hs ht, Set.disjoint_iff_inter_eq_empty.mp hd,
    borelExtension_indicator_empty]

/-- A Borel set is `Φ`-null exactly when it is null for every scalar spectral measure. -/
theorem borelExtension_indicator_eq_zero_iff {N : Set X} (hN : MeasurableSet N) :
    borelExtension Φ (N.indicator 1) = 0 ↔ ∀ x : H, spectralMeasure Φ x N = 0 := by
  have key : ∀ x : H, (spectralMeasure Φ x).real N = ‖borelExtension Φ (N.indicator 1) x‖ ^ 2 :=
    fun x => real_spectralMeasure_eq_norm_sq Φ hN x
  constructor
  · intro h x
    have hx := key x
    rw [h] at hx
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hx
  · intro h
    ext x
    have hx := key x
    rw [measureReal_def, h x] at hx
    simpa [pow_eq_zero_iff, norm_eq_zero] using hx.symm

/-- The Borel calculus sees only the a.e. class of its symbol.  Two bounded Borel functions
agreeing almost everywhere for every scalar spectral measure have the same operator.

This is what would make the calculus a homomorphism out of `L^∞` of the spectral measure class
rather than out of the bounded Borel functions: the quotient it factors through is the one whose
null sets are the `Φ`-null sets and `borelExtension_indicator_eq_zero_iff` identifies those. -/
theorem borelExtension_congr_ae {f g : X → ℝ} (hf : Measurable f) (hfc : ∃ c, ∀ t, |f t| ≤ c)
    (hg : Measurable g) (hgc : ∃ c, ∀ t, |g t| ≤ c)
    (h : ∀ x : H, f =ᵐ[spectralMeasure Φ x] g) :
    borelExtension Φ f = borelExtension Φ g := by
  have hN : MeasurableSet {t | f t ≠ g t} := (measurableSet_eq_fun hf hg).compl
  refine borelExtension_congr_of_eqOn Φ hf hfc hg hgc hN ?_ fun t ht => not_not.mp ht
  exact (borelExtension_indicator_eq_zero_iff Φ hN).2 fun x => h x

/-- The calculus is faithful on a.e. classes: `Φ~(f) = 0` forces `f = 0` almost everywhere for
every scalar spectral measure.

With `borelExtension_congr_ae` this says the induced map on `L^∞` of the spectral measure class is
*injective*, which is the property LeanOA's projected `BorelFunctionalCalculus` asks of its
`φ` as `IsClosedEmbedding`.  It is `‖Φ~(f) x‖² = ∫ f² dμ_x` read backwards: a vanishing operator
makes every one of those integrals vanish and a nonnegative integrand with zero integral is
null. -/
theorem ae_eq_zero_of_borelExtension_eq_zero {f : X → ℝ} (hf : Measurable f)
    (hc : ∃ c, ∀ t, |f t| ≤ c) (h : borelExtension Φ f = 0) (x : H) :
    f =ᵐ[spectralMeasure Φ x] 0 := by
  obtain ⟨c, hc⟩ := hc
  have hsq : ∫ t, f t ^ 2 ∂spectralMeasure Φ x = 0 := by
    rw [← norm_sq_borelExtension_apply Φ hf hc x, h]
    simp
  have hint : Integrable (fun t => f t ^ 2) (spectralMeasure Φ x) :=
    Integrable.of_bound ((hf.pow_const 2).aestronglyMeasurable) (c ^ 2)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc t) 2)
  have := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (f t)) hint).1 hsq
  filter_upwards [this] with t ht
  simpa [pow_eq_zero_iff] using ht

/-- Faithfulness, as an injectivity statement.  Two bounded Borel symbols with the same operator
agree almost everywhere for every scalar spectral measure — the converse of
`borelExtension_congr_ae`, so the two together say the induced map on `L^∞` is injective. -/
theorem ae_eq_of_borelExtension_eq {f g : X → ℝ} (hf : Measurable f) (hfc : ∃ c, ∀ t, |f t| ≤ c)
    (hg : Measurable g) (hgc : ∃ c, ∀ t, |g t| ≤ c) (h : borelExtension Φ f = borelExtension Φ g)
    (x : H) : f =ᵐ[spectralMeasure Φ x] g := by
  have hsub : borelExtension Φ (f - g) = 0 := by
    rw [borelExtension_sub Φ hf hfc hg hgc, h, sub_self]
  have := ae_eq_zero_of_borelExtension_eq_zero Φ (hf.sub hg)
    (hfc.elim fun cf hcf => hgc.elim fun cg hcg =>
      ⟨cf + cg, fun t => (abs_sub _ _).trans (add_le_add (hcf t) (hcg t))⟩) hsub x
  filter_upwards [this] with t ht
  simpa [sub_eq_zero] using ht

/-- An a.e. bound on the symbol bounds the operator.  The sharpening of
`norm_borelExtension_le` from a pointwise bound to a `Φ`-a.e. one, which is the form the norm takes
on `L^∞`: truncating the symbol on the `Φ`-null set where it exceeds `c` changes nothing, by
`borelExtension_congr_ae`. -/
theorem norm_borelExtension_le_of_ae [Nontrivial H] {f : X → ℝ} (hf : Measurable f) {c : ℝ}
    (hc0 : 0 ≤ c) (h : ∀ x : H, ∀ᵐ t ∂spectralMeasure Φ x, |f t| ≤ c) :
    ‖borelExtension Φ f‖ ≤ c := by
  classical
  by_cases hfc : ∃ c', ∀ t, |f t| ≤ c'
  swap
  · simpa [borelExtension_of_not_bounded Φ hfc] using hc0
  have habs : Measurable fun t => |f t| := by fun_prop
  have hN : MeasurableSet {t | c < |f t|} := measurableSet_lt measurable_const habs
  set g : X → ℝ := fun t => if c < |f t| then 0 else f t with hgdef
  have hgm : Measurable g := Measurable.ite hN measurable_const hf
  have hgb : ∀ t, |g t| ≤ c := fun t => by
    by_cases ht : c < |f t|
    · simpa [hgdef, ht] using hc0
    · simpa [hgdef, ht] using not_lt.mp ht
  have hfg : borelExtension Φ f = borelExtension Φ g :=
    borelExtension_congr_ae Φ hf hfc hgm ⟨c, hgb⟩ fun x => by
      filter_upwards [h x] with t ht
      simp [hgdef, not_lt.mpr ht]
  rw [hfg]
  exact norm_borelExtension_le Φ hgm hgb


/-- A non-null level set bounds the operator from below.  If `{|f| ≥ c}` is not `Φ`-null then
`c ≤ ‖Φ~(f)‖`.

With `norm_borelExtension_le_of_ae` this is the isometry: the operator norm is the `Φ`-essential
supremum of the symbol, from above and below.  The vector is produced by the spectral projection of
the level set — its spectral measure is the original one restricted there, where `f² ≥ c²`. -/
theorem le_norm_borelExtension_of_indicator_ne_zero {f : X → ℝ} (hf : Measurable f)
    (hfc : ∃ c', ∀ t, |f t| ≤ c') {c : ℝ} (hc0 : 0 ≤ c)
    (hN : borelExtension Φ ({t | c ≤ |f t|}.indicator 1) ≠ 0) :
    c ≤ ‖borelExtension Φ f‖ := by
  classical
  obtain ⟨c', hc'⟩ := hfc
  set N : Set X := {t | c ≤ |f t|} with hNdef
  have habs : Measurable fun t => |f t| := by fun_prop
  have hNm : MeasurableSet N := measurableSet_le measurable_const habs
  have hind : Measurable (N.indicator (1 : X → ℝ)) := measurable_one.indicator hNm
  obtain ⟨x, hx⟩ : ∃ x, borelExtension Φ (N.indicator 1) x ≠ 0 := by
    by_contra hcon
    exact hN (by ext x; simpa using not_not.mp (not_exists.mp hcon x))
  set y : H := borelExtension Φ (N.indicator 1) x with hy
  -- the spectral measure of `y` lives on `N`
  have hμy : spectralMeasure Φ y
      = (spectralMeasure Φ x).withDensity fun t => ENNReal.ofReal (N.indicator (1 : X → ℝ) t ^ 2) :=
    spectralMeasure_borelExtension_apply Φ hind (Set.abs_indicator_one_le N) x
  have hae : ∀ᵐ t ∂spectralMeasure Φ y, c ^ 2 ≤ f t ^ 2 := by
    rw [hμy, ae_withDensity_iff (by fun_prop)]
    filter_upwards with t ht
    by_cases htN : t ∈ N
    · calc c ^ 2 ≤ |f t| ^ 2 := pow_le_pow_left₀ hc0 htN 2
        _ = f t ^ 2 := sq_abs _
    · simp [Set.indicator_of_notMem htN] at ht
  -- `‖Ψ y‖² = ∫ f² dμ_y ≥ c² ‖y‖²`
  have hsq : ‖borelExtension Φ f y‖ ^ 2 = ∫ t, f t ^ 2 ∂spectralMeasure Φ y :=
    norm_sq_borelExtension_apply Φ hf hc' y
  have hint : Integrable (fun t => f t ^ 2) (spectralMeasure Φ y) :=
    Integrable.of_bound ((hf.pow_const 2).aestronglyMeasurable) (c' ^ 2)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc' t) 2)
  have hlow : ‖y‖ ^ 2 * c ^ 2 ≤ ‖borelExtension Φ f y‖ ^ 2 := by
    have h1 : ∫ _t, c ^ 2 ∂spectralMeasure Φ y ≤ ∫ t, f t ^ 2 ∂spectralMeasure Φ y :=
      integral_mono_ae (integrable_const _) hint hae
    rwa [integral_const, smul_eq_mul, real_spectralMeasure_univ, ← hsq] at h1
  -- divide by `‖y‖ > 0`
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hx
  have h2 : ‖borelExtension Φ f y‖ ^ 2 ≤ (‖borelExtension Φ f‖ * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ y) 2
  have h3 : c ^ 2 ≤ ‖borelExtension Φ f‖ ^ 2 := by
    have h4 := hlow.trans h2
    rw [mul_pow, mul_comm (‖borelExtension Φ f‖ ^ 2)] at h4
    exact le_of_mul_le_mul_left h4 (by positivity)
  nlinarith [h3, hc0, norm_nonneg (borelExtension Φ f)]

section ChangeOfMeasure

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The change of measure principle
([Rudin, *Functional Analysis*, 13.28][rudin1991functional]):
the Borel calculus is natural in the space, so precomposing the representation with `e` is
precomposing the symbol with `e`. -/
theorem borelExtension_comp (e : C(X, Y)) {f : Y → ℝ} (hf : Measurable f)
    (hc : ∃ c, ∀ t, |f t| ≤ c) :
    (Φ.comp (e.compStarAlgHom' ℝ ℝ)).borelExtension f = Φ.borelExtension (f ∘ e) := by
  refine borelExtension_eq_of_forall_inner_eq _ hf hc fun x => ?_
  rw [inner_borelExtension_apply_self Φ (hf.comp e.continuous.measurable)
    (hc.imp fun _ h => fun t => h (e t)), spectralMeasure_comp Φ e x,
    integral_map e.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- The Borel calculus is natural along a measurable map.

If a representation `Ψ` of `C(Y, ℝ)` agrees with the precomposition of `Φ` by a measurable
`f : X → Y` on every *continuous* function, then their Borel extensions agree on every bounded
*Borel* function.

This is the change of measure principle for the calculus at
[Rudin's generality][rudin1991functional]: `f` is an arbitrary measurable map, not an embedding,
and nothing is assumed about injectivity or about `Y` beyond a Borel structure.
`borelExtension_comp` is the special case where `Ψ` is built as the precomposition
`Φ.comp (e.compStarAlgHom' ℝ ℝ)` of a *continuous* `e`; it keeps its own, more elementary proof
through the scalar spectral measures, which also yields `spectralMeasure_comp`.

The uniqueness is applied at each matrix coefficient, so what has to converge is `⟪· x, y⟫` and
not the operators: bounded pointwise convergence of symbols gives the strong operator topology,
not the norm. -/
theorem borelExtension_comp_of_agree_on_continuous (Ψ : C(Y, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H))
    {f : X → Y} (hf : Measurable f)
    (hcont : ∀ h : C(Y, ℝ), Ψ h = Φ.borelExtension fun t => h (f t))
    {g : Y → ℝ} (hg : Measurable g) (hgc : ∃ c, ∀ y, |g y| ≤ c) :
    Ψ.borelExtension g = Φ.borelExtension fun t => g (f t) := by
  refine (eq_borelExtension_of_sequentiallyNormal Ψ
    (Ψ := fun k => Φ.borelExtension fun t => k (f t)) (fun k => (hcont k).symm)
    (fun k₁ k₂ h₁ h₂ b₁ b₂ => ?_) (fun k r hk hb => ?_)
    (fun k g' c hkm hkb hlim x y => ?_) hg hgc).symm
  · exact borelExtension_add Φ (h₁.comp hf) (h₂.comp hf)
      (b₁.imp fun _ hb t => hb _) (b₂.imp fun _ hb t => hb _)
  · exact borelExtension_smul Φ (hk.comp hf) (hb.imp fun _ hb t => hb _) r
  · exact tendsto_inner_borelExtension Φ (fun n => (hkm n).comp hf)
      (fun n t => hkb n _) (fun t => hlim _) x y

end ChangeOfMeasure

end StarAlgHom
