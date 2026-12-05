/-
Copyright (c) 2026 Physlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Physlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import PhyslibAlpha.SpectralTheory.Port.MeasureTheory.PVM.ProjectionValuedMeasure

/-!
# Spectral integrals for resolutions of the identity

Integrate complex measurable functions against a projection-valued measure.

## i. Overview

Orthogonality of the spectral projections gives the square-norm identity for simple functions.
Approximation in the scalar spectral (L^2) space then defines the integral on its natural domain.

## ii. Key results

* `ResolutionOfIdentity.spectralIntegral` integrates a complex measurable function.
* `ResolutionOfIdentity.eq_spectralIntegral` recovers operators from their spectral domains and
  diagonal matrix elements.

## iii. Table of contents

- A. Reconstruction from diagonal matrix elements
- B. Simple functions
- C. Measurable functions

## iv. References

-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Topology
open Filter Set

/-! ## A. Reconstruction from diagonal matrix elements -/

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S T : H →ₗ.[ℂ] H}

/-- Densely defined partial operators with the same domain and diagonal matrix elements agree.
Complex polarization is applied within the common domain. -/
lemma ext_of_inner_self (hdomain : S.domain = T.domain) (hdense : Dense (S.domain : Set H))
    (hdiag : ∀ (x : H) (hx : x ∈ S.domain) (hy : x ∈ T.domain),
      ⟪x, S ⟨x, hx⟩⟫_ℂ = ⟪x, T ⟨x, hy⟩⟫_ℂ) : S = T := by
  rcases S with ⟨D, S⟩
  rcases T with ⟨D', T⟩
  change D = D' at hdomain
  subst D'
  change Dense (D : Set H) at hdense
  obtain ⟨A, hA⟩ := (S - T).exists_extend
  have hA_apply (x : D) : A x = S x - T x := DFunLike.congr_fun hA x
  have hzero (x : D) : ⟪A x, (x : H)⟫_ℂ = 0 := by
    have hx : ⟪(x : H), S x⟫_ℂ = ⟪(x : H), T x⟫_ℂ := hdiag x x.property x.property
    rw [← inner_conj_symm, hA_apply, inner_sub_right, hx, sub_self]
    simp
  have hcross (x y : D) : ⟪A y, (x : H)⟫_ℂ = 0 := by
    rw [inner_map_polarization]
    simp only [← Submodule.coe_add, ← Submodule.coe_sub, ← Submodule.coe_smul, hzero,
      sub_self, mul_zero, add_zero, zero_div]
  congr 1
  ext x
  have heq : (fun y : H ↦ ⟪A x, y⟫_ℂ) = fun _ ↦ 0 :=
    Continuous.ext_on hdense (continuous_const.inner continuous_id) continuous_const
      (fun y hy ↦ hcross ⟨y, hy⟩ x)
  exact sub_eq_zero.mp (hA_apply x ▸ inner_self_eq_zero.mp (congrFun heq (A x)))

end LinearPMap

namespace MeasureTheory.ResolutionOfIdentity

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (E : ResolutionOfIdentity X H)

/-! ## B. Simple functions -/

/-- The integral of a simple function is the sum of its values times the corresponding
spectral projections. -/
def simpleIntegral (f : SimpleFunc X ℂ) : H →L[ℂ] H :=
  f.setToSimpleFunc fun s ↦
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (E s)).restrictScalars ℝ

lemma simpleIntegral_apply (f : SimpleFunc X ℂ) (x : H) :
    E.simpleIntegral f x = ∑ z ∈ f.range, z • E (f ⁻¹' {z}) x := by
  simp [simpleIntegral, SimpleFunc.setToSimpleFunc]

lemma simpleIntegral_sub (f g : SimpleFunc X ℂ) :
    E.simpleIntegral (f - g) = E.simpleIntegral f - E.simpleIntegral g := by
  unfold simpleIntegral
  let T (s : Set X) := ((ContinuousLinearMap.id ℂ ℂ).smulRight (E s)).restrictScalars ℝ
  have hadd : FinMeasAdditive (0 : Measure X) T := by
    intro s t hs ht _ _ hst
    ext z x
    simp [T, E.union_of_disjoint hs ht hst, smul_add]
  exact SimpleFunc.setToSimpleFunc_sub T hadd integrable_zero_measure integrable_zero_measure

lemma simpleIntegral_norm_sq (f : SimpleFunc X ℂ) (x : H) :
    ENNReal.ofReal (‖E.simpleIntegral f x‖ ^ 2) =
      ∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 2) ∂E.scalarMeasure x := by
  classical
  rw [show (fun a ↦ ENNReal.ofReal (‖f a‖ ^ 2)) =
      (f.map fun z ↦ ENNReal.ofReal (‖z‖ ^ 2)) from rfl,
    SimpleFunc.lintegral_eq_lintegral, SimpleFunc.map_lintegral]
  simp_rw [E.scalarMeasure_apply x (f.measurableSet_fiber _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)]
  congr 1
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), E.simpleIntegral_apply, sum_inner]
  change Complex.reCLM (∑ z ∈ f.range, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [inner_sum, Finset.sum_eq_single z]
  · simp [norm_smul, mul_pow, ← Complex.ofReal_pow]
  · intro w hw hwz
    have hdisj : Disjoint (f ⁻¹' ({z} : Set ℂ)) (f ⁻¹' ({w} : Set ℂ)) :=
      (Set.disjoint_singleton.mpr hwz.symm).preimage f
    simp [inner_smul_left, inner_smul_right,
      E.inner_projection_eq_zero_of_disjoint (f.measurableSet_fiber z)
        (f.measurableSet_fiber w) hdisj x x]
  · exact fun h ↦ (h hz).elim

lemma simpleIntegral_inner_self (f : SimpleFunc X ℂ) (x : H) :
    ⟪x, E.simpleIntegral f x⟫_ℂ = f.integral (E.scalarMeasure x) := by
  rw [E.simpleIntegral_apply, inner_sum, SimpleFunc.integral_eq]
  apply Finset.sum_congr rfl
  intro z _
  have hx := E.toComplexMeasure_self_apply x (f ⁻¹' {z})
  rw [E.toComplexMeasure_apply] at hx
  rw [inner_smul_right, hx, measureReal_def, E.scalarMeasure_apply x (f.measurableSet_fiber z),
    ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]

private lemma eLpNorm_two_sq {f : X → ℂ} {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 2) ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  have htwo : ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [ENNReal.coe_ofNat, htwo, ENNReal.rpow_natCast,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h

private lemma memLp_two_iff {f : X → ℂ} {μ : Measure X} (hf : Measurable f) :
    MemLp f 2 μ ↔ (∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 2) ∂μ) < ⊤ := by
  rw [← eLpNorm_two_sq hf.aestronglyMeasurable, memLp_iff, ENNReal.pow_lt_top_iff]
  simp

lemma eLpNorm_simpleFunc (f : SimpleFunc X ℂ) (x : H) :
    eLpNorm f 2 (E.scalarMeasure x) = ENNReal.ofReal ‖E.simpleIntegral f x‖ := by
  apply ENNReal.rpow_left_injective (x := 2) (by norm_num)
  change eLpNorm f 2 _ ^ (2 : ℝ) = ENNReal.ofReal ‖E.simpleIntegral f x‖ ^ (2 : ℝ)
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
    eLpNorm_two_sq f.measurable.aestronglyMeasurable, ← E.simpleIntegral_norm_sq,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-! ## C. Measurable functions -/

/-- The simple approximations used to construct the spectral integral. -/
private def spectralIntegralApprox (f : X → ℂ) (hf : Measurable f) (n : ℕ) : SimpleFunc X ℂ :=
  SimpleFunc.approxOn f hf (range f ∪ {0}) 0 (by simp) n

private lemma tendsto_approx (f : X → ℂ) (hf : Measurable f) (a : X) :
    Tendsto (fun n ↦ spectralIntegralApprox f hf n a) atTop (𝓝 (f a)) :=
  SimpleFunc.tendsto_approxOn hf (by simp) (subset_closure (Or.inl (mem_range_self a)))

private lemma cauchySeq_simpleIntegral_approx {f : X → ℂ} (hf : Measurable f) (x : H)
    (hx : (∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 2) ∂E.scalarMeasure x) < ⊤) :
    CauchySeq (fun n ↦ E.simpleIntegral (spectralIntegralApprox f hf n) x) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hLp := (memLp_two_iff hf).2 hx
  have ht := (SimpleFunc.tendsto_approxOn_range_Lp ENNReal.ofNat_ne_top hf hLp).cauchySeq
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at ht ⊢
  convert ht using 1
  ext ⟨n, m⟩
  change dist (E.simpleIntegral (spectralIntegralApprox f hf n) x)
    (E.simpleIntegral (spectralIntegralApprox f hf m) x) = _
  rw [dist_eq_norm, ← sub_apply, ← E.simpleIntegral_sub, dist_eq_norm, ← MemLp.toLp_sub,
    Lp.norm_toLp]
  change ‖E.simpleIntegral (spectralIntegralApprox f hf n - spectralIntegralApprox f hf m) x‖ =
    (eLpNorm (⇑(spectralIntegralApprox f hf n - spectralIntegralApprox f hf m)) 2
      (E.scalarMeasure x)).toReal
  rw [E.eLpNorm_simpleFunc, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- The subspace where the integrals of the simple approximations converge in Hilbert norm. -/
private def spectralIntegralDomain (f : X → ℂ) (hf : Measurable f) : Submodule ℂ H where
  carrier := {x | ∃ v, Tendsto (fun n ↦ E.simpleIntegral (spectralIntegralApprox f hf n) x)
    atTop (𝓝 v)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by simpa only [map_add] using hu.add hv⟩
  smul_mem' := by
    rintro c x ⟨v, hv⟩
    exact ⟨c • v, by simpa only [map_smul] using hv.const_smul c⟩

/-- The partial linear operator given by integrating a complex measurable function against a
resolution of the identity. -/
def spectralIntegral (f : X → ℂ) (hf : Measurable f) : H →ₗ.[ℂ] H where
  domain := E.spectralIntegralDomain f hf
  toFun := linearMapOfTendsto
    (fun x ↦ limUnder atTop (fun n ↦ E.simpleIntegral (spectralIntegralApprox f hf n) x))
    (fun n ↦ (E.simpleIntegral (spectralIntegralApprox f hf n)).toLinearMap.domRestrict _)
    (tendsto_pi_nhds.2 fun x ↦ tendsto_nhds_limUnder x.property)

/-- The domain of the spectral integral consists of the vectors with finite square moment. -/
lemma mem_spectralIntegral_domain_iff {f : X → ℂ} (hf : Measurable f) (x : H) :
    x ∈ (E.spectralIntegral f hf).domain ↔
      (∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 2) ∂E.scalarMeasure x) < ⊤ := by
  change (∃ v, Tendsto (fun n ↦ E.simpleIntegral (spectralIntegralApprox f hf n) x) atTop (𝓝 v)) ↔ _
  refine ⟨?_, fun hx ↦ cauchySeq_tendsto_of_complete (E.cauchySeq_simpleIntegral_approx hf x hx)⟩
  rintro ⟨v, hv⟩
  have hl (a : X) :
      liminf (fun n ↦ ENNReal.ofReal (‖spectralIntegralApprox f hf n a‖ ^ 2)) atTop =
        ENNReal.ofReal (‖f a‖ ^ 2) :=
    (ENNReal.tendsto_ofReal ((tendsto_approx f hf a).norm.pow 2)).liminf_eq
  simp_rw [← hl]
  refine (lintegral_liminf_le (fun n ↦
    ((spectralIntegralApprox f hf n).measurable.norm.pow_const 2).ennreal_ofReal)).trans_lt ?_
  simp_rw [← E.simpleIntegral_norm_sq]
  rw [(ENNReal.tendsto_ofReal (hv.norm.pow 2)).liminf_eq]
  exact ENNReal.ofReal_lt_top

/-- The diagonal matrix element is integration against the vector's scalar spectral measure. -/
lemma spectralIntegral_inner_self {f : X → ℂ} (hf : Measurable f)
    (x : (E.spectralIntegral f hf).domain) :
    ⟪(x : H), E.spectralIntegral f hf x⟫_ℂ = ∫ a, f a ∂E.scalarMeasure x := by
  have hx := (memLp_two_iff hf).2 ((E.mem_spectralIntegral_domain_iff hf x).mp x.property)
  have ht : Tendsto (fun n ↦ E.simpleIntegral (spectralIntegralApprox f hf n) x) atTop
      (𝓝 (E.spectralIntegral f hf x)) :=
    tendsto_nhds_limUnder x.property
  have hleft := ((innerSL ℂ (x : H)).continuous.tendsto _).comp ht
  simp only [Function.comp_def, innerSL_apply_apply, E.simpleIntegral_inner_self] at hleft
  exact tendsto_nhds_unique hleft
    (tendsto_integral_approxOn_of_measurable_of_range_subset hf
      (hx.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))) (range f ∪ {0}) le_rfl)

/-- The spectral integral of a measurable complex-valued function is densely defined. -/
lemma dense_spectralIntegral_domain {f : X → ℂ} (hf : Measurable f) :
    Dense ((E.spectralIntegral f hf).domain : Set H) := by
  intro x
  let s (n : ℕ) := {a : X | ‖f a‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_le hf.norm measurable_const
  have hm : Monotone s := by
    intro i j hij a ha
    exact (show ‖f a‖ ≤ (i : ℝ) from ha).trans (by exact_mod_cast hij)
  have hu : ⋃ n, s n = Set.univ := by
    refine eq_univ_iff_forall.mpr fun a ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖f a‖
    exact mem_iUnion.mpr ⟨n, hn⟩
  have ht := E.toVectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat hm hs
  rw [hu] at ht
  have hv := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp ht x
  change Tendsto (fun n ↦ E (s n) x) atTop (𝓝 (E Set.univ x)) at hv
  rw [E.univ, one_apply_eq_self] at hv
  refine mem_closure_of_tendsto hv (Eventually.of_forall fun n ↦ ?_)
  change E (s n) x ∈ (E.spectralIntegral f hf).domain
  rw [E.mem_spectralIntegral_domain_iff hf, E.scalarMeasure_projection (hs n),
    ← memLp_two_iff hf]
  exact MemLp.of_bound hf.aestronglyMeasurable n
    ((ae_restrict_iff' (hs n)).2 (Eventually.of_forall fun _ h ↦ h))

/-- A densely defined operator with the square-moment domain and the diagonal formula of a
spectral integral is equal to that integral. -/
lemma eq_spectralIntegral {f : X → ℂ} (hf : Measurable f) {T : H →ₗ.[ℂ] H}
    (hdense : Dense (T.domain : Set H))
    (hdom : ∀ x : H, x ∈ T.domain ↔
      (∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 2) ∂E.scalarMeasure x) < ⊤)
    (hdiag : ∀ x : T.domain, ⟪(x : H), T x⟫_ℂ = ∫ a, f a ∂E.scalarMeasure x) :
    T = E.spectralIntegral f hf := by
  refine LinearPMap.ext_of_inner_self
    (Submodule.ext fun x ↦ (hdom x).trans (E.mem_spectralIntegral_domain_iff hf x).symm)
    hdense ?_
  intro x hx hy
  exact (hdiag ⟨x, hx⟩).trans (E.spectralIntegral_inner_self hf ⟨x, hy⟩).symm

/-- Integrating against the pushforward resolution composes the integrand with the pushforward
map. -/
lemma spectralIntegral_map {Y : Type*} [MeasurableSpace Y]
    {g : X → Y} (hg : Measurable g) {f : Y → ℂ} (hf : Measurable f) :
    (E.map g hg).spectralIntegral f hf = E.spectralIntegral (f ∘ g) (hf.comp hg) := by
  apply E.eq_spectralIntegral (hf.comp hg) ((E.map g hg).dense_spectralIntegral_domain hf)
  · intro x
    rw [mem_spectralIntegral_domain_iff, E.scalarMeasure_map hg,
      lintegral_map (hf.norm.pow_const 2).ennreal_ofReal hg]
    rfl
  · intro x
    rw [(E.map g hg).spectralIntegral_inner_self hf, E.scalarMeasure_map hg,
      integral_map hg.aemeasurable hf.aestronglyMeasurable]
    rfl

end MeasureTheory.ResolutionOfIdentity
