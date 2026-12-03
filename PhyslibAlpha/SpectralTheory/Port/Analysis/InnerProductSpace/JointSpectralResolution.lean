/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SpectralResolution
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# The joint spectral resolution of two commuting self-adjoint operators

Two commuting bounded self-adjoint operators `a` and `b` on a complex Hilbert space have a joint
spectral resolution: a resolution of the identity `E` on `ℝ × ℝ` with `E (S ×ˢ T) = E_a S * E_b T`,
whose marginals are the spectral resolutions of `a` and `b`
([Schmüdgen, *Unbounded Self-adjoint Operators*, Thm. 5.21][schmudgen2012unbounded];
[Bourbaki, *Théories spectrales*, I §6][bourbaki2023spectral]).

The construction is the classical one: `a + i b` is normal and `E` is its spectral resolution
carried from the spectrum to `ℝ × ℝ` by `z ↦ (re z, im z)`. That the marginals are `E_a` and
`E_b` is the composition law of the Borel calculus, `StarAlgHom.borelExtension_comp_of_measurable`,
at the inner symbols `re` and `im`, whose continuous calculi are `a` and `b`.

## Main declarations

* `MeasureTheory.ResolutionOfIdentity.ext`: two resolutions of the identity agreeing on measurable
  sets are equal.
* `ContinuousLinearMap.realSpectralResolution`: the spectral resolution on `ℝ` of a bounded
  self-adjoint operator.
* `ContinuousLinearMap.isStarNormal_add_I_smul`: `a + i b` is normal.
* `ContinuousLinearMap.jointSpectralResolution`: the joint spectral resolution.
* `ContinuousLinearMap.jointSpectralResolution_map_fst`, `jointSpectralResolution_map_snd`: the
  marginals are the spectral resolutions of `a` and `b`.
* `ContinuousLinearMap.jointSpectralResolution_prod`: `E (S ×ˢ T) = E_a S * E_b T`.
* `ContinuousLinearMap.jointSpectralResolutionPi`: the joint spectral resolution on `ι → ℝ` of a
  finite commuting family `(aᵢ)` of bounded self-adjoint operators, the resolution of the identity
  of their joint continuous calculus `familyRep` on the joint spectrum `jointSpectrum` (the values
  `(χ(aᵢ))ᵢ` of the characters `χ` of the closed ⋆-subalgebra they generate, through the Gelfand
  transform `gelfandStarTransform`); `jointSpectralResolutionPi_map_eval`: its marginals are the
  spectral resolutions of the `aᵢ`.

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/JointSpectralResolution.lean`, with the author's permission.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped ComplexStarModule

namespace MeasureTheory.ResolutionOfIdentity

variable {α : Type*} [MeasurableSpace α] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Two resolutions of the identity that agree on measurable sets are equal. -/
theorem ext {E F : ResolutionOfIdentity α H} (h : ∀ s, MeasurableSet s → E s = F s) : E = F := by
  rcases E with ⟨E, hE₁, hE₂⟩
  rcases F with ⟨F, hF₁, hF₂⟩
  congr 1
  refine VectorMeasure.ext fun s hs => (ContinuousLinearMap.toUniformConvergenceCLM _ _ {s | Set.Finite s}).symm.injective ?_
  exact h s hs

theorem map_map {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (E : ResolutionOfIdentity α H)
    {f : α → β} (hf : Measurable f) {g : β → γ} (hg : Measurable g) :
    (E.map f hf).map g hg = E.map (g ∘ f) (hg.comp hf) :=
  ext fun s hs => by rw [map_apply _ _ _ s hs, map_apply _ _ _ _ (hg hs), map_apply _ _ _ s hs]; rfl

end MeasureTheory.ResolutionOfIdentity

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {a b : H →L[ℂ] H}

/-- The spectral resolution of a bounded self-adjoint operator on `ℝ`: the resolution of the
identity of its continuous functional calculus, carried from `spectrum ℝ a` to `ℝ`. -/
def realSpectralResolution (ha : IsSelfAdjoint a) : ResolutionOfIdentity ℝ H :=
  (cfcHom ha).resolutionOfIdentity.map Subtype.val measurable_subtype_coe

theorem realSpectralResolution_apply (ha : IsSelfAdjoint a) {S : Set ℝ} (hS : MeasurableSet S) :
    realSpectralResolution ha S
      = (cfcHom ha).borelExtension ((Subtype.val ⁻¹' S : Set (spectrum ℝ a)).indicator 1) := by
  rw [realSpectralResolution, ResolutionOfIdentity.map_apply _ _ _ S hS,
    StarAlgHom.resolutionOfIdentity_apply _ (measurable_subtype_coe hS)]

theorem realSpectralResolution_congr {a' : H →L[ℂ] H} (h : a = a') (ha : IsSelfAdjoint a)
    (ha' : IsSelfAdjoint a') : realSpectralResolution ha = realSpectralResolution ha' := by
  subst h
  rfl

section Joint

variable (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hab : Commute a b)

include ha hb hab in
/-- `a + i b` is normal for commuting self-adjoint `a` and `b`. -/
theorem isStarNormal_add_I_smul : IsStarNormal (a + I • b) := by
  refine ⟨?_⟩
  rw [star_add, star_smul, ha.star_eq, hb.star_eq, Complex.star_def, conj_I]
  exact ((Commute.refl a).add_right (hab.smul_right I)).add_left
    ((hab.symm.add_right ((Commute.refl b).smul_right I)).smul_left (-I))

include ha hb in
/-- The real part of `a + i b` is `a`. -/
theorem realPart_add_I_smul : (ℜ (a + I • b) : H →L[ℂ] H) = a := by
  rw [map_add, realPart_I_smul, (imaginaryPart_eq_zero_iff.mpr hb), neg_zero, add_zero,
    ha.coe_realPart]

include ha hb in
/-- The imaginary part of `a + i b` is `b`. -/
theorem imaginaryPart_add_I_smul : (ℑ (a + I • b) : H →L[ℂ] H) = b := by
  rw [map_add, imaginaryPart_I_smul, (imaginaryPart_eq_zero_iff.mpr ha), zero_add,
    hb.coe_realPart]

/-- `re` on the spectrum of `a + i b`. -/
def spectrumReSymbol : C(spectrum ℂ (a + I • b), ℝ) :=
  ⟨(spectrum ℂ (a + I • b)).domRestrict re, continuous_re.comp continuous_subtype_val⟩

/-- `im` on the spectrum of `a + i b`. -/
def spectrumImSymbol : C(spectrum ℂ (a + I • b), ℝ) :=
  ⟨(spectrum ℂ (a + I • b)).domRestrict im, continuous_im.comp continuous_subtype_val⟩

include ha hb hab in
theorem borelExtension_spectrumReSymbol :
    (realCfcHom (isStarNormal_add_I_smul ha hb hab)).borelExtension spectrumReSymbol = a := by
  have := isStarNormal_add_I_smul ha hb hab
  rw [StarAlgHom.borelExtension_coe, spectrumReSymbol, realCfcHom_eq_cfc _ re continuous_re]
  change cfc (fun z : ℂ => ((re z : ℝ) : ℂ)) (a + I • b) = a
  rw [cfc_re_id (a + I • b), realPart_add_I_smul ha hb]

include ha hb hab in
theorem borelExtension_spectrumImSymbol :
    (realCfcHom (isStarNormal_add_I_smul ha hb hab)).borelExtension spectrumImSymbol = b := by
  have := isStarNormal_add_I_smul ha hb hab
  rw [StarAlgHom.borelExtension_coe, spectrumImSymbol, realCfcHom_eq_cfc _ im continuous_im]
  change cfc (fun z : ℂ => ((im z : ℝ) : ℂ)) (a + I • b) = b
  rw [cfc_im_id (a + I • b), imaginaryPart_add_I_smul ha hb]

include ha hb hab in
theorem re_mem_spectrum (t : spectrum ℂ (a + I • b)) :
    (t : ℂ).re ∈ spectrum ℝ
      ((realCfcHom (isStarNormal_add_I_smul ha hb hab)).borelExtension spectrumReSymbol) := by
  have := isStarNormal_add_I_smul ha hb hab
  have h : (t : ℂ).re ∈ spectrum ℝ (ℜ (a + I • b) : H →L[ℂ] H) := by
    rw [spectrum_realPart' (a + I • b)]
    exact ⟨t, t.2, rfl⟩
  rw [realPart_add_I_smul ha hb] at h
  convert h using 2
  exact borelExtension_spectrumReSymbol ha hb hab

include ha hb hab in
theorem im_mem_spectrum (t : spectrum ℂ (a + I • b)) :
    (t : ℂ).im ∈ spectrum ℝ
      ((realCfcHom (isStarNormal_add_I_smul ha hb hab)).borelExtension spectrumImSymbol) := by
  have := isStarNormal_add_I_smul ha hb hab
  have h : (t : ℂ).im ∈ spectrum ℝ (ℑ (a + I • b) : H →L[ℂ] H) := by
    rw [spectrum_imaginaryPart' (a + I • b)]
    exact ⟨t, t.2, rfl⟩
  rw [imaginaryPart_add_I_smul ha hb] at h
  convert h using 2
  exact borelExtension_spectrumImSymbol ha hb hab

omit [CompleteSpace H] in
theorem measurable_reIm : Measurable fun z : spectrum ℂ (a + I • b) => ((z : ℂ).re, (z : ℂ).im) :=
  ((continuous_re.comp continuous_subtype_val).prodMk
    (continuous_im.comp continuous_subtype_val)).measurable

/-- The joint spectral resolution of commuting bounded self-adjoint operators `a` and `b`: the
spectral resolution of the normal operator `a + i b`, carried to `ℝ × ℝ` by
`z ↦ (re z, im z)`. -/
def jointSpectralResolution : ResolutionOfIdentity (ℝ × ℝ) H :=
  (realCfcHom (isStarNormal_add_I_smul ha hb hab)).resolutionOfIdentity.map
    (fun z => ((z : ℂ).re, (z : ℂ).im)) measurable_reIm

/-- The first marginal of the joint spectral resolution is the spectral resolution of `a`. -/
theorem jointSpectralResolution_map_fst :
    (jointSpectralResolution ha hb hab).map Prod.fst measurable_fst =
      realSpectralResolution ha := by
  set Φ := realCfcHom (isStarNormal_add_I_smul ha hb hab)
  rw [realSpectralResolution_congr (borelExtension_spectrumReSymbol ha hb hab).symm ha
    (Φ.isSelfAdjoint_borelExtension _)]
  refine ResolutionOfIdentity.ext fun S hS => ?_
  rw [ResolutionOfIdentity.map_apply _ _ _ S hS, jointSpectralResolution,
    ResolutionOfIdentity.map_apply _ _ _ _ (measurable_fst hS), realSpectralResolution_apply _ hS,
    StarAlgHom.borelExtension_comp_of_measurable Φ spectrumReSymbol.continuous.measurable
      (re_mem_spectrum ha hb hab) ((measurable_one.indicator (measurable_subtype_coe hS)))
      ⟨1, Set.abs_indicator_one_le _⟩,
    StarAlgHom.resolutionOfIdentity_apply _ (measurable_reIm (measurable_fst hS))]
  congr 1

/-- The second marginal of the joint spectral resolution is the spectral resolution of `b`. -/
theorem jointSpectralResolution_map_snd :
    (jointSpectralResolution ha hb hab).map Prod.snd measurable_snd =
      realSpectralResolution hb := by
  set Φ := realCfcHom (isStarNormal_add_I_smul ha hb hab)
  rw [realSpectralResolution_congr (borelExtension_spectrumImSymbol ha hb hab).symm hb
    (Φ.isSelfAdjoint_borelExtension _)]
  refine ResolutionOfIdentity.ext fun S hS => ?_
  rw [ResolutionOfIdentity.map_apply _ _ _ S hS, jointSpectralResolution,
    ResolutionOfIdentity.map_apply _ _ _ _ (measurable_snd hS), realSpectralResolution_apply _ hS,
    StarAlgHom.borelExtension_comp_of_measurable Φ spectrumImSymbol.continuous.measurable
      (im_mem_spectrum ha hb hab) ((measurable_one.indicator (measurable_subtype_coe hS)))
      ⟨1, Set.abs_indicator_one_le _⟩,
    StarAlgHom.resolutionOfIdentity_apply _ (measurable_reIm (measurable_snd hS))]
  congr 1

/-- `E (S ×ˢ T) = E_a S * E_b T`. -/
theorem jointSpectralResolution_prod {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    jointSpectralResolution ha hb hab (S ×ˢ T)
      = realSpectralResolution ha S * realSpectralResolution hb T := by
  rw [← jointSpectralResolution_map_fst ha hb hab, ← jointSpectralResolution_map_snd ha hb hab,
    ResolutionOfIdentity.map_apply _ _ _ S hS, ResolutionOfIdentity.map_apply _ _ _ T hT,
    ← ResolutionOfIdentity.inter _ (measurable_fst hS) (measurable_snd hT)]
  rfl

end Joint

/-! ### The joint spectral resolution of a finite commuting family -/

section Family

variable {ι : Type*} (a : ι → H →L[ℂ] H)

/-- The closed ⋆-subalgebra generated by a family of operators. -/
def familyAlgebra : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (Set.range a)).topologicalClosure

instance isClosed_familyAlgebra : IsClosed (familyAlgebra a : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem mem_familyAlgebra (i : ι) : a i ∈ familyAlgebra a :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)

/-- The joint spectrum map `χ ↦ (Re χ(aᵢ))ᵢ` on the characters of the generated algebra. -/
def jointSpectrumMap (χ : WeakDual.characterSpace ℂ (familyAlgebra a)) : ι → ℝ :=
  fun i ↦ (χ ⟨a i, mem_familyAlgebra a i⟩).re

theorem continuous_jointSpectrumMap : Continuous (jointSpectrumMap a) :=
  continuous_pi fun _ ↦ Complex.continuous_re.comp
    ((WeakDual.eval_continuous _).comp continuous_subtype_val)

/-- The joint spectrum of a family: the values `(χ(aᵢ))ᵢ` of the characters of the generated
closed ⋆-subalgebra. -/
def jointSpectrum : Set (ι → ℝ) := Set.range (jointSpectrumMap a)

instance : CompactSpace (jointSpectrum a) :=
  isCompact_iff_compactSpace.1 (isCompact_range (continuous_jointSpectrumMap a))

variable {a} (ha : ∀ i, IsSelfAdjoint (a i)) (hc : ∀ i j, Commute (a i) (a j))

include ha hc in
/-- A commuting family of self-adjoint operators generates a commutative C⋆-algebra. -/
theorem isMulCommutative_familyAlgebra : IsMulCommutative (familyAlgebra a) := by
  have : IsMulCommutative (StarAlgebra.adjoin ℂ (Set.range a)) :=
    StarAlgebra.isMulCommutative_adjoin ℂ (by rintro _ ⟨i, rfl⟩; exact (ha i).isStarNormal)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hc i j)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; rw [(ha j).star_eq]; exact hc i j)
  exact StarSubalgebra.isMulCommutative_topologicalClosure _

open scoped IsMulCommutative in
/-- The joint continuous calculus of a commuting family of self-adjoint operators: the
⋆-representation `f ↦ Γ⁻¹(f ∘ (χ ↦ (χ(aᵢ))ᵢ))` of the continuous functions on the joint spectrum,
`Γ` the Gelfand transform of the generated commutative C⋆-algebra. -/
noncomputable def familyRep : C(jointSpectrum a, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) :=
  letI := isMulCommutative_familyAlgebra ha hc
  ((familyAlgebra a).subtype.restrictScalars ℝ).comp <|
    ((gelfandStarTransform (familyAlgebra a)).symm.toStarAlgHom.restrictScalars ℝ).comp <|
      (ContinuousMap.compStarAlgHom' ℝ ℂ
        ⟨Set.rangeFactorization (jointSpectrumMap a),
          (continuous_jointSpectrumMap a).subtype_mk _⟩).comp
        (ContinuousMap.compStarAlgHom (jointSpectrum a) (StarAlgHom.ofId ℝ ℂ)
          Complex.continuous_ofReal)

/-- The coordinate `q ↦ qᵢ` on the joint spectrum. -/
def jointSpectrumCoord (i : ι) : C(jointSpectrum a, ℝ) :=
  ⟨fun q ↦ (q : ι → ℝ) i, (continuous_apply i).comp continuous_subtype_val⟩

include ha in
/-- The characters take real values at the self-adjoint generators. -/
theorem character_apply_eq_re (χ : WeakDual.characterSpace ℂ (familyAlgebra a)) (i : ι) :
    ((χ ⟨a i, mem_familyAlgebra a i⟩).re : ℂ) = χ ⟨a i, mem_familyAlgebra a i⟩ := by
  have hs : star (⟨a i, mem_familyAlgebra a i⟩ : familyAlgebra a) = ⟨a i, mem_familyAlgebra a i⟩ :=
    Subtype.ext (ha i).star_eq
  have h := map_star χ (⟨a i, mem_familyAlgebra a i⟩ : familyAlgebra a)
  rw [hs] at h
  exact Complex.conj_eq_iff_re.1 h.symm

open scoped IsMulCommutative in
/-- The joint calculus sends the coordinates to the generators. -/
theorem familyRep_jointSpectrumCoord (i : ι) : familyRep ha hc (jointSpectrumCoord i) = a i := by
  let := isMulCommutative_familyAlgebra ha hc
  have hg : (ContinuousMap.compStarAlgHom' ℝ ℂ
      ⟨Set.rangeFactorization (jointSpectrumMap a),
        (continuous_jointSpectrumMap a).subtype_mk _⟩).comp
      (ContinuousMap.compStarAlgHom (jointSpectrum a) (StarAlgHom.ofId ℝ ℂ)
        Complex.continuous_ofReal) (jointSpectrumCoord i) =
      gelfandStarTransform (familyAlgebra a) ⟨a i, mem_familyAlgebra a i⟩ := by
    ext χ
    simp only [gelfandStarTransform_apply_apply]
    exact character_apply_eq_re ha χ i
  simp only [familyRep, StarAlgHom.comp_apply]
  rw [hg]
  simp

variable [Fintype ι]

include hc in
theorem jointSpectrumCoord_mem_spectrum (i : ι) (q : jointSpectrum a) :
    jointSpectrumCoord i q ∈
      spectrum ℝ ((familyRep ha hc).borelExtension (jointSpectrumCoord i)) := by
  rw [StarAlgHom.borelExtension_coe, familyRep_jointSpectrumCoord ha hc]
  obtain ⟨_, χ, rfl⟩ := q
  have h₁ := WeakDual.CharacterSpace.apply_mem_spectrum χ ⟨a i, mem_familyAlgebra a i⟩
  rw [StarSubalgebra.spectrum_eq] at h₁
  rw [← character_apply_eq_re ha χ i] at h₁
  exact (spectrum.algebraMap_mem_iff ℂ).1 h₁

/-- The joint spectral resolution of a finite commuting family of bounded self-adjoint
operators: the resolution of the identity of their joint continuous calculus, carried from the
joint spectrum to `ι → ℝ`. -/
noncomputable def jointSpectralResolutionPi : ResolutionOfIdentity (ι → ℝ) H :=
  (familyRep ha hc).resolutionOfIdentity.map Subtype.val measurable_subtype_coe

/-- The marginals of the joint spectral resolution are the spectral resolutions of the
operators. -/
theorem jointSpectralResolutionPi_map_eval (i : ι) :
    (jointSpectralResolutionPi ha hc).map (fun q ↦ q i) (measurable_pi_apply i) =
      realSpectralResolution (ha i) := by
  set Φ := familyRep ha hc
  rw [realSpectralResolution_congr
    ((StarAlgHom.borelExtension_coe Φ (jointSpectrumCoord i)).trans
      (familyRep_jointSpectrumCoord ha hc i)).symm (ha i) (Φ.isSelfAdjoint_borelExtension _)]
  refine ResolutionOfIdentity.ext fun S hS => ?_
  rw [ResolutionOfIdentity.map_apply _ _ _ S hS, jointSpectralResolutionPi,
    ResolutionOfIdentity.map_apply _ _ _ _ (measurable_pi_apply i hS),
    realSpectralResolution_apply _ hS,
    StarAlgHom.borelExtension_comp_of_measurable Φ (jointSpectrumCoord i).continuous.measurable
      (jointSpectrumCoord_mem_spectrum ha hc i)
      ((measurable_one.indicator (measurable_subtype_coe hS))) ⟨1, Set.abs_indicator_one_le _⟩,
    StarAlgHom.resolutionOfIdentity_apply _
      (measurable_subtype_coe (measurable_pi_apply i hS))]
  congr 1

end Family

end ContinuousLinearMap
