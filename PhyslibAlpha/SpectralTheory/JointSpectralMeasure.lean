/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.JointSpectralResolution
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SpectralTheoremNormal

/-!
# Joint spectral measure of unbounded normal operators

A finite family of strongly commuting normal operators has a joint projection-valued measure on
the complex coordinate space.

## i. Overview

The joint resolution of the real and imaginary parts of the bounded transforms gives a resolution
on complex coordinates. Applying the inverse bounded transform in each coordinate yields the
spectral marginals of the unbounded operators.

## ii. Key results

* `LinearPMap.jointSpectralMeasure` constructs the joint projection-valued measure.
* `LinearPMap.jointSpectralMeasure_map_eval` identifies each scalar marginal.
* `LinearPMap.jointSpectralMeasure_diagonalizes` recovers the domain and quadratic form.
* `LinearPMap.jointSpectralMeasure_unique` characterizes the resolution by these marginals.

## iii. Table of contents

* A. Strong commutation
* B. Scalar measures and uniqueness from marginals
* C. Joint spectral measure

## iv. References

The single-operator spectral theorem and the bounded joint resolution are documented in the
imported modules.
-/

@[expose] public section

open MeasureTheory Function ContinuousLinearMap
open scoped ENNReal ComplexStarModule

/-! ## A. Strong commutation -/

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- Strong commutation expressed using the bounded transforms and their adjoints. -/
def StronglyCommute (S T : H →ₗ.[ℂ] H) : Prop :=
  Commute (boundedTransform S) (boundedTransform T) ∧
  Commute (boundedTransform S) (star (boundedTransform T))

end LinearPMap

/-! ## B. Scalar measures and uniqueness from marginals -/

namespace MeasureTheory.ResolutionOfIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The scalar spectral measure of a vector for a resolution of the identity. -/
noncomputable def scalarMeasure (E : ResolutionOfIdentity X H) (x : H) : Measure X :=
  VectorMeasure.variation (E.toComplexMeasure x x)

lemma scalarMeasure_apply (E : ResolutionOfIdentity X H) (x : H)
    {s : Set X} (hs : MeasurableSet s) :
    E.scalarMeasure x s = ENNReal.ofReal (‖E s x‖ ^ 2) :=
  E.toComplexMeasure_self_variation_apply x s hs

lemma scalarMeasure_map (E : ResolutionOfIdentity X H) {f : X → Y}
    (hf : Measurable f) (x : H) :
    (E.map f hf).scalarMeasure x = (E.scalarMeasure x).map f := by
  ext s hs
  rw [scalarMeasure_apply _ _ hs, Measure.map_apply hf hs,
    scalarMeasure_apply _ _ (hf hs), map_apply E f hf s hs]

/-- The two coordinate resolutions determine a resolution on a product. -/
lemma ext_of_map_fst_snd {E F : ResolutionOfIdentity (X × Y) H}
    (h₁ : E.map Prod.fst measurable_fst = F.map Prod.fst measurable_fst)
    (h₂ : E.map Prod.snd measurable_snd = F.map Prod.snd measurable_snd) : E = F := by
  have hrect (s : Set X) (t : Set Y) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      E (s ×ˢ t) = F (s ×ˢ t) := by
    change E (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t) = F (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t)
    rw [E.inter (measurable_fst hs) (measurable_snd ht),
      F.inter (measurable_fst hs) (measurable_snd ht),
      ← map_apply E _ measurable_fst s hs, ← map_apply E _ measurable_snd t ht,
      h₁, h₂, map_apply F _ measurable_fst s hs, map_apply F _ measurable_snd t ht]
  have hvec : E.toVectorMeasure = F.toVectorMeasure := by
    refine VectorMeasure.ext_of_generateFrom _ ?_ generateFrom_prod.symm isPiSystem_prod ?_
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      exact hrect s t hs ht
    · exact E.univ.trans F.univ.symm
  exact ResolutionOfIdentity.ext (fun s _ ↦ congrArg (· s) hvec)

/-- The scalar measures of all vectors determine the orthogonal projections. -/
lemma ext_of_scalarMeasure {E F : ResolutionOfIdentity X H}
    (h : ∀ x, E.scalarMeasure x = F.scalarMeasure x) : E = F := by
  apply ResolutionOfIdentity.ext
  intro s hs
  have he (P : ResolutionOfIdentity X H) (x : H) :
      inner ℂ (P s x) x = (‖P s x‖ ^ 2 : ℝ) := by
    calc
      inner ℂ (P s x) x = inner ℂ x (P s x) := by
        simpa only [(P.selfAdjoint s hs).star_eq] using
          (ContinuousLinearMap.star_inner_right (P s) x x).symm
      _ = inner ℂ (P s x) (P s x) := P.inner_apply_eq_inner_apply_apply s hs x x
      _ = _ := by
        apply Complex.ext
        · exact inner_self_eq_norm_sq (𝕜 := ℂ) _
        · exact inner_self_im (𝕜 := ℂ) _
  have hop : (E s).toLinearMap = (F s).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    have hm := congrArg (· s) (h x)
    rw [scalarMeasure_apply _ _ hs, scalarMeasure_apply _ _ hs] at hm
    have hn := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at hn
    change inner ℂ (E s x) x = inner ℂ (F s x) x
    rw [he E x, he F x, hn]
  exact ContinuousLinearMap.ext (LinearMap.congr_fun hop)

/-- Coordinate resolutions determine a resolution on a product of measurable spaces. -/
lemma ext_of_map_eval {ι : Type*} {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)]
    {E F : ResolutionOfIdentity (∀ i, Z i) H}
    (h : ∀ i, E.map (eval i) (measurable_pi_apply i) =
      F.map (eval i) (measurable_pi_apply i)) : E = F := by
  classical
  have hbox (t : ∀ i, Set (Z i)) (ht : ∀ i, MeasurableSet (t i)) (s : Finset ι) :
      E ((s : Set ι).pi t) = F ((s : Set ι).pi t) := by
    induction s using Finset.induction_on with
    | empty => simp [E.univ, F.univ]
    | insert i s _ ih =>
      have hset : ((↑(insert i s) : Set ι).pi t) = eval i ⁻¹' t i ∩ (s : Set ι).pi t := by
        ext q
        simp [Set.mem_pi]
      have hmeas : MeasurableSet ((s : Set ι).pi t) :=
        MeasurableSet.pi s.countable_toSet (fun j _ ↦ ht j)
      rw [hset, E.inter (measurable_pi_apply i (ht i)) hmeas,
        F.inter (measurable_pi_apply i (ht i)) hmeas, ih,
        ← map_apply E _ (measurable_pi_apply i) (t i) (ht i), h i,
        map_apply F _ (measurable_pi_apply i) (t i) (ht i)]
  have hvec : E.toVectorMeasure = F.toVectorMeasure := by
    refine VectorMeasure.ext_of_generateFrom _ ?_ generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
    · rintro _ ⟨s, t, ht, rfl⟩
      exact hbox t (Set.mem_univ_pi.mp ht) s
    · exact E.univ.trans F.univ.symm
  exact ResolutionOfIdentity.ext (fun s _ ↦ congrArg (· s) hvec)

end MeasureTheory.ResolutionOfIdentity

/-! ## C. Joint spectral measure -/

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]
variable {T : ι → H →ₗ.[ℂ] H}

open ResolutionOfIdentity

/-- The real and imaginary parts of the bounded transforms indexed by a disjoint sum. -/
noncomputable def boundedTransformParts (T : ι → H →ₗ.[ℂ] H) : ι ⊕ ι → H →L[ℂ] H :=
  Sum.elim (fun i ↦ ℜ (boundedTransform (T i))) (fun i ↦ ℑ (boundedTransform (T i)))

omit [Fintype ι] in
lemma isSelfAdjoint_boundedTransformParts (T : ι → H →ₗ.[ℂ] H) (k : ι ⊕ ι) :
    IsSelfAdjoint (boundedTransformParts T k) := by
  cases k
  · exact (ℜ (boundedTransform (T _))).property
  · exact (ℑ (boundedTransform (T _))).property

omit [Fintype ι] in
lemma commute_boundedTransformParts (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (k l : ι ⊕ ι) :
    Commute (boundedTransformParts T k) (boundedTransformParts T l) := by
  have h (i j : ι) : StronglyCommute (T i) (T j) := by
    by_cases hij : i = j
    · subst j
      exact ⟨Commute.refl _, (hN i).isStarNormal_boundedTransform.star_comm_self.symm⟩
    · exact hC hij
  have hc (i j : ι) :
      Commute (boundedTransform (T i)) (boundedTransform (T j)) ∧
      Commute (boundedTransform (T i)) (star (boundedTransform (T j))) ∧
      Commute (star (boundedTransform (T i))) (boundedTransform (T j)) ∧
      Commute (star (boundedTransform (T i))) (star (boundedTransform (T j))) :=
    ⟨(h i j).1, (h i j).2, commute_star_comm.mpr (h i j).2, commute_star_star.mpr (h i j).1⟩
  rcases k with i | i <;> rcases l with j | j <;> obtain ⟨h₁, h₂, h₃, h₄⟩ := hc i j
  · simpa only [boundedTransformParts, Sum.elim_inl, realPart_apply_coe] using
      (((h₁.add_right h₂).add_left (h₃.add_right h₄)).smul_left ((2 : ℝ)⁻¹)
        |>.smul_right ((2 : ℝ)⁻¹))
  · simpa only [boundedTransformParts, Sum.elim_inl, Sum.elim_inr, realPart_apply_coe,
      imaginaryPart_apply_coe] using
      (((h₁.sub_right h₂).add_left (h₃.sub_right h₄)).smul_left ((2 : ℝ)⁻¹)
        |>.smul_right ((2 : ℝ)⁻¹) |>.smul_right (-Complex.I))
  · simpa only [boundedTransformParts, Sum.elim_inl, Sum.elim_inr, realPart_apply_coe,
      imaginaryPart_apply_coe] using
      (((h₁.add_right h₂).sub_left (h₃.add_right h₄)).smul_left ((2 : ℝ)⁻¹)
        |>.smul_left (-Complex.I) |>.smul_right ((2 : ℝ)⁻¹))
  · simpa only [boundedTransformParts, Sum.elim_inr, imaginaryPart_apply_coe] using
      (((h₁.sub_right h₂).sub_left (h₃.sub_right h₄)).smul_left ((2 : ℝ)⁻¹)
        |>.smul_left (-Complex.I) |>.smul_right ((2 : ℝ)⁻¹) |>.smul_right (-Complex.I))

/-- The joint resolution of the real and imaginary parts of the bounded transforms. -/
noncomputable def boundedTransformPartsResolution (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) : ResolutionOfIdentity (ι ⊕ ι → ℝ) H :=
  jointSpectralResolutionPi (isSelfAdjoint_boundedTransformParts T)
    (commute_boundedTransformParts hN hC)

/-- The two real coordinates of a single complex coordinate. -/
def partsEval (i : ι) (q : ι ⊕ ι → ℝ) : ℝ × ℝ :=
  (q (.inl i), q (.inr i))

omit [Fintype ι] in
lemma measurable_partsEval (i : ι) : Measurable (partsEval i) :=
  (measurable_pi_apply (Sum.inl i : ι ⊕ ι)).prodMk
    (measurable_pi_apply (Sum.inr i : ι ⊕ ι))

lemma boundedTransformPartsResolution_map_partsEval
    (hN : ∀ i, (T i).IsNormal) (hC : Pairwise (StronglyCommute on T)) (i : ι) :
    (boundedTransformPartsResolution hN hC).map (partsEval i) (measurable_partsEval i) =
      jointSpectralResolution (isSelfAdjoint_boundedTransformParts T (.inl i))
        (isSelfAdjoint_boundedTransformParts T (.inr i))
        (commute_boundedTransformParts hN hC (.inl i) (.inr i)) := by
  apply ext_of_map_fst_snd
  · rw [map_map, jointSpectralResolution_map_fst]
    exact jointSpectralResolutionPi_map_eval _ _ (Sum.inl i : ι ⊕ ι)
  · rw [map_map, jointSpectralResolution_map_snd]
    exact jointSpectralResolutionPi_map_eval _ _ (Sum.inr i : ι ⊕ ι)

lemma jointSpectralResolution_map_complex {a b Z : H →L[ℂ] H}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hab : Commute a b)
    (hZ : IsStarNormal Z) (h : a + Complex.I • b = Z) :
    (jointSpectralResolution ha hb hab).map Complex.equivRealProdCLM.symm
        Complex.equivRealProdCLM.symm.continuous.measurable =
      (realCfcHom hZ).resolutionOfIdentity.map Subtype.val measurable_subtype_coe := by
  subst Z
  rw [jointSpectralResolution, map_map]
  apply ResolutionOfIdentity.ext
  intro s hs
  rw [map_apply _ _ _ s hs, map_apply _ _ _ s hs]
  congr 1

/-- Assemble complex coordinates from their real and imaginary parts. -/
noncomputable def complexCoordinate (i : ι) : (ι ⊕ ι → ℝ) → ℂ :=
  Complex.equivRealProdCLM.symm ∘ partsEval i

omit [Fintype ι] in
lemma measurable_complexCoordinate (i : ι) : Measurable (complexCoordinate i) :=
  Complex.equivRealProdCLM.symm.continuous.measurable.comp (measurable_partsEval i)

/-- The joint resolution of the bounded transforms in complex coordinates. -/
noncomputable def boundedJointSpectralMeasure (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) : ResolutionOfIdentity (ι → ℂ) H :=
  (boundedTransformPartsResolution hN hC).map (fun q i ↦ complexCoordinate i q)
    (Measurable.of_eval measurable_complexCoordinate)

lemma boundedJointSpectralMeasure_map_eval (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (i : ι) :
    (boundedJointSpectralMeasure hN hC).map (eval i) (measurable_pi_apply i) =
      ((realCfcHom (hN i).isStarNormal_boundedTransform).resolutionOfIdentity).map
        Subtype.val measurable_subtype_coe := by
  rw [boundedJointSpectralMeasure, map_map]
  have hc := Complex.equivRealProdCLM.symm.continuous.measurable
  change ((boundedTransformPartsResolution hN hC).map
    (Complex.equivRealProdCLM.symm ∘ partsEval i) (hc.comp (measurable_partsEval i))) = _
  rw [← map_map _ (measurable_partsEval i) hc, boundedTransformPartsResolution_map_partsEval]
  exact jointSpectralResolution_map_complex _ _ _ _ (realPart_add_I_smul_imaginaryPart _)

/-- Joint projection-valued measure of a finite family of strongly commuting normal operators. -/
noncomputable def jointSpectralMeasure (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) : ResolutionOfIdentity (ι → ℂ) H :=
  (boundedJointSpectralMeasure hN hC).map (fun q i ↦ betaInv (q i))
    (Measurable.of_eval (fun i ↦ measurable_betaInv.comp (measurable_pi_apply i)))

/-- The scalar marginal in a coordinate is the spectral measure of its normal operator. -/
lemma jointSpectralMeasure_map_eval (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (i : ι) (x : H) :
    ((jointSpectralMeasure hN hC).scalarMeasure x).map (eval i) = spectralMeasureC (T i) x := by
  rw [← scalarMeasure_map _ (measurable_pi_apply i), jointSpectralMeasure, map_map]
  change (((boundedJointSpectralMeasure hN hC).map (betaInv ∘ eval i)
    (measurable_betaInv.comp (measurable_pi_apply i))).scalarMeasure x) = _
  rw [← map_map _ (measurable_pi_apply i) measurable_betaInv,
    boundedJointSpectralMeasure_map_eval, map_map, scalarMeasure_map, scalarMeasure,
    StarAlgHom.variation_toComplexMeasure_self_eq_spectralMeasure, spectralMeasureC_def (hN i)]
  rfl

/-- Each coordinate of the joint measure gives the operator domain and quadratic form. -/
lemma jointSpectralMeasure_diagonalizes (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (i : ι) (x : H) :
    (x ∈ (T i).domain ↔
      ∫⁻ z, ENNReal.ofReal (‖z i‖ ^ 2) ∂((jointSpectralMeasure hN hC).scalarMeasure x) < ⊤) ∧
    ∀ hx : x ∈ (T i).domain,
      inner ℂ x (T i ⟨x, hx⟩) =
        ∫ z, z i ∂((jointSpectralMeasure hN hC).scalarMeasure x) := by
  have hm := jointSpectralMeasure_map_eval hN hC i x
  constructor
  · rw [← lintegral_map (measurable_norm.pow_const 2).ennreal_ofReal (measurable_pi_apply i),
      hm]
    exact mem_domain_iff_lintegral_spectralMeasureC (hN i)
  · intro hx
    calc
      inner ℂ x (T i ⟨x, hx⟩) = ∫ z, z ∂spectralMeasureC (T i) x :=
        inner_self_apply_eq_integral_spectralMeasureC (hN i) ⟨x, hx⟩
      _ = ∫ z, z i ∂((jointSpectralMeasure hN hC).scalarMeasure x) := by
        rw [← hm]
        exact integral_map (φ := (eval i : (ι → ℂ) → ℂ)) (f := id)
          (measurable_pi_apply i).aemeasurable
          measurable_id.aestronglyMeasurable

/-- The scalar spectral marginals determine the joint resolution of the identity. -/
lemma jointSpectralMeasure_unique (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (E : ResolutionOfIdentity (ι → ℂ) H)
    (hE : ∀ i x, (E.scalarMeasure x).map (eval i) = spectralMeasureC (T i) x) :
    E = jointSpectralMeasure hN hC := by
  apply ext_of_map_eval
  intro i
  apply ext_of_scalarMeasure
  intro x
  rw [scalarMeasure_map, scalarMeasure_map, hE, jointSpectralMeasure_map_eval]

end LinearPMap
