/-
Copyright (c) 2026 Physlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.JointSpectralResolution
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.SpectralTheoremNormal

/-!
# Joint spectral measure of unbounded normal operators

A finite family of strongly commuting normal operators has a joint projection-valued measure on
the complex coordinate space.

## i. Overview

The joint resolution of the bounded transforms gives a resolution on complex coordinates.
Applying the inverse bounded transform in each coordinate yields the spectral marginals of
the unbounded operators.

## ii. Key results

* `LinearPMap.jointSpectralMeasure` constructs the joint projection-valued measure.
* `LinearPMap.jointSpectralMeasure_map_eval` identifies each scalar marginal.
* `LinearPMap.jointSpectralMeasure_diagonalizes` recovers the domain and quadratic form.
* `LinearPMap.eq_spectralIntegral_jointSpectralMeasure` reconstructs each operator.
* `LinearPMap.jointSpectralMeasure_unique` characterizes the resolution by these marginals.

## iii. Table of contents

- A. Strong commutation
- B. Scalar measures and uniqueness from marginals
- C. Joint spectral measure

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

/-- The joint resolution of the bounded transforms in complex coordinates. -/
noncomputable def boundedJointSpectralMeasure (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) : ResolutionOfIdentity (ι → ℂ) H :=
  jointNormalSpectralResolution (a := boundedTransform ∘ T)
    (fun i ↦ (hN i).isStarNormal_boundedTransform) hC

lemma boundedJointSpectralMeasure_map_eval (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (i : ι) :
    (boundedJointSpectralMeasure hN hC).map (eval i) (measurable_pi_apply i) =
      ((realCfcHom (hN i).isStarNormal_boundedTransform).resolutionOfIdentity).map
        Subtype.val measurable_subtype_coe :=
  jointNormalSpectralResolution_map_eval (a := boundedTransform ∘ T)
    (fun j ↦ (hN j).isStarNormal_boundedTransform) hC i

/-- Joint projection-valued measure of a finite family of strongly commuting normal operators. -/
noncomputable def jointSpectralMeasure (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) : ResolutionOfIdentity (ι → ℂ) H :=
  (boundedJointSpectralMeasure hN hC).map (fun q i ↦ betaInv (q i))
    (Measurable.of_eval (fun i ↦ measurable_betaInv.comp (measurable_pi_apply i)))

/-- Pushing the joint resolution along a coordinate gives that operator's resolution. -/
lemma jointSpectralMeasure_resolution_map_eval (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (i : ι) :
    (jointSpectralMeasure hN hC).map (eval i) (measurable_pi_apply i) =
      normalSpectralResolution (hN i) := by
  rw [jointSpectralMeasure, map_map]
  change (boundedJointSpectralMeasure hN hC).map (betaInv ∘ eval i)
    (measurable_betaInv.comp (measurable_pi_apply i)) = _
  rw [← map_map _ (measurable_pi_apply i) measurable_betaInv,
    boundedJointSpectralMeasure_map_eval, map_map]
  rfl

/-- The scalar marginal in a coordinate is the spectral measure of its normal operator. -/
lemma jointSpectralMeasure_map_eval (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (i : ι) (x : H) :
    ((jointSpectralMeasure hN hC).scalarMeasure x).map (eval i) = spectralMeasureC (T i) x := by
  rw [← scalarMeasure_map _ (measurable_pi_apply i), jointSpectralMeasure_resolution_map_eval,
    normalSpectralResolution_scalarMeasure]

/-- Each operator is the spectral integral of its coordinate against the joint resolution. -/
lemma eq_spectralIntegral_jointSpectralMeasure (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (i : ι) :
    T i = (jointSpectralMeasure hN hC).spectralIntegral (eval i) (measurable_pi_apply i) := by
  calc
    T i = (normalSpectralResolution (hN i)).spectralIntegral id measurable_id :=
      eq_spectralIntegral_normalSpectralResolution (hN i)
    _ = ((jointSpectralMeasure hN hC).map (eval i) (measurable_pi_apply i)).spectralIntegral
        id measurable_id := by rw [jointSpectralMeasure_resolution_map_eval]
    _ = _ := (jointSpectralMeasure hN hC).spectralIntegral_map (measurable_pi_apply i) measurable_id

/-- Each coordinate of the joint measure gives the operator domain and quadratic form. -/
lemma jointSpectralMeasure_diagonalizes (hN : ∀ i, (T i).IsNormal)
    (hC : Pairwise (StronglyCommute on T)) (i : ι) (x : H) :
    (x ∈ (T i).domain ↔
      ∫⁻ z, ENNReal.ofReal (‖z i‖ ^ 2) ∂((jointSpectralMeasure hN hC).scalarMeasure x) < ⊤) ∧
    ∀ hx : x ∈ (T i).domain,
      inner ℂ x (T i ⟨x, hx⟩) =
        ∫ z, z i ∂((jointSpectralMeasure hN hC).scalarMeasure x) := by
  rw [eq_spectralIntegral_jointSpectralMeasure hN hC i]
  exact ⟨(jointSpectralMeasure hN hC).mem_spectralIntegral_domain_iff (measurable_pi_apply i) x,
    fun hx ↦ (jointSpectralMeasure hN hC).spectralIntegral_inner_self (measurable_pi_apply i)
      ⟨x, hx⟩⟩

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
