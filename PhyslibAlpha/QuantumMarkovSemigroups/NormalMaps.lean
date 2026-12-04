/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ProbabilisticTheory.WStarAlgebra.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Normal bounded endomorphisms of a W⋆-algebra

The normal bounded endomorphisms of a W⋆-algebra form a norm-closed subalgebra.

## i. Overview

Normal endomorphisms preserve the predual under pullback of functionals.
They form a norm-closed subalgebra for composition.

## ii. Key results

* `WStarAlgebraStructure.normalEndomorphisms` is the subalgebra of normal endomorphisms.
* `WStarAlgebraStructure.isClosed_normalEndomorphisms` gives its norm closure.

## iii. Table of contents

- A. Predual functionals
- B. Normality and the exponential

## iv. References

* None.

-/

@[expose] public section

open ContinuousLinearMap Filter NormedSpace Set TopologicalSpace
open scoped Topology

namespace PhyslibAlpha.ProbabilisticTheory.WStarAlgebraStructure

variable {A : Type*} [WStarAlgebraStructure A]

/-! ## A. Predual functionals -/

/-- The chosen predual embeds isometrically into the norm dual of the W⋆-algebra. -/
noncomputable def predualPairingIsometry : Predual A →ₗᵢ[ℂ] StrongDual ℂ A where
  toFun := predualPairing
  map_add' ξ η := by ext a; exact map_add (toDual a) ξ η
  map_smul' c ξ := by ext a; exact map_smul (toDual a) c ξ
  norm_map' ξ := by
    refine le_antisymm ((predualPairing ξ).opNorm_le_bound (norm_nonneg ξ) fun a => ?_) ?_
    · rw [mul_comm]
      exact norm_predualPairing_apply ξ a
    · obtain ⟨f, hf, heval⟩ := exists_dual_vector'' ℂ ξ
      let a := (toDual (A := A)).symm f
      have ha : ‖a‖ ≤ 1 := by simpa [a] using hf
      calc
        ‖ξ‖ = ‖predualPairing ξ a‖ := by simp [a, heval]
        _ ≤ ‖predualPairing ξ‖ := (predualPairing ξ).unit_le_opNorm a ha

/-- Predual functionals are a norm-closed subset of the norm dual. -/
lemma isClosed_range_predualPairing : IsClosed (range (predualPairing (A := A))) :=
  predualPairingIsometry.isometry.isClosedEmbedding.isClosed_range

/-! ## B. Normality and the exponential -/

/-- A bounded map is normal if pulling back each predual functional gives a predual functional. -/
def IsNormalMap (L : A →L[ℂ] A) : Prop :=
  ∀ ξ : Predual A, ∃ η : Predual A, ∀ a : A, predualPairing ξ (L a) = predualPairing η a

/-- The predual criterion for normality is equivalent to weak-star continuity. -/
lemma isNormalMap_iff_weakStar_continuous (L : A →L[ℂ] A) :
    IsNormalMap L ↔ Continuous[weakStarTopology A, weakStarTopology A] L := by
  let e : A ≃ₗ[ℂ] WeakDual ℂ (Predual A) :=
    (toDual (A := A)).toLinearEquiv.trans StrongDual.toWeakDual
  have hes : Continuous[inferInstance, weakStarTopology A] e.symm := by
    apply continuous_induced_rng.2
    change Continuous (e ∘ e.symm)
    rw [show (e ∘ e.symm) = id from funext e.apply_symm_apply]
    exact continuous_id
  constructor
  · intro h
    apply continuous_induced_rng.2
    change Continuous[weakStarTopology A, inferInstance] (e ∘ L)
    refine @WeakBilin.continuous_of_continuous_eval A ℂ _ _ _ _ _ _ _ _
      (topDualPairing ℂ (Predual A)) (weakStarTopology A) _ ?_
    intro ξ
    obtain ⟨η, hη⟩ := h ξ
    change Continuous[weakStarTopology A, inferInstance] (fun a => predualPairing ξ (L a))
    simpa only [hη] using predualPairing_weakStar_continuous η
  · intro h ξ
    let f : WeakDual ℂ (Predual A) →L[ℂ] ℂ :=
      { toLinearMap := (predualPairing ξ).toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)
        cont := by
          exact @Continuous.comp _ A ℂ _ (weakStarTopology A) _ _ _
            (predualPairing_weakStar_continuous ξ)
            (@Continuous.comp _ A A _ (weakStarTopology A) (weakStarTopology A) _ _ h hes) }
    obtain ⟨η, hη⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℂ (Predual A)) f
    refine ⟨η, fun a => ?_⟩
    have ha := DFunLike.congr_fun hη (e a)
    change predualPairing η a = predualPairing ξ (L (e.symm (e a))) at ha
    rw [e.symm_apply_apply] at ha
    exact ha.symm

/-- Normal bounded endomorphisms form a complex subalgebra for composition. -/
def normalEndomorphisms (A : Type*) [WStarAlgebraStructure A] : Subalgebra ℂ (A →L[ℂ] A) where
  carrier := {L | IsNormalMap L}
  add_mem' {F G} hF hG ξ := by
    obtain ⟨η, hη⟩ := hF ξ
    obtain ⟨ζ, hζ⟩ := hG ξ
    refine ⟨η + ζ, fun a => ?_⟩
    simp only [add_apply, map_add, hη a, hζ a, predualPairing_apply]
  mul_mem' {F G} hF hG ξ := by
    obtain ⟨η, hη⟩ := hF ξ
    obtain ⟨ζ, hζ⟩ := hG η
    exact ⟨ζ, fun a => (hη (G a)).trans (hζ a)⟩
  algebraMap_mem' c ξ := ⟨c • ξ, by simp⟩
  zero_mem' ξ := ⟨0, by simp⟩
  one_mem' ξ := ⟨ξ, fun _ => rfl⟩

/-- Normality of bounded maps is closed in the operator norm. -/
lemma isClosed_normalEndomorphisms : IsClosed (normalEndomorphisms A : Set (A →L[ℂ] A)) := by
  let f (ξ : Predual A) := compL ℂ A A ℂ (predualPairing ξ)
  have heq : (normalEndomorphisms A : Set (A →L[ℂ] A)) =
      ⋂ ξ, f ξ ⁻¹' range predualPairing := by
    ext L
    simp only [mem_iInter, mem_preimage, mem_range]
    change IsNormalMap L ↔ ∀ ξ, ∃ η, predualPairing η = f ξ L
    simp only [IsNormalMap, ContinuousLinearMap.ext_iff, f, compL_apply, comp_apply, eq_comm]
  rw [heq]
  exact isClosed_iInter fun ξ => isClosed_range_predualPairing.preimage (f ξ).continuous

/-- A real scalar multiple of a normal map is normal. -/
lemma IsNormalMap.real_smul {L : A →L[ℂ] A} (hL : IsNormalMap L) (t : ℝ) :
    IsNormalMap (t • L) := by
  change ((t : ℂ) • L) ∈ normalEndomorphisms A
  exact (normalEndomorphisms A).smul_mem hL _

/-- The exponential of a normal bounded endomorphism is normal. -/
lemma IsNormalMap.exp {L : A →L[ℂ] A} (hL : IsNormalMap L) : IsNormalMap (exp L) := by
  change NormedSpace.exp L ∈ normalEndomorphisms A
  rw [exp_eq_tsum ℂ]
  exact tsum_mem isClosed_normalEndomorphisms fun i =>
    (normalEndomorphisms A).smul_mem (pow_mem hL i) _

/-- The right derivative of a curve of normal maps at the identity is normal. -/
lemma isNormalMap_of_hasDerivWithinAt {T : ℝ → A →L[ℂ] A} {L : A →L[ℂ] A}
    (h : HasDerivWithinAt T L (Ici 0) 0) (hzero : T 0 = 1)
    (hT : ∀ t : ℝ, 0 ≤ t → IsNormalMap (T t)) : IsNormalMap L := by
  let : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hlim := (hasDerivWithinAt_iff_tendsto_slope.mp h).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun _ ht =>
      ⟨le_of_lt ht, ne_of_gt ht⟩))
  apply isClosed_normalEndomorphisms.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_module, sub_zero, hzero]
  exact IsNormalMap.real_smul ((normalEndomorphisms A).sub_mem (hT t ht.le) (one_mem _)) _

end PhyslibAlpha.ProbabilisticTheory.WStarAlgebraStructure
