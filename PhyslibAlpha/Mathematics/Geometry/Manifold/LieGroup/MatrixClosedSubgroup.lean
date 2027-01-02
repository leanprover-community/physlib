/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Physlib.Mathematics.ForMathlib.LinearLieAlgebra
public import PhyslibAlpha.Mathematics.Geometry.Manifold.LieGroup.Adjoint

/-!
# Real analytic Lie group structure on closed matrix subgroups

The Matrix Closed Subgroup Theorem (Cartan's theorem): every closed subgroup `H` of `GL(κ, ℂ)` is
a real analytic Lie group modelled on its Lie algebra `Matrix.ClosedSubgroupLieAlgebra H`, with
manifold regularity equivalent to entrywise regularity.

## i. Overview

Let `H : ClosedSubgroup (GeneralLinearGroup κ ℂ)` and let `𝔥 = ClosedSubgroup.linearLieAlgebra H`
be its exponential-defined Lie algebra in `Matrix κ κ ℂ`. Because `Matrix κ κ ℂ` carries multiple
scoped norms in Mathlib, the model space is the type synonym `Matrix.ClosedSubgroupLieAlgebra H` of
`𝔥`, with a single canonical real normed-space structure (induced by the `ℓ^∞` operator norm),
avoiding any topology diamond.

Choosing a real complement `𝔪` of `𝔥` in `Matrix κ κ ℂ`, the real analytic map
`Φ(X, Y) = exp X * exp Y` has invertible derivative `(X, Y) ↦ X + Y` at `(0, 0)`, hence is a local
real analytic diffeomorphism onto a neighborhood of `1`. By compactness of the unit sphere in `𝔪`
and closedness of `H` (Hall, Theorem 3.42), there is a neighborhood of `(0, 0)` in which
`exp X * exp Y ∈ H` forces `Y = 0`. Thus `X ↦ exp X` defines a local homeomorphism from a
neighborhood of `0` in `ClosedSubgroupLieAlgebra H` onto a neighborhood of `1` in `H.toSubgroup`
with real analytic inverse coordinates.

Left-translating this exponential chart equips `H.toSubgroup` with a real analytic manifold atlas
and a real analytic Lie group structure `LieGroup 𝓘(ℝ, ClosedSubgroupLieAlgebra H) ω H.toSubgroup`,
whose regularity criterion `Matrix.ClosedSubgroup.contMDiffWithinAt_iff_entries` detects `C^r`
regularity directly through complex matrix entries. The derivative of the matrix inclusion at `1`
is the continuous linear map `Matrix.ClosedSubgroup.lieMatrix` sending a tangent vector at the
identity to its matrix (`Matrix.ClosedSubgroup.mfderiv_coe_one`).

## ii. Key results

- `Matrix.ClosedSubgroupLieAlgebra` : the canonical real normed-space model of the Lie algebra of a
  closed subgroup of `GL(κ, ℂ)`.
- `Matrix.ClosedSubgroup.exp` : the matrix exponential `ClosedSubgroupLieAlgebra H → H.toSubgroup`.
- `Matrix.ClosedSubgroup.expOpenPartialHomeomorph` : Cartan's local exponential chart near
  `1 : H.toSubgroup`.
- `Matrix.ClosedSubgroup.instChartedSpace` and `Matrix.ClosedSubgroup.instIsManifold` : the real
  analytic manifold structure on `H.toSubgroup`.
- `Matrix.ClosedSubgroup.contMDiffWithinAt_iff_coe` and
  `Matrix.ClosedSubgroup.contMDiffWithinAt_iff_entries` : manifold `C^r` regularity into
  `H.toSubgroup` is equivalent to `C^r` regularity of the matrix-valued map, and of each entry.
- `Matrix.ClosedSubgroup.instLieGroup` : every closed subgroup of `GL(κ, ℂ)` is a real analytic
  Lie group.
- `Matrix.ClosedSubgroup.lieMatrix` and `Matrix.ClosedSubgroup.lieMatrix_mem` : the matrix
  realization of tangent vectors at the identity in `H.linearLieAlgebra`.
- `Matrix.ClosedSubgroup.contMDiff_coe` and `Matrix.ClosedSubgroup.mfderiv_coe_one` :
  regularity of the matrix inclusion and its derivative `lieMatrix H` at `1`.
- `Matrix.ClosedSubgroup.lieMatrix_adjoint` and `Matrix.ClosedSubgroup.lieMatrix_bracket` :
  compatibility of `lieMatrix H` with `GroupLieAlgebra.adjoint` (matrix conjugation `g X g⁻¹`)
  and the Lie bracket (matrix commutator `X Y - Y X`).

## iii. Table of contents

- A. The canonical normed Lie algebra model
- B. Cartan's local exponential chart
- C. Real analytic Lie group structure and matrix regularity
- D. Tangent derivatives at the identity

## iv. References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer (2015),
  Theorem 3.42. [ref: hall2015lie]
-/

@[expose] public section

open Filter Matrix NormedSpace Set Topology
open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-!
## A. The canonical normed Lie algebra model
-/

section LieAlgebraModel

open scoped Matrix.Norms.Operator

/-- The Lie algebra of a closed subgroup `H` of `GL(κ, ℂ)`, as a type synonym of
`H.linearLieAlgebra` carrying a single canonical real normed-space structure (induced by the `ℓ^∞`
operator norm on `Matrix κ κ ℂ`), to serve as the model space of `H.toSubgroup` without any
topology diamond. -/
def ClosedSubgroupLieAlgebra (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) : Type _ :=
  H.linearLieAlgebra.toSubmodule

namespace ClosedSubgroupLieAlgebra

variable {H : ClosedSubgroup (GeneralLinearGroup κ ℂ)}

instance instNormedAddCommGroup : NormedAddCommGroup (ClosedSubgroupLieAlgebra H) :=
  inferInstanceAs (NormedAddCommGroup H.linearLieAlgebra.toSubmodule)

instance instNormedSpaceReal : NormedSpace ℝ (ClosedSubgroupLieAlgebra H) :=
  inferInstanceAs (NormedSpace ℝ H.linearLieAlgebra.toSubmodule)

instance instFiniteDimensional : FiniteDimensional ℝ (ClosedSubgroupLieAlgebra H) :=
  inferInstanceAs (FiniteDimensional ℝ H.linearLieAlgebra.toSubmodule)

instance instProperSpace : ProperSpace (ClosedSubgroupLieAlgebra H) :=
  FiniteDimensional.proper ℝ (ClosedSubgroupLieAlgebra H)

instance instSecondCountableTopology : SecondCountableTopology (ClosedSubgroupLieAlgebra H) :=
  secondCountable_of_proper

instance instLocallyCompactSpace : LocallyCompactSpace (ClosedSubgroupLieAlgebra H) :=
  locallyCompact_of_proper

/-- The underlying matrix of an element of `ClosedSubgroupLieAlgebra H`. -/
def val (X : ClosedSubgroupLieAlgebra H) : Matrix κ κ ℂ := Subtype.val X

lemma mem (X : ClosedSubgroupLieAlgebra H) : X.val ∈ H.linearLieAlgebra := X.2

@[simp] lemma zero_val : (0 : ClosedSubgroupLieAlgebra H).val = 0 := rfl

end ClosedSubgroupLieAlgebra

namespace ClosedSubgroup

/-- The global exponential map `ClosedSubgroupLieAlgebra H → H.toSubgroup`, sending `X` to
`exp X`. -/
def exp (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (X : ClosedSubgroupLieAlgebra H) :
    H.toSubgroup :=
  ⟨NormedSpace.expUnit X.val, (one_smul ℝ X.val) ▸ X.mem 1⟩

@[simp]
lemma coe_exp (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (X : ClosedSubgroupLieAlgebra H) :
    ((ClosedSubgroup.exp H X).1 : Matrix κ κ ℂ) = NormedSpace.exp X.val := rfl

lemma coe_exp_inv (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (X : ClosedSubgroupLieAlgebra H) :
    (↑(ClosedSubgroup.exp H X).1⁻¹ : Matrix κ κ ℂ) = NormedSpace.exp (-X.val) :=
  NormedSpace.val_inv_expUnit X.val

@[simp]
lemma exp_zero (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) :
    ClosedSubgroup.exp H 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  simp

end ClosedSubgroup

end LieAlgebraModel

namespace ClosedSubgroup

/-!
## B. Cartan's local exponential chart
-/

section CartanChart

open scoped Matrix.Norms.Operator RightActions

variable (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))

private def valCLM : ClosedSubgroupLieAlgebra H →L[ℝ] Matrix κ κ ℂ :=
  H.linearLieAlgebra.toSubmodule.subtypeL

private def lieComplement : Submodule ℝ (Matrix κ κ ℂ) :=
  (Submodule.exists_isCompl H.linearLieAlgebra.toSubmodule).choose

private lemma isCompl_lieAlgebra_lieComplement :
    IsCompl H.linearLieAlgebra.toSubmodule (lieComplement H) :=
  (Submodule.exists_isCompl H.linearLieAlgebra.toSubmodule).choose_spec

private def splitEquiv :
    (ClosedSubgroupLieAlgebra H × lieComplement H) ≃L[ℝ] Matrix κ κ ℂ :=
  LinearEquiv.toContinuousLinearEquiv (Submodule.prodEquivOfIsCompl
    H.linearLieAlgebra.toSubmodule (lieComplement H) (isCompl_lieAlgebra_lieComplement H))

@[simp]
private lemma splitEquiv_apply (p : ClosedSubgroupLieAlgebra H × lieComplement H) :
    splitEquiv H p = p.1.val + p.2.1 := rfl

private def cartanMap (p : ClosedSubgroupLieAlgebra H × lieComplement H) : Matrix κ κ ℂ :=
  NormedSpace.exp p.1.val * NormedSpace.exp p.2.1

private lemma cartanMap_zero : cartanMap H 0 = 1 := by
  simp [cartanMap]

private lemma contDiff_matrixExp : ContDiff ℝ ω (NormedSpace.exp : Matrix κ κ ℂ → Matrix κ κ ℂ) :=
  contDiff_iff_contDiffAt.2 fun A => (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt

private lemma contDiff_exp_val :
    ContDiff ℝ ω (fun X : ClosedSubgroupLieAlgebra H => NormedSpace.exp X.val) :=
  contDiff_matrixExp.comp (valCLM H).contDiff

private lemma contDiff_cartanMap : ContDiff ℝ ω (cartanMap H) :=
  ((contDiff_exp_val H).comp contDiff_fst).mul
    (contDiff_matrixExp.comp ((lieComplement H).subtypeL.contDiff.comp contDiff_snd))

private lemma hasStrictFDerivAt_cartanMap_zero :
    HasStrictFDerivAt (cartanMap H)
      (splitEquiv H : (ClosedSubgroupLieAlgebra H × lieComplement H) →L[ℝ] Matrix κ κ ℂ) 0 := by
  let L₁ : (ClosedSubgroupLieAlgebra H × lieComplement H) →L[ℝ] Matrix κ κ ℂ :=
    (valCLM H).comp (ContinuousLinearMap.fst ℝ (ClosedSubgroupLieAlgebra H) (lieComplement H))
  let L₂ : (ClosedSubgroupLieAlgebra H × lieComplement H) →L[ℝ] Matrix κ κ ℂ :=
    (lieComplement H).subtypeL.comp
      (ContinuousLinearMap.snd ℝ (ClosedSubgroupLieAlgebra H) (lieComplement H))
  have h1 := (hasStrictFDerivAt_exp_zero (𝔸 := Matrix κ κ ℂ)).comp
    (0 : ClosedSubgroupLieAlgebra H × lieComplement H) (by simpa [L₁] using L₁.hasStrictFDerivAt)
  have h2 := (hasStrictFDerivAt_exp_zero (𝔸 := Matrix κ κ ℂ)).comp
    (0 : ClosedSubgroupLieAlgebra H × lieComplement H) (by simpa [L₂] using L₂.hasStrictFDerivAt)
  refine (h1.mul' h2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  change NormedSpace.exp (L₁ 0) * p.2.1 + p.1.val * NormedSpace.exp (L₂ 0) = p.1.val + p.2.1
  rw [map_zero, map_zero, NormedSpace.exp_zero, one_mul, mul_one, add_comm]

private def cartanHomeomorph :
    OpenPartialHomeomorph (ClosedSubgroupLieAlgebra H × lieComplement H) (Matrix κ κ ℂ) :=
  (hasStrictFDerivAt_cartanMap_zero H).toOpenPartialHomeomorph (cartanMap H) (f' := splitEquiv H)

private lemma cartanHomeomorph_apply (p : ClosedSubgroupLieAlgebra H × lieComplement H) :
    cartanHomeomorph H p = NormedSpace.exp p.1.val * NormedSpace.exp p.2.1 := rfl

private lemma zero_mem_cartanHomeomorph_source :
    (0 : ClosedSubgroupLieAlgebra H × lieComplement H) ∈ (cartanHomeomorph H).source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source (hasStrictFDerivAt_cartanMap_zero H)

private lemma contDiffAt_cartanHomeomorph_symm_one :
    ContDiffAt ℝ ω (cartanHomeomorph H).symm (1 : Matrix κ κ ℂ) := by
  have h := (contDiff_cartanMap H).contDiffAt.to_localInverse
    (f' := splitEquiv H) (hasStrictFDerivAt_cartanMap_zero H).hasFDerivAt (by simp)
  simpa only [cartanMap_zero, ContDiffAt.localInverse, HasStrictFDerivAt.localInverse,
    cartanHomeomorph] using! h

/-- For a positive sequence `r j → 0`, the integer multiples `⌊t / r j⌋ * r j` converge to `t`. -/
private lemma tendsto_floor_div_mul {r : ℕ → ℝ} (hpos : ∀ j, 0 < r j)
    (hr : Tendsto r atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun j => (⌊t / r j⌋ : ℝ) * r j) atTop (𝓝 t) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hr)
  have h1 : (⌊t / r j⌋ : ℝ) * r j ≤ t := (le_div_iff₀ (hpos j)).1 (Int.floor_le _)
  have h2 : t - r j < (⌊t / r j⌋ : ℝ) * r j := by
    have := (div_lt_iff₀ (hpos j)).1 (Int.lt_floor_add_one (t / r j))
    linarith
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 h1)]
  linarith

/-- The key step of Cartan's argument (Hall, proof of Theorem 3.42): if nonzero `Y k → 0` with
`exp (Y k) ∈ H` and the directions `Y k / ‖Y k‖` converge to `z`, then `z` lies in the Lie algebra
of `H`. -/
private lemma mem_linearLieAlgebra_of_tendsto {Y : ℕ → Matrix κ κ ℂ} {z : Matrix κ κ ℂ}
    (hY_mem : ∀ k, NormedSpace.exp (Y k) ∈
      Set.range (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)))
    (hpos : ∀ k, 0 < ‖Y k‖) (hY : Tendsto (fun k => ‖Y k‖) atTop (𝓝 0))
    (hz : Tendsto (fun k => ‖Y k‖⁻¹ • Y k) atTop (𝓝 z)) :
    z ∈ H.linearLieAlgebra.toSubmodule := by
  intro t
  have hsmul : Tendsto (fun k => ((⌊t / ‖Y k‖⌋ : ℤ) : ℝ) • Y k) atTop (𝓝 (t • z)) := by
    refine ((tendsto_floor_div_mul hpos hY t).smul hz).congr fun k => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos k).ne', mul_one]
  choose g hg using hY_mem
  refine H.mem_of_tendsto_val (l := atTop) (u := fun k => (g k).1 ^ ⌊t / ‖Y k‖⌋)
    (Eventually.of_forall fun k => zpow_mem (g k).2 _) ?_
  refine (NormedSpace.exp_continuous.continuousAt.tendsto.comp hsmul).congr fun k => ?_
  rw [Function.comp_apply, Int.cast_smul_eq_zsmul, Matrix.coe_units_zpow]
  exact (Matrix.exp_zsmul _ _).trans (congrArg (· ^ ⌊t / ‖Y k‖⌋) (hg k).symm)

/-- **Cartan's compactness lemma (Hall, Theorem 3.42):** in a sufficiently small ball around
`(0, 0)`, `exp X * exp Y ∈ H` forces `Y = 0`. -/
private lemma exists_cartan_radius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : ClosedSubgroupLieAlgebra H × lieComplement H,
      ‖p‖ < ε → cartanMap H p ∈ Set.range (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) →
      p.2 = 0 := by
  by_contra h
  push Not at h
  choose p hp_norm hp_mem hp_ne using fun k : ℕ => h ((k : ℝ) + 1)⁻¹ (by positivity)
  have hY_mem : ∀ k : ℕ, NormedSpace.exp (p k).2.1 ∈
      Set.range (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) := fun k => by
    obtain ⟨g, hg⟩ := hp_mem k
    refine ⟨(ClosedSubgroup.exp H (p k).1)⁻¹ * g, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, coe_exp_inv, hg, cartanMap]
    rw [← mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl (p k).1.val).neg_left,
      neg_add_cancel, NormedSpace.exp_zero, one_mul]
  have hr_pos : ∀ k : ℕ, 0 < ‖(p k).2.1‖ := fun k =>
    norm_pos_iff.2 fun h0 => hp_ne k (Subtype.ext h0)
  have hr_tendsto : Tendsto (fun k : ℕ => ‖(p k).2.1‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _)
      (fun k => (norm_snd_le (p k)).trans (hp_norm k).le)
      (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let Z : ℕ → Matrix κ κ ℂ := fun k => ‖(p k).2.1‖⁻¹ • (p k).2.1
  have hZ_mem : ∀ k, Z k ∈ Metric.sphere (0 : Matrix κ κ ℂ) 1 ∩ (lieComplement H : Set _) :=
    fun k =>
      ⟨by rw [mem_sphere_zero_iff_norm]
          exact norm_smul_inv_norm (fun h0 => hp_ne k (Subtype.ext h0)),
        (lieComplement H).smul_mem _ (p k).2.2⟩
  have hcompact : IsCompact (Metric.sphere (0 : Matrix κ κ ℂ) 1 ∩ (lieComplement H : Set _)) :=
    (isCompact_sphere (0 : Matrix κ κ ℂ) 1).inter_right
      (Submodule.isClosed_of_finiteDimensional (lieComplement H))
  have _ : FirstCountableTopology (Matrix κ κ ℂ) :=
    inferInstanceAs (FirstCountableTopology (κ → κ → ℂ))
  obtain ⟨z, ⟨hz_sphere, hz_compl⟩, φ, hφ_mono, hz_lim⟩ := hcompact.tendsto_subseq hZ_mem
  have hz_lie : z ∈ H.linearLieAlgebra.toSubmodule :=
    mem_linearLieAlgebra_of_tendsto H (Y := fun j => (p (φ j)).2.1)
      (fun j => hY_mem (φ j)) (fun j => hr_pos (φ j))
      (hr_tendsto.comp hφ_mono.tendsto_atTop) hz_lim
  have hz_zero : z = 0 :=
    (Submodule.disjoint_def.1 (isCompl_lieAlgebra_lieComplement H).disjoint) z hz_lie hz_compl
  rw [mem_sphere_zero_iff_norm, hz_zero, norm_zero] at hz_sphere
  exact zero_ne_one hz_sphere

private def cartanDomain : Set (ClosedSubgroupLieAlgebra H × lieComplement H) :=
  (cartanHomeomorph H).source ∩
    Metric.ball 0 (exists_cartan_radius H).choose ∩
    ((cartanHomeomorph H) ⁻¹' {A | ContDiffAt ℝ ω (cartanHomeomorph H).symm A})

private lemma isOpen_cartanDomain : IsOpen (cartanDomain H) := by
  have hlog : IsOpen {A : Matrix κ κ ℂ | ContDiffAt ℝ ω (cartanHomeomorph H).symm A} :=
    isOpen_iff_mem_nhds.2 fun _ hy => hy.eventually (by simp)
  have hball : IsOpen (Metric.ball (0 : ClosedSubgroupLieAlgebra H × lieComplement H)
      (exists_cartan_radius H).choose) := Metric.isOpen_ball
  have h1 := ((cartanHomeomorph H).isOpen_inter_preimage hlog).inter hball
  simpa only [cartanDomain, inter_assoc, inter_left_comm, inter_comm] using h1

private lemma zero_mem_cartanDomain :
    (0 : ClosedSubgroupLieAlgebra H × lieComplement H) ∈ cartanDomain H := by
  refine ⟨⟨zero_mem_cartanHomeomorph_source H, ?_⟩, ?_⟩
  · simpa using (exists_cartan_radius H).choose_spec.1
  · simpa [cartanHomeomorph_apply] using contDiffAt_cartanHomeomorph_symm_one H

private def matrixLogCoordinates (A : Matrix κ κ ℂ) : ClosedSubgroupLieAlgebra H :=
  ((cartanHomeomorph H).symm A).1

private lemma continuous_exp : Continuous (ClosedSubgroup.exp H) := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · simp only [Function.comp_def, coe_exp]
    exact NormedSpace.exp_continuous.comp (valCLM H).continuous
  · simp only [Function.comp_def, coe_exp_inv]
    exact NormedSpace.exp_continuous.comp (valCLM H).continuous.neg

private lemma cartan_symm_eq_of_mem_image {g : H.toSubgroup}
    (hg : (g.1 : Matrix κ κ ℂ) ∈ cartanHomeomorph H '' cartanDomain H) :
    (cartanHomeomorph H).symm (g.1 : Matrix κ κ ℂ) ∈ cartanDomain H ∧
      ((cartanHomeomorph H).symm (g.1 : Matrix κ κ ℂ)).2 = 0 := by
  obtain ⟨p, hp, hpg⟩ := hg
  have hp_src : p ∈ (cartanHomeomorph H).source := hp.1.1
  have hsymm : (cartanHomeomorph H).symm (g.1 : Matrix κ κ ℂ) = p := by
    rw [← hpg, (cartanHomeomorph H).left_inv hp_src]
  rw [hsymm]
  exact ⟨hp, (exists_cartan_radius H).choose_spec.2 p (mem_ball_zero_iff.1 hp.1.2)
    ⟨g, hpg.symm⟩⟩

/-- Cartan's local exponential chart from a neighborhood of `0` in `ClosedSubgroupLieAlgebra H` to
a neighborhood of `1` in `H.toSubgroup`. -/
@[no_expose] def expOpenPartialHomeomorph :
    OpenPartialHomeomorph (ClosedSubgroupLieAlgebra H) H.toSubgroup where
  toFun := ClosedSubgroup.exp H
  invFun g := matrixLogCoordinates H (g.1 : Matrix κ κ ℂ)
  source := {X : ClosedSubgroupLieAlgebra H | (X, (0 : lieComplement H)) ∈ cartanDomain H}
  target := {g : H.toSubgroup | (g.1 : Matrix κ κ ℂ) ∈ cartanHomeomorph H '' cartanDomain H}
  map_source' X hX := ⟨(X, 0), hX, by simp [cartanHomeomorph_apply]⟩
  map_target' g hg := by
    obtain ⟨hdom, h2⟩ := cartan_symm_eq_of_mem_image H hg
    change (matrixLogCoordinates H (g.1 : Matrix κ κ ℂ), (0 : lieComplement H)) ∈ cartanDomain H
    rw [← h2]
    exact hdom
  left_inv' X hX := by
    rw [coe_exp]
    have hmul : NormedSpace.exp X.val = cartanHomeomorph H (X, 0) := by
      simp [cartanHomeomorph_apply]
    change ((cartanHomeomorph H).symm (NormedSpace.exp X.val)).1 = X
    rw [hmul, (cartanHomeomorph H).left_inv hX.1.1]
  right_inv' g hg := by
    obtain ⟨hdom, h2⟩ := cartan_symm_eq_of_mem_image H hg
    apply Subtype.ext; apply Units.ext
    rw [coe_exp]
    have htarget : (g.1 : Matrix κ κ ℂ) ∈ (cartanHomeomorph H).target := by
      obtain ⟨p, hp, hpg⟩ := hg
      rw [← hpg]
      exact (cartanHomeomorph H).map_source hp.1.1
    have hright := (cartanHomeomorph H).right_inv htarget
    rw [cartanHomeomorph_apply, h2] at hright
    simpa [matrixLogCoordinates] using hright
  open_source := (isOpen_cartanDomain H).preimage (continuous_id.prodMk continuous_const)
  open_target := by
    have hop : IsOpen (cartanHomeomorph H '' cartanDomain H) :=
      (cartanHomeomorph H).isOpen_image_of_subset_source (isOpen_cartanDomain H)
        (fun _ h => h.1.1)
    exact hop.preimage (Units.continuous_val.comp continuous_subtypeVal)
  continuousOn_toFun := (continuous_exp H).continuousOn
  continuousOn_invFun := by
    have hsub : cartanHomeomorph H '' cartanDomain H ⊆ (cartanHomeomorph H).target := by
      rintro _ ⟨p, hp, rfl⟩
      exact (cartanHomeomorph H).map_source hp.1.1
    exact continuous_fst.comp_continuousOn ((cartanHomeomorph H).continuousOn_symm.comp
      (Units.continuous_val.comp continuous_subtypeVal).continuousOn (fun _ hg => hsub hg))

lemma zero_mem_expOpenPartialHomeomorph_source :
    (0 : ClosedSubgroupLieAlgebra H) ∈ (expOpenPartialHomeomorph H).source :=
  zero_mem_cartanDomain H

lemma one_mem_expOpenPartialHomeomorph_target :
    (1 : H.toSubgroup) ∈ (expOpenPartialHomeomorph H).target :=
  ⟨0, zero_mem_cartanDomain H, by simp [cartanHomeomorph_apply]⟩

private lemma contDiffAt_matrixLogCoordinates_of_mem_expOpenPartialHomeomorph_target
    {g : H.toSubgroup} (hg : g ∈ (expOpenPartialHomeomorph H).target) :
    ContDiffAt ℝ ω (matrixLogCoordinates H) (g.1 : Matrix κ κ ℂ) := by
  obtain ⟨p, hp, hpg⟩ := hg
  rw [← hpg]
  exact contDiffAt_fst.comp _ hp.2

end CartanChart

/-!
## C. Real analytic Lie group structure and matrix regularity
-/

section Atlas

variable (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))

private def translatedChart (g : H.toSubgroup) :
    OpenPartialHomeomorph H.toSubgroup (ClosedSubgroupLieAlgebra H) :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans (expOpenPartialHomeomorph H).symm

private lemma mem_translatedChart_source (g : H.toSubgroup) :
    g ∈ (translatedChart H g).source := by
  simp only [translatedChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
    OpenPartialHomeomorph.symm_source, Set.mem_inter_iff, Set.mem_univ, true_and,
    Set.mem_preimage]
  change g⁻¹ * g ∈ (expOpenPartialHomeomorph H).target
  rw [inv_mul_cancel]
  exact one_mem_expOpenPartialHomeomorph_target H

private lemma translatedChart_apply (g h : H.toSubgroup) :
    translatedChart H g h = matrixLogCoordinates H ((g⁻¹ * h).1 : Matrix κ κ ℂ) := rfl

private lemma translatedChart_symm_apply (g : H.toSubgroup) (X : ClosedSubgroupLieAlgebra H) :
    (translatedChart H g).symm X = g * ClosedSubgroup.exp H X := by
  change (Homeomorph.mulLeft g⁻¹).symm (ClosedSubgroup.exp H X) = g * ClosedSubgroup.exp H X
  simp [Homeomorph.mulLeft]

/-- The real analytic atlas on `H.toSubgroup` given by translated exponential charts. -/
@[no_expose] instance instChartedSpace :
    ChartedSpace (ClosedSubgroupLieAlgebra H) H.toSubgroup where
  atlas := range (translatedChart H)
  chartAt := translatedChart H
  mem_chart_source := mem_translatedChart_source H
  chart_mem_atlas := fun g => mem_range_self g

instance instLocallyCompactSpace : LocallyCompactSpace H.toSubgroup :=
  ChartedSpace.locallyCompactSpace (ClosedSubgroupLieAlgebra H) H.toSubgroup

lemma chartAt_symm_apply (g : H.toSubgroup) (X : ClosedSubgroupLieAlgebra H) :
    (chartAt (ClosedSubgroupLieAlgebra H) g).symm X = g * ClosedSubgroup.exp H X :=
  translatedChart_symm_apply H g X

lemma chartAt_one_one : chartAt (ClosedSubgroupLieAlgebra H) (1 : H.toSubgroup) 1 = 0 := by
  change matrixLogCoordinates H (((1 : H.toSubgroup)⁻¹ * 1).1 : Matrix κ κ ℂ) = 0
  rw [inv_one, one_mul]
  have h := (expOpenPartialHomeomorph H).left_inv (zero_mem_expOpenPartialHomeomorph_source H)
  simpa [expOpenPartialHomeomorph] using h

/-- Every closed subgroup of `GL(κ, ℂ)` is a real analytic manifold modelled on
`𝓘(ℝ, ClosedSubgroupLieAlgebra H)`. -/
instance instIsManifold :
    IsManifold 𝓘(ℝ, ClosedSubgroupLieAlgebra H) ω H.toSubgroup := by
  let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
  apply isManifold_of_contDiffOn
  rintro e e' ⟨g, rfl⟩ ⟨k, rfl⟩
  intro X hX
  have hk : (translatedChart H g).symm X ∈ (translatedChart H k).source := hX.1.2
  have hl : ContDiffAt ℝ ω (matrixLogCoordinates H)
      (((k⁻¹).1 : Matrix κ κ ℂ) * ((g.1 : Matrix κ κ ℂ) * NormedSpace.exp X.val)) := by
    have hk' : k⁻¹ * (g * ClosedSubgroup.exp H X) ∈ (expOpenPartialHomeomorph H).target := by
      rw [← translatedChart_symm_apply H g X]
      exact hk.2
    have h := contDiffAt_matrixLogCoordinates_of_mem_expOpenPartialHomeomorph_target H hk'
    simpa only [Subgroup.coe_mul, Units.val_mul, coe_exp] using h
  have hP : ContDiff ℝ ω (fun Y : ClosedSubgroupLieAlgebra H =>
      ((k⁻¹).1 : Matrix κ κ ℂ) * ((g.1 : Matrix κ κ ℂ) * NormedSpace.exp Y.val)) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_exp_val H))
  change ContDiffWithinAt ℝ ω (fun Y => translatedChart H k ((translatedChart H g).symm Y)) _ X
  simp only [translatedChart_symm_apply, translatedChart_apply, Subgroup.coe_mul, Units.val_mul,
    coe_exp]
  exact (hl.comp X hP.contDiffAt).contDiffWithinAt

end Atlas

section MatrixRegularity

open scoped Matrix.Norms.Operator

/-- The real ambient matrix model with its usual topology and the operator norm. -/
abbrev ambientModelWithCorners (ι : Type*) [Fintype ι] :
    ModelWithCorners ℝ (Matrix ι ι ℂ) (Matrix ι ι ℂ) :=
  𝓘(ℝ, Matrix ι ι ℂ)

private lemma contMDiff_coe_analytic (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) :
    ContMDiff 𝓘(ℝ, ClosedSubgroupLieAlgebra H) (ambientModelWithCorners κ) ω
      (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) := by
  intro g
  rw [contMDiffAt_iff_source]
  apply ContDiffWithinAt.contMDiffWithinAt
  change ContDiffWithinAt ℝ ω (fun X : ClosedSubgroupLieAlgebra H =>
    (((chartAt (ClosedSubgroupLieAlgebra H) g).symm X).1 : Matrix κ κ ℂ)) _ _
  simp only [chartAt_symm_apply, Subgroup.coe_mul, Units.val_mul, coe_exp]
  exact (contDiff_const.mul (contDiff_exp_val H)).contDiffWithinAt

variable {H : ClosedSubgroup (GeneralLinearGroup κ ℂ)}
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] [TopologicalSpace M] [ChartedSpace HM M]
  {IM : ModelWithCorners ℝ EM HM} {r : ℕ∞ω}

private lemma contMDiffWithinAt_of_coe {f : M → H.toSubgroup} {s : Set M} {x : M}
    (hf : ContMDiffWithinAt IM (ambientModelWithCorners κ) r
      (fun y => ((f y).1 : Matrix κ κ ℂ)) s x) :
    ContMDiffWithinAt IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f s x := by
  rw [contMDiffWithinAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2
    ((Units.isOpenEmbedding_val (R := Matrix κ κ ℂ)).isInducing.continuousWithinAt_iff.2
      hf.continuousWithinAt), ?_⟩
  have hx : ContDiffAt ℝ ω (matrixLogCoordinates H) (((f x)⁻¹ * f x).1 : Matrix κ κ ℂ) := by
    rw [inv_mul_cancel]
    exact contDiffAt_matrixLogCoordinates_of_mem_expOpenPartialHomeomorph_target H
      (one_mem_expOpenPartialHomeomorph_target H)
  have hc : ContDiff ℝ ω
      (fun A : Matrix κ κ ℂ => (((f x)⁻¹ : H.toSubgroup).1 : Matrix κ κ ℂ) * A) :=
    contDiff_const.mul contDiff_id
  change ContMDiffWithinAt IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r
    (fun y => translatedChart H (f x) (f y)) s x
  simp only [translatedChart_apply]
  exact (hx.of_le (show r ≤ ω from le_top)).comp_contMDiffWithinAt
    (f := fun y : M => (((f x)⁻¹ : H.toSubgroup).1 : Matrix κ κ ℂ) * ((f y).1 : Matrix κ κ ℂ))
    (x := x) ((hc.of_le (show r ≤ ω from le_top)).comp_contMDiffWithinAt hf)

variable (H) in
/-- The inclusion of a closed subgroup of `GL(κ, ℂ)` into complex matrices is `C^r`. -/
lemma contMDiff_coe :
    ContMDiff 𝓘(ℝ, ClosedSubgroupLieAlgebra H) (ambientModelWithCorners κ) r
      (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) :=
  (contMDiff_coe_analytic H).of_le le_top

/-- Within a set at a point, a map into `H.toSubgroup` has the same regularity as its
matrix-valued map. -/
lemma contMDiffWithinAt_iff_coe {f : M → H.toSubgroup} {s : Set M} {x : M} :
    ContMDiffWithinAt IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f s x ↔
      ContMDiffWithinAt IM (ambientModelWithCorners κ) r (fun y => ((f y).1 : Matrix κ κ ℂ)) s x :=
  ⟨fun h => (contMDiff_coe H).contMDiffAt.comp_contMDiffWithinAt x h, contMDiffWithinAt_of_coe⟩

/-- Regularity at a point is equivalent to regularity of the underlying matrix-valued map. -/
lemma contMDiffAt_iff_coe {f : M → H.toSubgroup} {x : M} :
    ContMDiffAt IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f x ↔
      ContMDiffAt IM (ambientModelWithCorners κ) r (fun y => ((f y).1 : Matrix κ κ ℂ)) x :=
  contMDiffWithinAt_iff_coe

/-- A map into `H.toSubgroup` is `C^r` on a set exactly when its matrix-valued map is. -/
lemma contMDiffOn_iff_coe {f : M → H.toSubgroup} {s : Set M} :
    ContMDiffOn IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f s ↔
      ContMDiffOn IM (ambientModelWithCorners κ) r (fun y => ((f y).1 : Matrix κ κ ℂ)) s :=
  ⟨fun h x hx => contMDiffWithinAt_iff_coe.mp (h x hx),
    fun h x hx => contMDiffWithinAt_iff_coe.mpr (h x hx)⟩

/-- A map into `H.toSubgroup` is `C^r` exactly when its matrix-valued map is. -/
lemma contMDiff_iff_coe {f : M → H.toSubgroup} :
    ContMDiff IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f ↔
      ContMDiff IM (ambientModelWithCorners κ) r (fun y => ((f y).1 : Matrix κ κ ℂ)) := by
  rw [← contMDiffOn_univ, ← contMDiffOn_univ, contMDiffOn_iff_coe]

/-- Within a set at a point, a map into `H.toSubgroup` is `C^r` if and only if every matrix
entry is `C^r` there. -/
lemma contMDiffWithinAt_iff_entries {f : M → H.toSubgroup} {s : Set M} {x : M} :
    ContMDiffWithinAt IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f s x ↔
      ∀ i j, ContMDiffWithinAt IM 𝓘(ℝ, ℂ) r (fun y => ((f y).1 : Matrix κ κ ℂ) i j) s x := by
  let e : (κ → κ → ℂ) ≃L[ℝ] Matrix κ κ ℂ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  rw [contMDiffWithinAt_iff_coe]
  constructor
  · intro h
    have h' := e.symm.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x h
    exact fun i j =>
      contMDiffWithinAt_pi_module_iff.mp (contMDiffWithinAt_pi_module_iff.mp h' i) j
  · intro h
    have h' : ContMDiffWithinAt IM 𝓘(ℝ, κ → κ → ℂ) r
        (fun y i j => ((f y).1 : Matrix κ κ ℂ) i j) s x :=
      contMDiffWithinAt_pi_module_iff.mpr fun i => contMDiffWithinAt_pi_module_iff.mpr (h i)
    exact e.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x h'

/-- At a point, a map into `H.toSubgroup` is `C^r` if and only if every matrix entry is `C^r`. -/
lemma contMDiffAt_iff_entries {f : M → H.toSubgroup} {x : M} :
    ContMDiffAt IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f x ↔
      ∀ i j, ContMDiffAt IM 𝓘(ℝ, ℂ) r (fun y => ((f y).1 : Matrix κ κ ℂ) i j) x :=
  contMDiffWithinAt_iff_entries

/-- On a set, a map into `H.toSubgroup` is `C^r` if and only if every matrix entry is `C^r`. -/
lemma contMDiffOn_iff_entries {f : M → H.toSubgroup} {s : Set M} :
    ContMDiffOn IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f s ↔
      ∀ i j, ContMDiffOn IM 𝓘(ℝ, ℂ) r (fun x => ((f x).1 : Matrix κ κ ℂ) i j) s :=
  ⟨fun h i j x hx => contMDiffWithinAt_iff_entries.1 (h x hx) i j,
    fun h x hx => contMDiffWithinAt_iff_entries.2 fun i j => h i j x hx⟩

/-- Globally, a map into `H.toSubgroup` is `C^r` if and only if every matrix entry is `C^r`. -/
lemma contMDiff_iff_entries {f : M → H.toSubgroup} :
    ContMDiff IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f ↔
      ∀ i j, ContMDiff IM 𝓘(ℝ, ℂ) r (fun x => ((f x).1 : Matrix κ κ ℂ) i j) := by
  simpa only [contMDiffOn_univ] using
    contMDiffOn_iff_entries (IM := IM) (r := r) (f := f) (s := univ)

/-- **Matrix Closed Subgroup Theorem (Cartan's theorem):** every closed subgroup `H` of `GL(κ, ℂ)`
is a real analytic Lie group modelled on `𝓘(ℝ, ClosedSubgroupLieAlgebra H)`. -/
instance instLieGroup (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) :
    LieGroup 𝓘(ℝ, ClosedSubgroupLieAlgebra H) ω H.toSubgroup where
  contMDiff_mul := by
    intro p
    apply contMDiffWithinAt_of_coe
    exact (contDiff_mul.comp_contMDiff
      (((contMDiff_coe H).comp contMDiff_fst).prodMk_space
        ((contMDiff_coe H).comp contMDiff_snd))).contMDiffAt
  contMDiff_inv := by
    intro g
    apply contMDiffWithinAt_of_coe
    refine ((contDiffAt_ringInverse ℝ g.1).comp_contMDiffAt
      (f := fun h : H.toSubgroup => (h.1 : Matrix κ κ ℂ)) (x := g)
      (contMDiff_coe H).contMDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
    change (↑h.1⁻¹ : Matrix κ κ ℂ) = Ring.inverse (h.1 : Matrix κ κ ℂ)
    rw [Ring.inverse_unit]

end MatrixRegularity

/-!
## D. Tangent derivatives at the identity
-/

section Derivatives

open scoped Matrix.Norms.Operator

/-- The matrix representing a tangent vector at the identity of a closed matrix subgroup. -/
def lieMatrix (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) :
    GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra H) H.toSubgroup →L[ℝ] Matrix κ κ ℂ :=
  H.linearLieAlgebra.toSubmodule.subtypeL

/-- The matrix of a tangent vector at the identity belongs to the exponential Lie algebra. -/
lemma lieMatrix_mem (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))
    (X : GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra H) H.toSubgroup) :
    lieMatrix H X ∈ H.linearLieAlgebra :=
  ClosedSubgroupLieAlgebra.mem X

/-- The derivative of the matrix inclusion at the identity is `lieMatrix H`. -/
lemma mfderiv_coe_one (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))
    (X : GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra H) H.toSubgroup) :
    mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra H) (ambientModelWithCorners κ)
        (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) (1 : H.toSubgroup) X =
      lieMatrix H X := by
  have hmd := (contMDiff_coe H (r := ω)).mdifferentiable (by simp) (1 : H.toSubgroup)
  rw [hmd.mfderiv]
  have hcomp : ((fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) ∘
      (chartAt (ClosedSubgroupLieAlgebra H) (1 : H.toSubgroup)).symm) =
      fun A => NormedSpace.exp (valCLM H A) := by
    funext A
    simp only [Function.comp_apply, chartAt_symm_apply, one_mul, coe_exp]
    rfl
  have hfderiv : HasFDerivAt (fun A => NormedSpace.exp (valCLM H A)) (valCLM H) 0 := by
    have hexp : HasFDerivAt NormedSpace.exp
        (ContinuousLinearMap.id ℝ (Matrix κ κ ℂ)) (valCLM H 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero.hasFDerivAt
    exact hexp.comp 0 (valCLM H).hasFDerivAt
  simp only [writtenInExtChartAt, Function.id_comp, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Set.range_id,
    fderivWithin_univ, chartAt_one_one, hcomp]
  exact congrArg (fun L => L X) hfderiv.fderiv

/-- The Lie-group adjoint action on `H.toSubgroup` corresponds under `lieMatrix H` to matrix
conjugation `X ↦ g X g⁻¹`. -/
lemma lieMatrix_adjoint (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (g : H.toSubgroup)
    (X : GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra H) H.toSubgroup) :
    lieMatrix H (GroupLieAlgebra.adjoint 𝓘(ℝ, ClosedSubgroupLieAlgebra H) g X) =
      (g.1 : Matrix κ κ ℂ) * lieMatrix H X * (↑g.1⁻¹ : Matrix κ κ ℂ) := by
  let C := ContinuousLinearMap.mulLeftRight ℝ (Matrix κ κ ℂ) g.1 (↑g.1⁻¹ : Matrix κ κ ℂ)
  have hval := (contMDiff_coe H (r := ∞)).mdifferentiable (by simp) (1 : H.toSubgroup)
  have hconj := ((contMDiff_mul_right (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra H)) (n := ∞)
      (a := g⁻¹)).comp
      (contMDiff_mul_left (I := 𝓘(ℝ, ClosedSubgroupLieAlgebra H)) (n := ∞) (a := g))).contMDiffAt
    (x := (1 : H.toSubgroup)) |>.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (1 : H.toSubgroup) hval hconj (by simp) X
  have hmat := C.hasFDerivAt.hasMFDerivAt.comp (1 : H.toSubgroup) hval.hasMFDerivAt
  refine (h.trans (mfderiv_coe_one H _)).symm.trans ?_
  exact (congrArg (fun L => L X) hmat.mfderiv).trans (congrArg C (mfderiv_coe_one H X))

private lemma hasMFDerivAt_coe_one (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) :
    HasMFDerivAt 𝓘(ℝ, ClosedSubgroupLieAlgebra H) (ambientModelWithCorners κ)
      (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) 1 (lieMatrix H) :=
  ((contMDiff_coe H (r := ∞)).mdifferentiable (by simp) 1).hasMFDerivAt.congr_mfderiv
    (ContinuousLinearMap.ext (mfderiv_coe_one H))

private lemma hasMFDerivAt_coe_inv_one (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) :
    HasMFDerivAt 𝓘(ℝ, ClosedSubgroupLieAlgebra H) (ambientModelWithCorners κ)
      (fun g : H.toSubgroup => (↑g.1⁻¹ : Matrix κ κ ℂ)) 1 (-lieMatrix H) := by
  let IH := 𝓘(ℝ, ClosedSubgroupLieAlgebra H)
  have hinv_deriv : HasMFDerivAt IH IH (Inv.inv : H.toSubgroup → H.toSubgroup) 1
      (-ContinuousLinearMap.id ℝ _) := by
    rw [← GroupLieAlgebra.mfderiv_inv_one IH (G := H.toSubgroup)]
    exact ((contMDiff_inv (I := IH) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  exact ((by rw [inv_one]; exact hasMFDerivAt_coe_one H :
    HasMFDerivAt IH (ambientModelWithCorners κ) (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ))
      (1 : H.toSubgroup)⁻¹ (lieMatrix H)).comp 1 hinv_deriv).congr_mfderiv
    (ContinuousLinearMap.ext fun v => map_neg (lieMatrix H) v)

/-- The derivative at the identity of matrix conjugation `g ↦ g M g⁻¹` on `H` is
`X ↦ X M - M X`. -/
private lemma hasMFDerivAt_conj_one (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))
    (M : Matrix κ κ ℂ) :
    HasMFDerivAt 𝓘(ℝ, ClosedSubgroupLieAlgebra H) (ambientModelWithCorners κ)
      (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ) * M * (↑g.1⁻¹ : Matrix κ κ ℂ))
      (1 : H.toSubgroup)
      (((ContinuousLinearMap.mul ℝ (Matrix κ κ ℂ)).flip M).comp (lieMatrix H) -
        (ContinuousLinearMap.mul ℝ (Matrix κ κ ℂ) M).comp (lieMatrix H)) := by
  have hB : HasFDerivAt (fun p : Matrix κ κ ℂ × Matrix κ κ ℂ => p.1 * p.2)
      ((ContinuousLinearMap.mul ℝ (Matrix κ κ ℂ) (1 * M)).comp (ContinuousLinearMap.snd ℝ _ _) +
        ((ContinuousLinearMap.mul ℝ (Matrix κ κ ℂ)).flip 1).comp (ContinuousLinearMap.fst ℝ _ _))
      (1 * M, (1 : Matrix κ κ ℂ)) :=
    (hasFDerivAt_fst.mul' hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  refine (hB.hasMFDerivAt.comp (1 : H.toSubgroup)
    ((((ContinuousLinearMap.mul ℝ (Matrix κ κ ℂ)).flip M).hasFDerivAt.hasMFDerivAt.comp
      (1 : H.toSubgroup) (hasMFDerivAt_coe_one H)).prodMk
        (hasMFDerivAt_coe_inv_one H))).congr_mfderiv (ContinuousLinearMap.ext fun X => ?_)
  exact (by noncomm_ring : 1 * M * -lieMatrix H X + lieMatrix H X * M * 1 =
    lieMatrix H X * M - M * lieMatrix H X)

/-- The map `lieMatrix` intertwines the Lie-group bracket with the matrix commutator. -/
lemma lieMatrix_bracket (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))
    (X Y : GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra H) H.toSubgroup) :
    lieMatrix H ⁅X, Y⁆ = lieMatrix H X * lieMatrix H Y - lieMatrix H Y * lieMatrix H X := by
  have : IsNormableSpace ℝ (Matrix κ κ ℂ) := isNormableSpace_of_finiteDimensional
  let IH := 𝓘(ℝ, ClosedSubgroupLieAlgebra H)
  have hfn : (fun g : H.toSubgroup => (lieMatrix H).compContinuousAlternatingMap
        (DifferentialForm.ofFun IH (fun h => GroupLieAlgebra.adjoint IH h Y) g)) =
      DifferentialForm.ofFun IH (fun g : H.toSubgroup =>
        (g.1 : Matrix κ κ ℂ) * lieMatrix H Y * (↑g.1⁻¹ : Matrix κ κ ℂ)) :=
    funext fun g => ContinuousAlternatingMap.ext fun _ => lieMatrix_adjoint H g Y
  have hcomp := congrArg (· ![X]) (DifferentialForm.mextDeriv_comp_clm (lieMatrix H)
    (GroupLieAlgebra.mdiffFormAt_ofFun_adjoint IH 1 Y))
  change DifferentialForm.mextDeriv IH _ 1 ![X] =
      lieMatrix H (DifferentialForm.mextDeriv IH
        (DifferentialForm.ofFun IH fun h => GroupLieAlgebra.adjoint IH h Y) 1 ![X]) at hcomp
  rw [GroupLieAlgebra.mextDeriv_adjoint_one IH X Y, hfn] at hcomp
  refine hcomp.symm.trans ((DifferentialForm.mextDeriv_ofFun_eq_mfderiv
    (I := IH) (G := Matrix κ κ ℂ) (hasMFDerivAt_conj_one H (lieMatrix H Y)).mdifferentiableAt
    X).trans ?_)
  exact congrArg (NormedSpace.fromTangentSpace _)
    (congrArg (· X) (hasMFDerivAt_conj_one H (lieMatrix H Y)).mfderiv)

end Derivatives

end ClosedSubgroup

end Matrix
