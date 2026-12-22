/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Units
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Algebra.MatrixLieAlgebra

/-!
# Real analytic Lie group structure on closed matrix subgroups

The Matrix Closed Subgroup Theorem (Cartan's theorem): every closed subgroup `H` of `GL(κ, ℂ)` is
a real analytic Lie group modelled on its Lie algebra `Matrix.ClosedSubgroupLieAlgebra H`, with
manifold regularity equivalent to entrywise regularity.

## i. Overview

Let `H : ClosedSubgroup (GeneralLinearGroup κ ℂ)` and let `𝔥 = lieAlgebraOfIsClosed H.toSubgroup
H.isClosed'` be its exponential-defined Lie algebra in `Matrix κ κ ℂ`. Because `Matrix κ κ ℂ`
carries multiple scoped norms in Mathlib, we package `𝔥` as a dedicated type
`Matrix.ClosedSubgroupLieAlgebra H` equipped with a single canonical real normed-space structure
(induced by the `ℓ^∞` operator norm), avoiding any topology diamond on the model space.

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
is the inclusion of the Lie algebra (`Matrix.ClosedSubgroup.mfderiv_val_one`).

## ii. Key results

- `Matrix.ClosedSubgroupLieAlgebra` : the canonical real normed-space model of the Lie algebra of a
  closed subgroup of `GL(κ, ℂ)`.
- `Matrix.ClosedSubgroup.exp` : the matrix exponential `ClosedSubgroupLieAlgebra H → H.toSubgroup`.
- `Matrix.ClosedSubgroup.expChart` : Cartan's local exponential chart near `1 : H.toSubgroup`.
- `Matrix.ClosedSubgroup.instChartedSpace` and `Matrix.ClosedSubgroup.instIsManifold` : the real
  analytic manifold structure on `H.toSubgroup`.
- `Matrix.ClosedSubgroup.contMDiffWithinAt_iff_entries` and
  `Matrix.ClosedSubgroup.contMDiff_iff_entries` : manifold `C^r` regularity into `H.toSubgroup` is
  equivalent to `C^r` regularity of each matrix entry.
- `Matrix.ClosedSubgroup.instLieGroup` : every closed subgroup of `GL(κ, ℂ)` is a real analytic
  Lie group.
- `Matrix.ClosedSubgroup.contMDiff_val` and `Matrix.ClosedSubgroup.mfderiv_val_one` :
  regularity of the matrix inclusion and its derivative at `1`.

## iii. Table of contents

- A. The canonical normed Lie algebra model
- B. Cartan's local exponential chart
- C. Real analytic Lie group structure and entrywise regularity
- D. Tangent derivatives at the identity and normed-space helpers

## iv. References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer (2015),
  Theorem 3.42.
-/

@[expose] public section

open Bundle Filter Matrix NormedSpace Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-!
## A. The canonical normed Lie algebra model
-/

/-- The Lie algebra of a closed subgroup `H` of `GL(κ, ℂ)`, packaged as a standalone type carrying
a single canonical real normed-space structure (induced by the `ℓ^∞` operator norm on
`Matrix κ κ ℂ`) to serve as the model space of `H.toSubgroup` without any topology diamond. -/
@[ext] structure ClosedSubgroupLieAlgebra (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) where
  /-- The underlying matrix in `Matrix κ κ ℂ`. -/
  val : Matrix κ κ ℂ
  /-- Membership in the exponential-defined Lie algebra `lieAlgebraOfIsClosed`. -/
  mem : val ∈ lieAlgebraOfIsClosed H.toSubgroup H.isClosed'

namespace ClosedSubgroupLieAlgebra

variable {H : ClosedSubgroup (GeneralLinearGroup κ ℂ)}

/-- View an element of `ClosedSubgroupLieAlgebra H` in `lieAlgebraOfIsClosed H.toSubgroup`. -/
def toSubmodule (X : ClosedSubgroupLieAlgebra H) :
    lieAlgebraOfIsClosed H.toSubgroup H.isClosed' := ⟨X.val, X.mem⟩

/-- View an element of `lieAlgebraOfIsClosed H.toSubgroup` in `ClosedSubgroupLieAlgebra H`. -/
def ofSubmodule (X : lieAlgebraOfIsClosed H.toSubgroup H.isClosed') :
    ClosedSubgroupLieAlgebra H := ⟨X.1, X.2⟩

@[simp] lemma ofSubmodule_toSubmodule (X : ClosedSubgroupLieAlgebra H) :
    ofSubmodule X.toSubmodule = X := rfl
@[simp] lemma toSubmodule_ofSubmodule (X : lieAlgebraOfIsClosed H.toSubgroup H.isClosed') :
    (ofSubmodule X).toSubmodule = X := rfl
@[simp] lemma val_toSubmodule (X : ClosedSubgroupLieAlgebra H) :
    (X.toSubmodule : Matrix κ κ ℂ) = X.val := rfl
@[simp] lemma val_ofSubmodule (X : lieAlgebraOfIsClosed H.toSubgroup H.isClosed') :
    (ofSubmodule X).val = X.1 := rfl

instance instZero : Zero (ClosedSubgroupLieAlgebra H) :=
  ⟨⟨0, (lieAlgebraOfIsClosed H.toSubgroup H.isClosed').zero_mem⟩⟩
instance instAdd : Add (ClosedSubgroupLieAlgebra H) :=
  ⟨fun X Y => ⟨X.val + Y.val, (lieAlgebraOfIsClosed H.toSubgroup H.isClosed').add_mem X.mem Y.mem⟩⟩
instance instNeg : Neg (ClosedSubgroupLieAlgebra H) :=
  ⟨fun X => ⟨-X.val, (lieAlgebraOfIsClosed H.toSubgroup H.isClosed').neg_mem X.mem⟩⟩
instance instSub : Sub (ClosedSubgroupLieAlgebra H) :=
  ⟨fun X Y => ⟨X.val - Y.val, (lieAlgebraOfIsClosed H.toSubgroup H.isClosed').sub_mem X.mem Y.mem⟩⟩
instance instSMulNat : SMul ℕ (ClosedSubgroupLieAlgebra H) :=
  ⟨fun n X => ⟨n • X.val, (lieAlgebraOfIsClosed H.toSubgroup H.isClosed').nsmul_mem X.mem n⟩⟩
instance instSMulInt : SMul ℤ (ClosedSubgroupLieAlgebra H) :=
  ⟨fun n X => ⟨n • X.val,
    (lieAlgebraOfIsClosed H.toSubgroup H.isClosed').toAddSubgroup.zsmul_mem X.mem n⟩⟩
instance instSMulReal : SMul ℝ (ClosedSubgroupLieAlgebra H) :=
  ⟨fun r X => ⟨r • X.val, (lieAlgebraOfIsClosed H.toSubgroup H.isClosed').smul_mem r X.mem⟩⟩

@[simp] lemma zero_val : (0 : ClosedSubgroupLieAlgebra H).val = 0 := rfl
@[simp] lemma add_val (X Y : ClosedSubgroupLieAlgebra H) : (X + Y).val = X.val + Y.val := rfl
@[simp] lemma neg_val (X : ClosedSubgroupLieAlgebra H) : (-X).val = -X.val := rfl
@[simp] lemma sub_val (X Y : ClosedSubgroupLieAlgebra H) : (X - Y).val = X.val - Y.val := rfl
@[simp] lemma smul_val (r : ℝ) (X : ClosedSubgroupLieAlgebra H) : (r • X).val = r • X.val := rfl

instance instAddCommGroup : AddCommGroup (ClosedSubgroupLieAlgebra H) :=
  Function.Injective.addCommGroup ClosedSubgroupLieAlgebra.val
    (fun _ _ h => ClosedSubgroupLieAlgebra.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleReal : Module ℝ (ClosedSubgroupLieAlgebra H) :=
  Function.Injective.module ℝ
    ({ toFun := ClosedSubgroupLieAlgebra.val, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      ClosedSubgroupLieAlgebra H →+ Matrix κ κ ℂ)
    (fun _ _ h => ClosedSubgroupLieAlgebra.ext h) (fun _ _ => rfl)

/-- Real-linear equivalence between `ClosedSubgroupLieAlgebra H` and `lieAlgebraOfIsClosed`. -/
def toSubmoduleEquiv (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) :
    ClosedSubgroupLieAlgebra H ≃ₗ[ℝ] lieAlgebraOfIsClosed H.toSubgroup H.isClosed' where
  toFun := toSubmodule
  invFun := ofSubmodule
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (ClosedSubgroupLieAlgebra H) :=
  (toSubmoduleEquiv H).symm.finiteDimensional

/-- The canonical real normed-group structure on `ClosedSubgroupLieAlgebra H`, induced by the
`ℓ^∞` operator norm on `Matrix κ κ ℂ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ClosedSubgroupLieAlgebra H) :=
  letI : NormedAddCommGroup (Matrix κ κ ℂ) := Matrix.linftyOpNormedAddCommGroup
  NormedAddCommGroup.induced (ClosedSubgroupLieAlgebra H) (Matrix κ κ ℂ)
    ({ toFun := ClosedSubgroupLieAlgebra.val, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      ClosedSubgroupLieAlgebra H →+ Matrix κ κ ℂ)
    (fun _ _ h => ClosedSubgroupLieAlgebra.ext h)

instance instNormedSpaceReal : NormedSpace ℝ (ClosedSubgroupLieAlgebra H) := by
  letI : NormedAddCommGroup (Matrix κ κ ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedSpace
  exact NormedSpace.induced ℝ (ClosedSubgroupLieAlgebra H) (Matrix κ κ ℂ)
    ({ toFun := ClosedSubgroupLieAlgebra.val, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : ClosedSubgroupLieAlgebra H →ₗ[ℝ] Matrix κ κ ℂ)

instance instProperSpace : ProperSpace (ClosedSubgroupLieAlgebra H) :=
  FiniteDimensional.proper ℝ (ClosedSubgroupLieAlgebra H)

instance instSecondCountableTopology : SecondCountableTopology (ClosedSubgroupLieAlgebra H) :=
  secondCountable_of_proper

instance instLocallyCompactSpace : LocallyCompactSpace (ClosedSubgroupLieAlgebra H) :=
  locallyCompact_of_proper

/-- Entry extraction `X ↦ X.val i j` as a continuous real-linear map
`ClosedSubgroupLieAlgebra H →L[ℝ] ℂ`. -/
def entryCLM (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (i j : κ) :
    ClosedSubgroupLieAlgebra H →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun X => X.val i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : ClosedSubgroupLieAlgebra H →ₗ[ℝ] ℂ)

@[simp]
lemma entryCLM_apply (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (i j : κ)
    (X : ClosedSubgroupLieAlgebra H) :
    entryCLM H i j X = X.val i j := rfl

end ClosedSubgroupLieAlgebra

namespace ClosedSubgroup

/-- The global exponential map `ClosedSubgroupLieAlgebra H → H.toSubgroup`, sending `X` to
`exp X`. -/
def exp (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (X : ClosedSubgroupLieAlgebra H) :
    H.toSubgroup :=
  ((mem_lieAlgebraOfIsClosed_iff.1 X.mem) 1).choose

@[simp]
lemma coe_exp (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (X : ClosedSubgroupLieAlgebra H) :
    ((ClosedSubgroup.exp H X).1 : Matrix κ κ ℂ) = NormedSpace.exp X.val := by
  simpa [exp] using ((mem_lieAlgebraOfIsClosed_iff.1 X.mem) 1).choose_spec

lemma coe_exp_inv (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (X : ClosedSubgroupLieAlgebra H) :
    (↑(ClosedSubgroup.exp H X).1⁻¹ : Matrix κ κ ℂ) = NormedSpace.exp (-X.val) := by
  rw [Matrix.coe_units_inv, coe_exp, Matrix.exp_neg]

@[simp]
lemma exp_zero (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) :
    ClosedSubgroup.exp H 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  simp

/-!
## B. Cartan's local exponential chart
-/

section CartanChart

open scoped Matrix.Norms.Operator RightActions

variable (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))

private def lieAlgebraOpEquiv :
    ClosedSubgroupLieAlgebra H ≃L[ℝ] lieAlgebraOfIsClosed H.toSubgroup H.isClosed' :=
  LinearEquiv.toContinuousLinearEquiv (ClosedSubgroupLieAlgebra.toSubmoduleEquiv H)

private def lieComplement : Submodule ℝ (Matrix κ κ ℂ) :=
  (Submodule.exists_isCompl (lieAlgebraOfIsClosed H.toSubgroup H.isClosed')).choose

private lemma isCompl_lieAlgebra_lieComplement :
    IsCompl (lieAlgebraOfIsClosed H.toSubgroup H.isClosed') (lieComplement H) :=
  (Submodule.exists_isCompl (lieAlgebraOfIsClosed H.toSubgroup H.isClosed')).choose_spec

private def splitEquiv :
    (ClosedSubgroupLieAlgebra H × lieComplement H) ≃L[ℝ] Matrix κ κ ℂ :=
  ((lieAlgebraOpEquiv H).prodCongr (ContinuousLinearEquiv.refl ℝ (lieComplement H))).trans
    (LinearEquiv.toContinuousLinearEquiv
      (Submodule.prodEquivOfIsCompl (lieAlgebraOfIsClosed H.toSubgroup H.isClosed')
        (lieComplement H) (isCompl_lieAlgebra_lieComplement H)))

@[simp]
private lemma splitEquiv_apply (p : ClosedSubgroupLieAlgebra H × lieComplement H) :
    splitEquiv H p = p.1.val + p.2.1 := rfl

private def cartanMap (p : ClosedSubgroupLieAlgebra H × lieComplement H) : Matrix κ κ ℂ :=
  NormedSpace.exp p.1.val * NormedSpace.exp p.2.1

private lemma cartanMap_zero : cartanMap H 0 = 1 := by
  simp [cartanMap]

private lemma contDiff_cartanMap : ContDiff ℝ ω (cartanMap H) := by
  have hexp : ContDiff ℝ ω (NormedSpace.exp : Matrix κ κ ℂ → Matrix κ κ ℂ) :=
    contDiff_iff_contDiffAt.2 fun A => (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt
  have h1 : ContDiff ℝ ω (fun p : ClosedSubgroupLieAlgebra H × lieComplement H => p.1.val) :=
    ((lieAlgebraOfIsClosed H.toSubgroup H.isClosed').subtypeL.comp
      (lieAlgebraOpEquiv H).toContinuousLinearMap).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ω (fun p : ClosedSubgroupLieAlgebra H × lieComplement H => p.2.1) :=
    (lieComplement H).subtypeL.contDiff.comp contDiff_snd
  exact (hexp.comp h1).mul (hexp.comp h2)

private lemma hasStrictFDerivAt_cartanMap_zero :
    HasStrictFDerivAt (cartanMap H)
      (splitEquiv H : (ClosedSubgroupLieAlgebra H × lieComplement H) →L[ℝ] Matrix κ κ ℂ) 0 := by
  let L₁ : (ClosedSubgroupLieAlgebra H × lieComplement H) →L[ℝ] Matrix κ κ ℂ :=
    ((lieAlgebraOfIsClosed H.toSubgroup H.isClosed').subtypeL.comp
      (lieAlgebraOpEquiv H).toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ (ClosedSubgroupLieAlgebra H) (lieComplement H))
  let L₂ : (ClosedSubgroupLieAlgebra H × lieComplement H) →L[ℝ] Matrix κ κ ℂ :=
    (lieComplement H).subtypeL.comp
      (ContinuousLinearMap.snd ℝ (ClosedSubgroupLieAlgebra H) (lieComplement H))
  have h1 := (hasStrictFDerivAt_exp_zero (𝔸 := Matrix κ κ ℂ)).comp
    (0 : ClosedSubgroupLieAlgebra H × lieComplement H) (by simpa [L₁] using L₁.hasStrictFDerivAt)
  have h2 := (hasStrictFDerivAt_exp_zero (𝔸 := Matrix κ κ ℂ)).comp
    (0 : ClosedSubgroupLieAlgebra H × lieComplement H) (by simpa [L₂] using L₂.hasStrictFDerivAt)
  have hmul := h1.mul' h2
  rw [hasStrictFDerivAt_iff_isLittleO] at hmul
  refine (hasStrictFDerivAt_iff_isLittleO (f := cartanMap H)
    (f' := (splitEquiv H : (ClosedSubgroupLieAlgebra H × lieComplement H) →L[ℝ] Matrix κ κ ℂ))).2 ?_
  refine hmul.congr (fun q => ?_) (fun _ => rfl)
  change NormedSpace.exp (L₁ q.1) * NormedSpace.exp (L₂ q.1) -
      NormedSpace.exp (L₁ q.2) * NormedSpace.exp (L₂ q.2) -
      (NormedSpace.exp (L₁ 0) * L₂ (q.1 - q.2) + L₁ (q.1 - q.2) * NormedSpace.exp (L₂ 0)) =
    cartanMap H q.1 - cartanMap H q.2 - splitEquiv H (q.1 - q.2)
  have hL10 : L₁ 0 = 0 := map_zero L₁
  have hL20 : L₂ 0 = 0 := map_zero L₂
  rw [hL10, hL20, NormedSpace.exp_zero, one_mul, mul_one, add_comm]
  rfl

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
  have hz_lie : z ∈ lieAlgebraOfIsClosed H.toSubgroup H.isClosed' := by
    intro t
    let m : ℕ → ℤ := fun j => ⌊t / ‖(p (φ j)).2.1‖⌋
    have hm_tendsto := tendsto_floor_div_mul (fun j => hr_pos (φ j))
      (hr_tendsto.comp hφ_mono.tendsto_atTop) t
    have hsmul_lim : Tendsto (fun j => (m j : ℝ) • (p (φ j)).2.1) atTop (𝓝 (t • z)) := by
      refine (hm_tendsto.smul hz_lim).congr fun j => ?_
      change ((m j : ℝ) * ‖(p (φ j)).2.1‖) • (‖(p (φ j)).2.1‖⁻¹ • (p (φ j)).2.1) = _
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hr_pos (φ j)).ne', mul_one]
    refine Matrix.mem_range_of_tendsto_of_isUnit H.isClosed' (Matrix.isUnit_exp _)
      (Eventually.of_forall fun j => ?_)
      (NormedSpace.exp_continuous.continuousAt.tendsto.comp hsmul_lim)
    obtain ⟨g, hg⟩ := hY_mem (φ j)
    refine ⟨g ^ (m j), ?_⟩
    dsimp only [Function.comp_apply]
    cases m j with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_smul_eq_nsmul,
        zpow_natCast, Subgroup.coe_pow, Units.val_pow_eq_pow_val, hg, NormedSpace.exp_nsmul]
      rfl
    | negSucc n =>
      simp only [Int.cast_negSucc, neg_smul, Nat.cast_smul_eq_nsmul,
        zpow_negSucc, Subgroup.coe_inv, Subgroup.coe_pow, Matrix.coe_units_inv,
        Units.val_pow_eq_pow_val, hg]
      have hpow : NormedSpace.exp ((n + 1) • (p (φ j)).2.1) =
          NormedSpace.exp (p (φ j)).2.1 ^ (n + 1) :=
        NormedSpace.exp_nsmul _ _
      rw [← hpow]
      exact Matrix.inv_eq_right_inv <|
        (NormedSpace.exp_add_of_commute (Commute.neg_right rfl)).symm.trans (by simp)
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

private def logCoords (A : Matrix κ κ ℂ) : ClosedSubgroupLieAlgebra H :=
  ((cartanHomeomorph H).symm A).1

private lemma continuous_exp_op : Continuous (ClosedSubgroup.exp H) := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · simp only [Function.comp_def, coe_exp]
    have hval : Continuous (fun X : ClosedSubgroupLieAlgebra H => X.val) :=
      ((lieAlgebraOfIsClosed H.toSubgroup H.isClosed').subtypeL.comp
        (lieAlgebraOpEquiv H).toContinuousLinearMap).continuous
    have hexp_op : Continuous (fun X : ClosedSubgroupLieAlgebra H => NormedSpace.exp X.val) :=
      NormedSpace.exp_continuous.comp hval
    exact continuous_pi fun i => continuous_pi fun j =>
      ((LinearMap.toContinuousLinearMap
        ({ toFun := fun A : Matrix κ κ ℂ => A i j
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : Matrix κ κ ℂ →ₗ[ℝ] ℂ)).continuous).comp hexp_op
  · simp only [Function.comp_def, coe_exp_inv]
    have hval : Continuous (fun X : ClosedSubgroupLieAlgebra H => -X.val) :=
      ((lieAlgebraOfIsClosed H.toSubgroup H.isClosed').subtypeL.comp
        (lieAlgebraOpEquiv H).toContinuousLinearMap).continuous.neg
    have hexp_op : Continuous (fun X : ClosedSubgroupLieAlgebra H => NormedSpace.exp (-X.val)) :=
      NormedSpace.exp_continuous.comp hval
    exact continuous_pi fun i => continuous_pi fun j =>
      ((LinearMap.toContinuousLinearMap
        ({ toFun := fun A : Matrix κ κ ℂ => A i j
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : Matrix κ κ ℂ →ₗ[ℝ] ℂ)).continuous).comp hexp_op

private def matrixEntryToOpHomeomorph : (κ → κ → ℂ) ≃ₜ Matrix κ κ ℂ :=
  (LinearEquiv.toContinuousLinearEquiv (Matrix.ofLinearEquiv ℝ)).toHomeomorph

private lemma continuous_coe_toOp :
    Continuous (fun g : H.toSubgroup =>
      matrixEntryToOpHomeomorph (fun i j => (g.1 : Matrix κ κ ℂ) i j)) := by
  refine matrixEntryToOpHomeomorph.continuous.comp
    (continuous_pi fun i => continuous_pi fun j => ?_)
  exact (continuous_apply j).comp ((continuous_apply i).comp
    ((Units.continuous_val (M := Matrix κ κ ℂ)).comp continuous_subtypeVal))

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
@[no_expose] def expChart : OpenPartialHomeomorph (ClosedSubgroupLieAlgebra H) H.toSubgroup where
  toFun := ClosedSubgroup.exp H
  invFun g := logCoords H (g.1 : Matrix κ κ ℂ)
  source := {X : ClosedSubgroupLieAlgebra H | (X, (0 : lieComplement H)) ∈ cartanDomain H}
  target := {g : H.toSubgroup | (g.1 : Matrix κ κ ℂ) ∈ cartanHomeomorph H '' cartanDomain H}
  map_source' X hX := ⟨(X, 0), hX, by simp [cartanHomeomorph_apply]⟩
  map_target' g hg := by
    obtain ⟨hdom, h2⟩ := cartan_symm_eq_of_mem_image H hg
    change (logCoords H (g.1 : Matrix κ κ ℂ), (0 : lieComplement H)) ∈ cartanDomain H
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
    simpa [logCoords] using hright
  open_source := (isOpen_cartanDomain H).preimage (continuous_id.prodMk continuous_const)
  open_target := by
    have hop : IsOpen (cartanHomeomorph H '' cartanDomain H) :=
      (cartanHomeomorph H).isOpen_image_of_subset_source (isOpen_cartanDomain H)
        (fun _ h => h.1.1)
    exact hop.preimage (continuous_coe_toOp H)
  continuousOn_toFun := (continuous_exp_op H).continuousOn
  continuousOn_invFun := by
    have hsub : cartanHomeomorph H '' cartanDomain H ⊆ (cartanHomeomorph H).target := by
      rintro _ ⟨p, hp, rfl⟩
      exact (cartanHomeomorph H).map_source hp.1.1
    exact continuous_fst.comp_continuousOn ((cartanHomeomorph H).continuousOn_symm.comp
      (continuous_coe_toOp H).continuousOn (fun _ hg => hsub hg))

lemma zero_mem_expChart_source : (0 : ClosedSubgroupLieAlgebra H) ∈ (expChart H).source :=
  zero_mem_cartanDomain H

lemma one_mem_expChart_target : (1 : H.toSubgroup) ∈ (expChart H).target :=
  ⟨0, zero_mem_cartanDomain H, by simp [cartanHomeomorph_apply]⟩

private lemma contDiffAt_logCoords_of_mem_target {g : H.toSubgroup}
    (hg : g ∈ (expChart H).target) :
    ContDiffAt ℝ ω (logCoords H) (g.1 : Matrix κ κ ℂ) := by
  obtain ⟨p, hp, hpg⟩ := hg
  rw [← hpg]
  exact contDiffAt_fst.comp _ hp.2

private lemma contDiff_exp_val :
    ContDiff ℝ ω (fun X : ClosedSubgroupLieAlgebra H => NormedSpace.exp X.val) := by
  have hexp : ContDiff ℝ ω (NormedSpace.exp : Matrix κ κ ℂ → Matrix κ κ ℂ) :=
    contDiff_iff_contDiffAt.2 fun A => (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt
  exact hexp.comp
    ((lieAlgebraOfIsClosed H.toSubgroup H.isClosed').subtypeL.comp
      (lieAlgebraOpEquiv H).toContinuousLinearMap).contDiff

end CartanChart

/-!
## C. Real analytic Lie group structure and entrywise regularity
-/

section Atlas

variable (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))

private def translatedChart (g : H.toSubgroup) :
    OpenPartialHomeomorph H.toSubgroup (ClosedSubgroupLieAlgebra H) :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans (expChart H).symm

private lemma mem_translatedChart_source (g : H.toSubgroup) :
    g ∈ (translatedChart H g).source := by
  simp only [translatedChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
    OpenPartialHomeomorph.symm_source, Set.mem_inter_iff, Set.mem_univ, true_and,
    Set.mem_preimage]
  change g⁻¹ * g ∈ (expChart H).target
  rw [inv_mul_cancel]
  exact one_mem_expChart_target H

private lemma translatedChart_apply (g h : H.toSubgroup) :
    translatedChart H g h = logCoords H ((g⁻¹ * h).1 : Matrix κ κ ℂ) := rfl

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
  change logCoords H (((1 : H.toSubgroup)⁻¹ * 1).1 : Matrix κ κ ℂ) = 0
  rw [inv_one, one_mul]
  have h := (expChart H).left_inv (zero_mem_expChart_source H)
  simpa [expChart] using h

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
  have hl : ContDiffAt ℝ ω (logCoords H)
      (((k⁻¹).1 : Matrix κ κ ℂ) * ((g.1 : Matrix κ κ ℂ) * NormedSpace.exp X.val)) := by
    have hk' : k⁻¹ * (g * ClosedSubgroup.exp H X) ∈ (expChart H).target := by
      rw [← translatedChart_symm_apply H g X]
      exact hk.2
    have h := contDiffAt_logCoords_of_mem_target H hk'
    simpa only [Subgroup.coe_mul, Units.val_mul, coe_exp] using h
  have hP : ContDiff ℝ ω (fun Y : ClosedSubgroupLieAlgebra H =>
      ((k⁻¹).1 : Matrix κ κ ℂ) * ((g.1 : Matrix κ κ ℂ) * NormedSpace.exp Y.val)) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_exp_val H))
  change ContDiffWithinAt ℝ ω (fun Y => translatedChart H k ((translatedChart H g).symm Y)) _ X
  simp only [translatedChart_symm_apply, translatedChart_apply, Subgroup.coe_mul, Units.val_mul,
    coe_exp]
  exact (hl.comp X hP.contDiffAt).contDiffWithinAt

end Atlas

section EntrywiseRegularity

variable {H : ClosedSubgroup (GeneralLinearGroup κ ℂ)}
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] [TopologicalSpace M] [ChartedSpace HM M]
  {IM : ModelWithCorners ℝ EM HM} {r : ℕ∞ω}

/-- Each matrix entry `g ↦ (g.1 : Matrix κ κ ℂ) i j` is real analytic on `H.toSubgroup`. -/
lemma contMDiff_entry_analytic (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (i j : κ) :
    ContMDiff 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, ℂ) ω
      (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ) i j) := by
  let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
  intro g
  rw [contMDiffAt_iff_source]
  apply ContDiffWithinAt.contMDiffWithinAt
  change ContDiffWithinAt ℝ ω
    (fun X : ClosedSubgroupLieAlgebra H =>
      (((chartAt (ClosedSubgroupLieAlgebra H) g).symm X).1 : Matrix κ κ ℂ) i j) _ _
  simp only [chartAt_symm_apply, Subgroup.coe_mul, Units.val_mul, coe_exp]
  let Eij : Matrix κ κ ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix κ κ ℂ →ₗ[ℝ] ℂ)
  exact (Eij.contDiff.comp (contDiff_const.mul (contDiff_exp_val H))).contDiffWithinAt

/-- Each matrix entry `g ↦ (g.1 : Matrix κ κ ℂ) i j` is `C^r` on `H.toSubgroup`. -/
lemma contMDiff_entry (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (i j : κ) :
    ContMDiff 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, ℂ) r
      (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ) i j) :=
  (contMDiff_entry_analytic H i j).of_le le_top

/-- Within a set at a point, a map `f : M → H.toSubgroup` is `C^r` if and only if every matrix
entry `(f y) i j` is `C^r` there. -/
lemma contMDiffWithinAt_iff_entries {f : M → H.toSubgroup} {s : Set M} {x : M} :
    ContMDiffWithinAt IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f s x ↔
      ∀ i j, ContMDiffWithinAt IM 𝓘(ℝ, ℂ) r (fun y => ((f y).1 : Matrix κ κ ℂ) i j) s x := by
  constructor
  · intro hf i j
    exact (contMDiff_entry H i j).contMDiffAt.comp_contMDiffWithinAt x hf
  · intro hf
    let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
    have hf_pi : ContMDiffWithinAt IM 𝓘(ℝ, κ → κ → ℂ) r
        (fun y i j => ((f y).1 : Matrix κ κ ℂ) i j) s x :=
      contMDiffWithinAt_pi_module_iff.2 fun i => contMDiffWithinAt_pi_module_iff.2 (hf i)
    let e : (κ → κ → ℂ) ≃L[ℝ] Matrix κ κ ℂ :=
      LinearEquiv.toContinuousLinearEquiv (Matrix.ofLinearEquiv ℝ)
    have hf_mat_cont : ContinuousWithinAt (fun y => ((f y).1 : Matrix κ κ ℂ)) s x :=
      continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => (hf i j).continuousWithinAt
    have hcont : ContinuousWithinAt f s x :=
      Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2
        ((Units.isOpenEmbedding_val (R := Matrix κ κ ℂ)).isInducing.continuousWithinAt_iff.2
          hf_mat_cont)
    rw [contMDiffWithinAt_iff_target]
    refine ⟨hcont, ?_⟩
    have hx : ContDiffAt ℝ ω (logCoords H) (((f x)⁻¹ * f x).1 : Matrix κ κ ℂ) := by
      rw [inv_mul_cancel]
      exact contDiffAt_logCoords_of_mem_target H (one_mem_expChart_target H)
    let Lmul : Matrix κ κ ℂ →L[ℝ] Matrix κ κ ℂ :=
      ContinuousLinearMap.mul ℝ (Matrix κ κ ℂ) ((f x)⁻¹.1 : Matrix κ κ ℂ)
    have hphi : ContDiffAt ℝ ω (fun A : κ → κ → ℂ => logCoords H (Lmul (e A)))
        (fun i j => ((f x).1 : Matrix κ κ ℂ) i j) := by
      have heq : Lmul (e (fun i j => ((f x).1 : Matrix κ κ ℂ) i j)) =
          (((f x)⁻¹ * f x).1 : Matrix κ κ ℂ) := rfl
      rw [← heq] at hx
      exact hx.comp (fun i j => ((f x).1 : Matrix κ κ ℂ) i j)
        (Lmul.comp e.toContinuousLinearMap).contDiff.contDiffAt
    have hres := (hphi.of_le (show r ≤ ω from le_top)).comp_contMDiffWithinAt hf_pi
    exact hres.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) rfl

/-- At a point, a map `f : M → H.toSubgroup` is `C^r` if and only if every matrix entry is `C^r`. -/
lemma contMDiffAt_iff_entries {f : M → H.toSubgroup} {x : M} :
    ContMDiffAt IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f x ↔
      ∀ i j, ContMDiffAt IM 𝓘(ℝ, ℂ) r (fun y => ((f y).1 : Matrix κ κ ℂ) i j) x :=
  contMDiffWithinAt_iff_entries

/-- On a set, a map `f : M → H.toSubgroup` is `C^r` if and only if every matrix entry is `C^r`. -/
lemma contMDiffOn_iff_entries {f : M → H.toSubgroup} {s : Set M} :
    ContMDiffOn IM 𝓘(ℝ, ClosedSubgroupLieAlgebra H) r f s ↔
      ∀ i j, ContMDiffOn IM 𝓘(ℝ, ℂ) r (fun x => ((f x).1 : Matrix κ κ ℂ) i j) s :=
  ⟨fun h i j x hx => contMDiffWithinAt_iff_entries.1 (h x hx) i j,
    fun h x hx => contMDiffWithinAt_iff_entries.2 fun i j => h i j x hx⟩

/-- Globally, a map `f : M → H.toSubgroup` is `C^r` if and only if every matrix entry is `C^r`. -/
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
    rw [contMDiff_iff_entries]
    intro i j
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    refine ContMDiff.sum fun k _ => ?_
    exact contDiff_mul.comp_contMDiff
      (((contMDiff_entry_analytic H i k).comp contMDiff_fst).prodMk_space
        ((contMDiff_entry_analytic H k j).comp contMDiff_snd))
  contMDiff_inv := by
    let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedAlgebra
    intro g
    rw [contMDiffAt_iff_entries]
    intro i j
    let e : (κ → κ → ℂ) ≃L[ℝ] Matrix κ κ ℂ :=
      LinearEquiv.toContinuousLinearEquiv (Matrix.ofLinearEquiv ℝ)
    let Eij : Matrix κ κ ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Matrix κ κ ℂ →ₗ[ℝ] ℂ)
    have hpi : ContMDiffAt 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, κ → κ → ℂ) ω
        (fun h : H.toSubgroup => fun a b => (h.1 : Matrix κ κ ℂ) a b) g :=
      contMDiffAt_pi_module_iff.2 fun a =>
        contMDiffAt_pi_module_iff.2 fun b => (contMDiff_entry_analytic H a b).contMDiffAt
    have hinv : ContDiffAt ℝ ω (fun A : κ → κ → ℂ => Eij (Ring.inverse (e A)))
        (fun a b => (g.1 : Matrix κ κ ℂ) a b) := by
      have hring : ContDiffAt ℝ ω (Ring.inverse : Matrix κ κ ℂ → Matrix κ κ ℂ)
          (e (fun a b => (g.1 : Matrix κ κ ℂ) a b)) := contDiffAt_ringInverse ℝ g.1
      exact Eij.contDiff.contDiffAt.comp _
        (hring.comp (fun a b => (g.1 : Matrix κ κ ℂ) a b) e.contDiff.contDiffAt)
    refine (hinv.comp_contMDiffAt hpi).congr_of_eventuallyEq (Eventually.of_forall fun h => ?_)
    change (↑h.1⁻¹ : Matrix κ κ ℂ) i j = Ring.inverse (h.1 : Matrix κ κ ℂ) i j
    rw [Ring.inverse_unit]

end EntrywiseRegularity

/-!
## D. Tangent derivatives at the identity and normed-space helpers
-/

section Derivatives

open scoped Matrix.Norms.Operator

/-- The identity chart for matrices with their usual entrywise topology, modelled on the
operator-norm space. The two topologies agree definitionally. -/
@[instance_reducible, local instance]
def matrixChartedSpace :
    @ChartedSpace (Matrix κ κ ℂ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (Matrix κ κ ℂ) instTopologicalSpaceMatrix :=
  chartedSpaceSelf _

/-- The inclusion of the closed subgroup into the ambient matrix space is real analytic. -/
lemma contMDiff_val (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) {r : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, Matrix κ κ ℂ) r
      (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) := by
  let e : (κ → κ → ℂ) ≃L[ℝ] Matrix κ κ ℂ :=
    LinearEquiv.toContinuousLinearEquiv (Matrix.ofLinearEquiv ℝ)
  have h : ContMDiff 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, κ → κ → ℂ) r
      (fun g : H.toSubgroup => fun i j => (g.1 : Matrix κ κ ℂ) i j) :=
    contMDiff_pi_module_iff.2 fun i => contMDiff_pi_module_iff.2 fun j => contMDiff_entry H i j
  exact e.contDiff.comp_contMDiff h

/-- The derivative at the identity of the matrix inclusion sends each Lie algebra element
to its underlying matrix. -/
lemma mfderiv_val_one (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))
    (X : GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra H) H.toSubgroup) :
    mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, Matrix κ κ ℂ)
        (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) (1 : H.toSubgroup) X =
      (show ClosedSubgroupLieAlgebra H from X).val := by
  have hmd := (contMDiff_val H (r := ω)).mdifferentiable (by simp) (1 : H.toSubgroup)
  rw [hmd.mfderiv]
  let Lval : ClosedSubgroupLieAlgebra H →L[ℝ] Matrix κ κ ℂ :=
    (lieAlgebraOfIsClosed H.toSubgroup H.isClosed').subtypeL.comp
      (lieAlgebraOpEquiv H).toContinuousLinearMap
  have hcomp : ((fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ)) ∘
      (chartAt (ClosedSubgroupLieAlgebra H) (1 : H.toSubgroup)).symm) =
      fun A => NormedSpace.exp (Lval A) := by
    funext A
    simp only [Function.comp_apply, chartAt_symm_apply, one_mul, coe_exp]
    rfl
  have hfderiv : HasFDerivAt (fun A => NormedSpace.exp (Lval A)) Lval 0 := by
    have hexp : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ (Matrix κ κ ℂ)) (Lval 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero.hasFDerivAt
    exact hexp.comp 0 Lval.hasFDerivAt
  simp only [writtenInExtChartAt, Function.id_comp, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Set.range_id,
    fderivWithin_univ, chartAt_one_one, hcomp]
  exact congrArg (fun L => L (show ClosedSubgroupLieAlgebra H from X)) hfderiv.fderiv

/-- The manifold derivative at `1 : H.toSubgroup` of the `(i, j)`-matrix entry is entry evaluation
`X ↦ X.val i j`. -/
lemma mfderiv_entry_one (H : ClosedSubgroup (GeneralLinearGroup κ ℂ)) (i j : κ)
    (X : GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra H) H.toSubgroup) :
    mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, ℂ)
        (fun g : H.toSubgroup => (g.1 : Matrix κ κ ℂ) i j) (1 : H.toSubgroup) X =
      (show ClosedSubgroupLieAlgebra H from X).val i j := by
  let Eij : Matrix κ κ ℂ →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  have h := (contMDiff_val H (r := ω)).mdifferentiable (by simp) (1 : H.toSubgroup)
  have he := Eij.hasFDerivAt.hasMFDerivAt.comp (1 : H.toSubgroup) h.hasMFDerivAt
  exact (congrArg (fun L => L X) he.mfderiv).trans (congrArg Eij (mfderiv_val_one H X))

/-- The manifold derivative at `1 : H.toSubgroup` of the entrywise map `g ↦ (i, j ↦ g i j)` is
`X ↦ (i, j ↦ X.val i j)`. -/
lemma mfderiv_entries_one (H : ClosedSubgroup (GeneralLinearGroup κ ℂ))
    (X : GroupLieAlgebra 𝓘(ℝ, ClosedSubgroupLieAlgebra H) H.toSubgroup) (a b : κ) :
    mfderiv 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, κ → κ → ℂ)
        (fun h : H.toSubgroup => fun i j => (h.1 : Matrix κ κ ℂ) i j) (1 : H.toSubgroup) X a b =
      (show ClosedSubgroupLieAlgebra H from X).val a b := by
  have hφ : ContMDiff 𝓘(ℝ, ClosedSubgroupLieAlgebra H) 𝓘(ℝ, κ → κ → ℂ) ∞
      (fun h : H.toSubgroup => fun i j => (h.1 : Matrix κ κ ℂ) i j) :=
    contMDiff_pi_module_iff.2 fun i => contMDiff_pi_module_iff.2 fun j => contMDiff_entry H i j
  have hφ1 := hφ.contMDiffAt (x := (1 : H.toSubgroup)) |>.mdifferentiableAt (by simp)
  let P : (κ → κ → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (κ → κ → ℂ) →ₗ[ℝ] ℂ)
  have hcomp_ab := (P.hasFDerivAt.hasMFDerivAt (x := fun i j => ((1 : H.toSubgroup).1 :
    Matrix κ κ ℂ) i j)).comp (1 : H.toSubgroup) hφ1.hasMFDerivAt
  have h := congrArg (fun M => M X) hcomp_ab.mfderiv
  exact h.symm.trans (mfderiv_entry_one H a b X)

omit [DecidableEq κ] in
/-- Smoothness of a matrix-valued map (under the operator norm) is equivalent to smoothness of
each complex entry. -/
lemma contDiff_matrix_iff_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix κ κ ℂ} :
    letI : NormedAddCommGroup (Matrix κ κ ℂ) := Matrix.linftyOpNormedAddCommGroup
    letI : NormedSpace ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedSpace
    ContDiff ℝ ∞ f ↔ ∀ i j, ContDiff ℝ ∞ (fun x => f x i j) := by
  let _ : NormedAddCommGroup (Matrix κ κ ℂ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix κ κ ℂ) := Matrix.linftyOpNormedSpace
  let e : (κ → κ → ℂ) ≃L[ℝ] Matrix κ κ ℂ :=
    LinearEquiv.toContinuousLinearEquiv (Matrix.ofLinearEquiv ℝ)
  constructor
  · intro hf i j
    exact contDiff_pi.1 (contDiff_pi.1 (e.symm.contDiff.comp hf) i) j
  · intro hf
    exact e.contDiff.comp (contDiff_pi.2 fun i => contDiff_pi.2 fun j => hf i j)

/-- Smoothness of a function on `TangentBundle 𝓘(ℝ, E) E` is equivalent to joint smoothness on
`E × E`. -/
lemma contMDiff_tangentBundle_self_iff_contDiff {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : E → E → F} :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, F) ∞ (fun v : TangentBundle 𝓘(ℝ, E) E => s v.proj v.snd) ↔
      ContDiff ℝ ∞ (fun z : E × E => s z.1 z.2) := by
  have hto : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞
      (fun z : E × E => (TotalSpace.mk' E z.1 z.2 : TangentBundle 𝓘(ℝ, E) E)) := by
    intro z₀
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contDiff_fst.contMDiff.contMDiffAt, ?_⟩
    have htriv : (fun z : E × E => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z₀.1
        (TotalSpace.mk' E z.1 z.2 : TangentBundle 𝓘(ℝ, E) E)).2) = Prod.snd := by
      funext z; simp
    rw [htriv]
    exact contDiff_snd.contMDiff.contMDiffAt
  have hfrom : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) ∞
      (fun v : TangentBundle 𝓘(ℝ, E) E => (v.proj, (v.snd : E))) := by
    intro v₀
    have hid : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ id v₀ := contMDiffAt_id
    rw [contMDiffAt_totalSpace_iff] at hid
    simp only [id_eq] at hid
    have htriv : (fun v : TangentBundle 𝓘(ℝ, E) E => (trivializationAt E (TangentSpace 𝓘(ℝ, E))
        v₀.proj v).2) = fun v => (v.snd : E) := by
      funext v; simp; rfl
    rw [htriv] at hid
    exact hid.1.prodMk_space hid.2
  exact ⟨fun hs => contMDiff_iff_contDiff.1 (hs.comp hto), fun hs => hs.contMDiff.comp hfrom⟩

end Derivatives

end ClosedSubgroup

end Matrix
