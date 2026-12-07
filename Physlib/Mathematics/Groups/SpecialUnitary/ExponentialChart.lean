/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Physlib.Mathematics.Groups.SpecialUnitary.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local exponential coordinates of the special unitary group

An exponential chart near the identity and its analytic local inverse in matrix coordinates.

## i. Overview

Small special unitary gauge transformations can be described exactly by traceless skew-Hermitian
generators through `g = exp X`. For transformations that vary over spacetime, local inverse
coordinates allow regularity questions to be studied using matrix calculus on the generators.
This is a step towards the Lie group structures on the `SU(3)` and `SU(2)` factors of the
unquotiented Standard Model gauge group `StandardModel.GaugeGroupI`.

The global matrix exponential on traceless skew-Hermitian matrices is locally invertible
at zero. The inverse function theorem first provides an inverse in the ambient matrix
space. On a sufficiently small neighborhood, unitarity and the determinant formula force
that inverse to be skew-Hermitian and traceless. This gives an open partial homeomorphism
from the real model space to a neighborhood of the identity in the special unitary group.

The inverse coordinates have an analytic extension to an ambient matrix neighborhood.
This supports subsequent chart constructions and regularity arguments without imposing
an atlas on the group here. The chosen extension has no logarithm interpretation away
from its stated domain. All constructions allow arbitrary finite matrix indices.

## ii. Key results

* `Matrix.specialUnitaryGroup.expOpenPartialHomeomorph`: the local exponential chart.
* `Matrix.specialUnitaryGroup.zero_mem_expOpenPartialHomeomorph_source`: its domain
  contains zero.
* `Matrix.specialUnitaryGroup.one_mem_expOpenPartialHomeomorph_target`: its target
  contains the identity.
* `Matrix.specialUnitaryGroup.expOpenPartialHomeomorph_symm_apply`: the inverse chart
  is given by ambient logarithmic coordinates.
* `Matrix.specialUnitaryGroup.matrixLogCoordinates`: an analytic ambient extension of the inverse
  on the chart target.

## iii. Table of contents

- A. The exponential chart
- B. Inverse coordinates and basic properties

## iv. References

* None.
-/

public section

open Set Filter NormedSpace
open scoped Matrix Topology ContDiff

noncomputable section

namespace Matrix.specialUnitaryGroup

local notation "Mat[" ι "]" => Matrix ι ι ℂ
local notation "SU[" ι "]" => Matrix.specialUnitaryGroup ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator

/-!
## A. The exponential chart
-/

/-- The local inverse function theorem applied to matrix exponentiation at zero. -/
private def matrixExpHomeomorph (ι : Type*) [Fintype ι] [DecidableEq ι] :
    OpenPartialHomeomorph (Mat[ι]) (Mat[ι]) := by
  let L := ContinuousLinearEquiv.refl ℝ (Mat[ι])
  have h : HasStrictFDerivAt (NormedSpace.exp : Mat[ι] → Mat[ι]) (L : Mat[ι] →L[ℝ] Mat[ι]) 0 :=
    hasStrictFDerivAt_exp_zero
  exact h.toOpenPartialHomeomorph _

/-- The set of matrices where the chosen local inverse of the exponential is analytic. -/
private def matrixLogDomain (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Mat[ι]) :=
  { A | ContDiffAt ℝ ω ((matrixExpHomeomorph ι).symm : Mat[ι] → Mat[ι]) A }

/-- An open neighborhood of zero on which conjugate transpose and negation stay in
the domain of injectivity. The trace bound selects the zero branch of the scalar logarithm. -/
private def matrixExpSource (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Mat[ι]) :=
  (matrixExpHomeomorph ι).source ∩ ((fun A : Mat[ι] => Aᴴ) ⁻¹' (matrixExpHomeomorph ι).source ∩
    ((fun A : Mat[ι] => -A) ⁻¹' (matrixExpHomeomorph ι).source ∩
      ({A : Mat[ι] | |A.trace.im| < Real.pi} ∩ (matrixExpHomeomorph ι) ⁻¹' matrixLogDomain ι)))

/-- A continuous linear projection onto the real model subspace. -/
private def modelProjection (ι : Type*) [Fintype ι] :
    Mat[ι] →L[ℝ] modelSubmodule ι :=
  let h := Submodule.exists_isCompl (modelSubmodule ι)
  ((modelSubmodule ι).projectionOnto h.choose h.choose_spec).toContinuousLinearMap

/-- The ambient inverse-coordinate function used to construct the exponential chart. -/
private def localMatrixLogCoordinates (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Mat[ι] → modelSubmodule ι :=
  fun A => modelProjection ι ((matrixExpHomeomorph ι).symm A)

/-- Matrix exponentiation as an open partial homeomorphism near the identity of the special
unitary group. -/
def expOpenPartialHomeomorph (ι : Type*) [Fintype ι] [DecidableEq ι] :
    OpenPartialHomeomorph (modelSubmodule ι) (SU[ι]) where
  toFun := exp
  invFun U := localMatrixLogCoordinates ι U.val
  source := Subtype.val ⁻¹' matrixExpSource ι
  target := Subtype.val ⁻¹' ((matrixExpHomeomorph ι) '' matrixExpSource ι)
  map_source' A hA := ⟨A.val, hA, by rw [matrixExpHomeomorph_apply, coe_exp]⟩
  map_target' U hU := matrixLogCoordinates_mem_source hU
  left_inv' A hA := by simpa only [coe_exp] using matrixLogCoordinates_exp A hA
  right_inv' U hU := by
    apply Subtype.ext
    simpa only [coe_exp] using exp_matrixLogCoordinates hU
  open_source := (isOpen_matrixExpSource).preimage continuous_subtype_val
  open_target := by
    apply IsOpen.preimage continuous_subtype_val
    exact (matrixExpHomeomorph ι).isOpen_image_of_subset_source
      (isOpen_matrixExpSource) inter_subset_left
  continuousOn_toFun := continuous_exp.continuousOn
  continuousOn_invFun := (modelProjection ι).continuous.comp_continuousOn
    ((matrixExpHomeomorph ι).continuousOn_symm.comp continuous_subtype_val.continuousOn
      (fun _ h => image_matrixExpSource_subset_target h))
where
  matrixExpHomeomorph_apply (A : Mat[ι]) :
      matrixExpHomeomorph ι A = NormedSpace.exp A := rfl

  zero_mem_matrixExpHomeomorph_source :
      (0 : Mat[ι]) ∈ (matrixExpHomeomorph ι).source := by
    unfold matrixExpHomeomorph
    exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

  contDiff_matrix_exp :
      ContDiff ℝ ω (NormedSpace.exp : Mat[ι] → Mat[ι]) := by
    rw [contDiff_iff_contDiffAt]
    intro A
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt

  contDiffAt_matrixExpHomeomorph_symm_one :
      ContDiffAt ℝ ω ((matrixExpHomeomorph ι).symm : Mat[ι] → Mat[ι]) 1 := by
    have h := (contDiff_matrix_exp).contDiffAt.to_localInverse
      (f' := ContinuousLinearEquiv.refl ℝ (Mat[ι]))
      hasStrictFDerivAt_exp_zero.hasFDerivAt (by simp)
    simpa only [NormedSpace.exp_zero, ContDiffAt.localInverse,
      HasStrictFDerivAt.localInverse, matrixExpHomeomorph] using! h

  isOpen_matrixLogDomain :
      IsOpen (matrixLogDomain ι) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have h : ContDiffAt ℝ ω ((matrixExpHomeomorph ι).symm : Mat[ι] → Mat[ι]) y := hy
    obtain ⟨s, hs, hd⟩ := h.contDiffOn le_rfl (fun _ => rfl)
    obtain ⟨t, hts, ht, hyt⟩ := mem_nhds_iff.mp hs
    exact mem_of_superset (ht.mem_nhds hyt) fun z hz =>
      hd.contDiffAt (mem_of_superset (ht.mem_nhds hz) hts)

  isOpen_matrixExpSource :
      IsOpen (matrixExpSource ι) := by
    have htr : Continuous (fun A : Mat[ι] => A.trace) := continuous_id.matrix_trace
    have hc : Continuous (fun A : Mat[ι] => Aᴴ) := continuous_id.matrix_conjTranspose
    have h := ((matrixExpHomeomorph ι).isOpen_inter_preimage (isOpen_matrixLogDomain)).inter <|
      ((matrixExpHomeomorph ι).open_source.preimage hc).inter <|
      ((matrixExpHomeomorph ι).open_source.preimage continuous_neg).inter <|
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp htr))
        (continuous_const (y := Real.pi))
    simpa only [matrixExpSource, Function.comp_apply, inter_assoc, inter_left_comm, inter_comm]
      using h

  zero_mem_matrixExpSource :
      (0 : Mat[ι]) ∈ matrixExpSource ι := by
    simp [matrixExpSource, matrixExpHomeomorph_apply, zero_mem_matrixExpHomeomorph_source,
      matrixLogDomain, contDiffAt_matrixExpHomeomorph_symm_one, Real.pi_pos]

  /-- On the chosen local branch, the special unitary equations characterize
  traceless skew-Hermitian exponents. -/
  exp_mem_iff_of_mem_matrixExpSource
      {A : Mat[ι]} (hA : A ∈ matrixExpSource ι) :
      NormedSpace.exp A ∈ Matrix.specialUnitaryGroup ι ℂ ↔ A ∈ modelSubmodule ι :=
    set_option backward.isDefEq.respectTransparency false in by
      refine ⟨?_, exp_mem⟩
      intro h
      have hU := Matrix.mem_specialUnitaryGroup_iff.mp h
      have hmul := Matrix.mem_unitaryGroup_iff'.mp hU.1
      have hneg : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
        have hh := Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right
        rw [add_neg_cancel, NormedSpace.exp_zero] at hh
        exact hh.symm
      rw [mem_modelSubmodule_iff]
      constructor
      · have hs : Aᴴ ∈ (matrixExpHomeomorph ι).source := hA.2.1
        have hn : -A ∈ (matrixExpHomeomorph ι).source := hA.2.2.1
        apply (matrixExpHomeomorph ι).injOn hs hn
        calc
          matrixExpHomeomorph ι Aᴴ = NormedSpace.exp Aᴴ := matrixExpHomeomorph_apply _
          _ = star (NormedSpace.exp A) := Matrix.exp_conjTranspose A
          _ = star (NormedSpace.exp A) * (NormedSpace.exp A * NormedSpace.exp (-A)) := by
            rw [hneg, mul_one]
          _ = NormedSpace.exp (-A) := by rw [← mul_assoc, hmul, one_mul]
          _ = matrixExpHomeomorph ι (-A) := (matrixExpHomeomorph_apply _).symm
      · have hd : Complex.exp A.trace = 1 := by
          rw [Complex.exp_eq_exp_ℂ, ← Matrix.det_exp_of_fintype]
          exact hU.2
        have hb := abs_lt.mp (show |A.trace.im| < Real.pi from hA.2.2.2.1)
        calc
          A.trace = Complex.log (Complex.exp A.trace) := (Complex.log_exp hb.1 hb.2.le).symm
          _ = 0 := by rw [hd, Complex.log_one]

  modelProjection_subtype (A : modelSubmodule ι) :
      modelProjection ι A.val = A :=
    Submodule.projectionOnto_apply_left _ A

  coe_modelProjection_of_mem {A : Mat[ι]} (hA : A ∈ modelSubmodule ι) :
      (modelProjection ι A).val = A :=
    congrArg (fun B : modelSubmodule ι => B.val)
      (modelProjection_subtype ⟨A, hA⟩)

  image_matrixExpSource_subset_target :
      (matrixExpHomeomorph ι) '' matrixExpSource ι ⊆ (matrixExpHomeomorph ι).target := by
    rintro _ ⟨A, hA, rfl⟩
    exact (matrixExpHomeomorph ι).map_source hA.1

  image_matrixExpSource_subset_matrixLogDomain :
      (matrixExpHomeomorph ι) '' matrixExpSource ι ⊆ matrixLogDomain ι := by
    rintro _ ⟨A, hA, rfl⟩
    exact hA.2.2.2.2

  matrixLog_mem_of_mem_image {U : SU[ι]}
      (h : U.val ∈ (matrixExpHomeomorph ι) '' matrixExpSource ι) :
      (matrixExpHomeomorph ι).symm U.val ∈ matrixExpSource ι ∧
        (matrixExpHomeomorph ι).symm U.val ∈ modelSubmodule ι := by
    obtain ⟨A, hA, he⟩ := h
    have hU : NormedSpace.exp A ∈ Matrix.specialUnitaryGroup ι ℂ := by
      rw [← matrixExpHomeomorph_apply, he]
      exact U.2
    rw [← he, (matrixExpHomeomorph ι).left_inv hA.1]
    exact ⟨hA, (exp_mem_iff_of_mem_matrixExpSource hA).mp hU⟩

  matrixLogCoordinates_exp (A : modelSubmodule ι)
      (hA : A.val ∈ matrixExpSource ι) :
      localMatrixLogCoordinates ι (NormedSpace.exp A.val) = A := by
    rw [localMatrixLogCoordinates, ← matrixExpHomeomorph_apply,
      (matrixExpHomeomorph ι).left_inv hA.1]
    exact modelProjection_subtype A

  coe_matrixLogCoordinates_of_mem_image {U : SU[ι]}
      (hU : U.val ∈ (matrixExpHomeomorph ι) '' matrixExpSource ι) :
      (localMatrixLogCoordinates ι U.val).val = (matrixExpHomeomorph ι).symm U.val :=
    coe_modelProjection_of_mem (matrixLog_mem_of_mem_image hU).2

  matrixLogCoordinates_mem_source {U : SU[ι]}
      (hU : U.val ∈ (matrixExpHomeomorph ι) '' matrixExpSource ι) :
      (localMatrixLogCoordinates ι U.val).val ∈ matrixExpSource ι := by
    rw [coe_matrixLogCoordinates_of_mem_image hU]
    exact (matrixLog_mem_of_mem_image hU).1

  exp_matrixLogCoordinates {U : SU[ι]}
      (hU : U.val ∈ (matrixExpHomeomorph ι) '' matrixExpSource ι) :
      NormedSpace.exp (localMatrixLogCoordinates ι U.val).val = U.val := by
    rw [coe_matrixLogCoordinates_of_mem_image hU, ← matrixExpHomeomorph_apply]
    exact (matrixExpHomeomorph ι).right_inv (image_matrixExpSource_subset_target hU)

  contDiffAt_matrixLogCoordinates
      {A : Mat[ι]} (h : A ∈ matrixLogDomain ι) :
      ContDiffAt ℝ ω (localMatrixLogCoordinates ι) A :=
    (modelProjection ι).contDiff.contDiffAt.comp A h

/-!
## B. Inverse coordinates and basic properties
-/

/-- An ambient extension of the local logarithmic coordinates. On the target of
`expOpenPartialHomeomorph` it is the inverse chart. Its values outside that neighborhood
have no asserted logarithm interpretation. -/
def matrixLogCoordinates (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Mat[ι] → modelSubmodule ι :=
  localMatrixLogCoordinates ι

/-- Zero belongs to the domain of the exponential chart. -/
lemma zero_mem_expOpenPartialHomeomorph_source (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (0 : modelSubmodule ι) ∈ (expOpenPartialHomeomorph ι).source :=
  expOpenPartialHomeomorph.zero_mem_matrixExpSource ι

/-- The identity belongs to the target of the exponential chart, the domain of its inverse. -/
lemma one_mem_expOpenPartialHomeomorph_target (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (1 : SU[ι]) ∈ (expOpenPartialHomeomorph ι).target := by
  refine ⟨0, expOpenPartialHomeomorph.zero_mem_matrixExpSource ι, ?_⟩
  rw [expOpenPartialHomeomorph.matrixExpHomeomorph_apply (ι := ι), NormedSpace.exp_zero]
  rfl

/-- The forward map of the local exponential chart is the global matrix exponential. -/
@[simp] lemma expOpenPartialHomeomorph_apply (A : modelSubmodule ι) :
    expOpenPartialHomeomorph ι A = exp A := by
  unfold expOpenPartialHomeomorph
  rfl

/-- In the exponential chart, the underlying matrix is the matrix exponential. -/
lemma coe_expOpenPartialHomeomorph_apply (A : modelSubmodule ι) :
    (expOpenPartialHomeomorph ι A).val = NormedSpace.exp A.val := by
  rw [expOpenPartialHomeomorph_apply, coe_exp]

/-- The exponential chart sends zero to the identity. -/
lemma expOpenPartialHomeomorph_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    expOpenPartialHomeomorph ι 0 = 1 := by
  rw [expOpenPartialHomeomorph_apply, exp_zero]

/-- The local logarithm sends the identity to zero. -/
@[simp] lemma expOpenPartialHomeomorph_symm_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (expOpenPartialHomeomorph ι).symm 1 = 0 := by
  have h := (expOpenPartialHomeomorph ι).left_inv
    (zero_mem_expOpenPartialHomeomorph_source ι)
  simpa only [expOpenPartialHomeomorph_zero] using h

/-- The inverse chart is the ambient logarithmic coordinate map on the underlying matrix. -/
lemma expOpenPartialHomeomorph_symm_apply (U : SU[ι]) :
    (expOpenPartialHomeomorph ι).symm U = matrixLogCoordinates ι U.val := by
  unfold expOpenPartialHomeomorph
  rfl

/-- Ambient logarithmic coordinates are real analytic at each matrix in the chart target. -/
lemma contDiffAt_matrixLogCoordinates_of_mem_expOpenPartialHomeomorph_target {U : SU[ι]}
    (hU : U ∈ (expOpenPartialHomeomorph ι).target) :
    ContDiffAt ℝ ω (matrixLogCoordinates ι) U.val := by
  simpa only [matrixLogCoordinates] using
    expOpenPartialHomeomorph.contDiffAt_matrixLogCoordinates (ι := ι)
      (expOpenPartialHomeomorph.image_matrixExpSource_subset_matrixLogDomain (ι := ι) hU)

end Matrix.specialUnitaryGroup
