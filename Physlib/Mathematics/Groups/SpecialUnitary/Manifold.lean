/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Physlib.Mathematics.Groups.SpecialUnitary.ExponentialChart
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The special unitary group as a real analytic Lie group

An analytic atlas and group operations, with regularity criteria in matrix coordinates.

## i. Overview

Spacetime-dependent SU(n) gauge transformations can be differentiated through their matrix entries.
The analytic Lie group structure makes this matrix calculus compatible with differentiation on
the group: a transformation has the same regularity as its entries.

## ii. Key results

- `Matrix.specialUnitaryGroup.instIsManifold`: the real analytic manifold structure.
- `Matrix.specialUnitaryGroup.instLieGroup`: analytic multiplication and inversion.
- `Matrix.specialUnitaryGroup.chartAt_symm_apply`: inverse charts are translated exponentials.
- `Matrix.specialUnitaryGroup.contMDiffWithinAt_iff_coe`: regularity through matrix inclusion.
- `Matrix.specialUnitaryGroup.contMDiffWithinAt_iff_entries`: regularity through matrix entries.
- `Matrix.specialUnitaryGroup.contMDiff_exp`: the analytic group-valued exponential.
- `Matrix.specialUnitaryGroup.contMDiffOn_expOpenPartialHomeomorph_symm`: analytic local
  inverse coordinates on the chart target.

## iii. Table of contents

- A. The model spaces
- B. The analytic atlas
- C. Regularity in matrix coordinates
- D. The smooth group operations

## iv. References

* None.
-/

public section

open Set Filter NormedSpace
open scoped Matrix Topology ContDiff Manifold

noncomputable section

namespace Matrix.specialUnitaryGroup

local notation "Mat[" ι "]" => Matrix ι ι ℂ
local notation "SU[" ι "]" => Matrix.specialUnitaryGroup ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator

/-!
## A. The model spaces

Coordinates are traceless skew-Hermitian generators `X`. In the Hermitian convention, `X = i H`
with `H` traceless and Hermitian. The ambient model contains all complex matrices, so regularity
can also be expressed through matrix entries.
-/

/-- The coordinate subspace has a countable basis of open sets. -/
instance instSecondCountableTopologyModel (ι : Type*) [Fintype ι] :
    SecondCountableTopology (modelSubmodule ι) :=
  @secondCountable_of_proper (modelSubmodule ι) _ (FiniteDimensional.proper ℝ _)

/-- The finite-dimensional real coordinate subspace is locally compact. -/
instance instLocallyCompactSpaceModel (ι : Type*) [Fintype ι] :
    LocallyCompactSpace (modelSubmodule ι) :=
  @locallyCompact_of_proper (modelSubmodule ι) _ (FiniteDimensional.proper ℝ _)

/-- The special unitary group has a countable basis in its usual matrix topology. -/
instance instSecondCountableTopology (ι : Type*) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (SU[ι]) := by
  have : SecondCountableTopology (Mat[ι]) :=
    @secondCountable_of_proper (Mat[ι]) _ (FiniteDimensional.proper ℝ _)
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- The real coordinate model of traceless skew-Hermitian generators. -/
abbrev modelWithCorners (ι : Type*) [Fintype ι] :
    ModelWithCorners ℝ (modelSubmodule ι) (modelSubmodule ι) :=
  𝓘(ℝ, modelSubmodule ι)

/-- The real ambient matrix model with its usual topology and the operator norm. -/
abbrev ambientModelWithCorners (ι : Type*) [Fintype ι] :
    ModelWithCorners ℝ (Mat[ι]) (Mat[ι]) :=
  𝓘(ℝ, Mat[ι])

/-- The matrix-valued exponential is analytic on the real model space. -/
private lemma contDiff_exp_model (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ω (fun A : modelSubmodule ι => NormedSpace.exp (A : Mat[ι])) := by
  have h : AnalyticOnNhd ℝ (NormedSpace.exp : Mat[ι] → Mat[ι]) univ :=
    fun A _ => NormedSpace.exp_analytic A
  exact h.contDiff.comp (modelSubmodule ι).subtypeL.contDiff

/-!
## B. The analytic atlas

For `U` in SU(n) near a group element `g`, the chart assigns the generator `X` in `U = g exp X`,
with `X` in the chosen neighborhood of zero. These coordinates cover the group, and their analytic
changes of coordinates let us differentiate across chart overlaps.
-/

/-- The chart at a group element obtained by translating the chart at the identity. -/
private def translatedChart (g : SU[ι]) : OpenPartialHomeomorph (SU[ι]) (modelSubmodule ι) :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans (expOpenPartialHomeomorph ι).symm

private lemma translatedChart_apply (g U : SU[ι]) :
    translatedChart g U = matrixLogCoordinates ι (g⁻¹ * U).val :=
  expOpenPartialHomeomorph_symm_apply (g⁻¹ * U)

private lemma translatedChart_symm_apply (g : SU[ι]) (A : modelSubmodule ι) :
    (translatedChart g).symm A = g * expOpenPartialHomeomorph ι A := by
  simp [translatedChart, Homeomorph.mulLeft_symm, mfld_simps]

private lemma mem_translatedChart_source (g : SU[ι]) : g ∈ (translatedChart g).source := by
  simpa [translatedChart, mfld_simps] using one_mem_expOpenPartialHomeomorph_target ι

private lemma contDiffAt_matrixLogCoordinates_of_mem_translatedChart_source {g U : SU[ι]}
    (hU : U ∈ (translatedChart g).source) :
    ContDiffAt ℝ ω (matrixLogCoordinates ι) (g⁻¹ * U).val :=
  contDiffAt_matrixLogCoordinates_of_mem_expOpenPartialHomeomorph_target hU.2

/-- The special unitary atlas obtained by translating the exponential chart. -/
@[no_expose] instance instChartedSpace (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ChartedSpace (modelSubmodule ι) (SU[ι]) where
  atlas := range translatedChart
  chartAt := translatedChart
  mem_chart_source := mem_translatedChart_source
  chart_mem_atlas := fun U => mem_range_self U

/-- The special unitary group is locally compact in its usual matrix topology. -/
instance instLocallyCompactSpace (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LocallyCompactSpace (SU[ι]) :=
  ChartedSpace.locallyCompactSpace (modelSubmodule ι) (SU[ι])

/-- Inverse chart coordinates are matrix exponentials followed by left translation. -/
lemma chartAt_symm_apply (g : SU[ι]) (A : modelSubmodule ι) :
    (chartAt (modelSubmodule ι) g).symm A = g * expOpenPartialHomeomorph ι A := by
  exact translatedChart_symm_apply g A

/-- Chart coordinates are the chosen local logarithmic coordinates after left translation. -/
lemma chartAt_apply (g U : SU[ι]) :
    chartAt (modelSubmodule ι) g U = matrixLogCoordinates ι (g⁻¹ * U).val :=
  translatedChart_apply g U

private lemma contDiffOn_translatedChart_symm_trans (g k : SU[ι]) :
    ContDiffOn ℝ ω ((translatedChart g).symm.trans (translatedChart k))
      ((translatedChart g).symm.trans (translatedChart k)).source := by
  intro A hA
  have hh : (translatedChart g).symm A ∈ (translatedChart k).source := hA.2
  have hl := contDiffAt_matrixLogCoordinates_of_mem_translatedChart_source hh
  simp only [translatedChart_symm_apply, Submonoid.coe_mul,
    coe_expOpenPartialHomeomorph_apply] at hl
  have hP : ContDiff ℝ ω
      (fun B : modelSubmodule ι => (k⁻¹).val * (g.val * NormedSpace.exp B.val)) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_exp_model ι))
  change ContDiffWithinAt ℝ ω (fun B => translatedChart k ((translatedChart g).symm B)) _ A
  simp only [translatedChart_symm_apply, translatedChart_apply, Submonoid.coe_mul,
    coe_expOpenPartialHomeomorph_apply]
  exact (hl.comp A hP.contDiffAt).contDiffWithinAt

/-- The translated exponential charts form a real analytic atlas. -/
instance instIsManifold (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsManifold (modelWithCorners ι) ω (SU[ι]) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨g, rfl⟩ ⟨h, rfl⟩
  change ContDiffOn ℝ ω ((translatedChart g).symm.trans (translatedChart h))
    (((translatedChart g).symm.trans (translatedChart h)).source ∩
      range (id : modelSubmodule ι → modelSubmodule ι))
  rw [range_id, inter_univ]
  exact contDiffOn_translatedChart_symm_trans g h

/-!
## C. Regularity in matrix coordinates

A family `g(x)` of special unitary matrices has a given regularity exactly when each complex entry
`g(x)_{ij}` does. The criteria apply at points and on subsets, allowing calculations restricted to
a physical region without changing the source or the regularity order.
-/

private lemma contMDiff_coe_analytic (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ContMDiff (modelWithCorners ι) (ambientModelWithCorners ι) ω
      (Subtype.val : SU[ι] → Mat[ι]) := by
  intro g
  rw [contMDiffAt_iff_source]
  apply ContDiffWithinAt.contMDiffWithinAt
  change ContDiffWithinAt ℝ ω (fun A : modelSubmodule ι => ((translatedChart g).symm A).val) _ _
  simp only [translatedChart_symm_apply, Submonoid.coe_mul,
    coe_expOpenPartialHomeomorph_apply]
  exact (contDiff_const.mul (contDiff_exp_model ι)).contDiffWithinAt

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {r : ℕ∞ω}

private lemma contMDiffWithinAt_of_coe {f : M → SU[ι]} {s : Set M} {x : M}
    (hf : ContMDiffWithinAt I (ambientModelWithCorners ι) r (fun y => (f y).val) s x) :
    ContMDiffWithinAt I (modelWithCorners ι) r f s x := by
  rw [contMDiffWithinAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hf.continuousWithinAt, ?_⟩
  have hx := contDiffAt_matrixLogCoordinates_of_mem_translatedChart_source
    (mem_translatedChart_source (f x))
  have hc : ContDiff ℝ ω (fun A : Mat[ι] => ((f x)⁻¹).val * A) :=
    contDiff_const.mul contDiff_id
  change ContMDiffWithinAt I (modelWithCorners ι) r (fun y => translatedChart (f x) (f y)) s x
  simp only [translatedChart_apply]
  exact (hx.of_le (show r ≤ ω from le_top)).comp_contMDiffWithinAt
    (f := fun y : M => ((f x)⁻¹).val * (f y).val) (x := x)
    ((hc.of_le (show r ≤ ω from le_top)).comp_contMDiffWithinAt hf)

/-- The inclusion of the special unitary group into complex matrices is `C^r`. -/
lemma contMDiff_coe (ι : Type*) [Fintype ι] [DecidableEq ι] {r : ℕ∞ω} :
    ContMDiff (modelWithCorners ι) (ambientModelWithCorners ι) r (Subtype.val : SU[ι] → Mat[ι]) :=
  (contMDiff_coe_analytic ι).of_le le_top

/-- Within a set at a point, a special unitary family has the same regularity as its
matrix-valued map. -/
lemma contMDiffWithinAt_iff_coe {f : M → SU[ι]} {s : Set M} {x : M} :
    ContMDiffWithinAt I (modelWithCorners ι) r f s x ↔
      ContMDiffWithinAt I (ambientModelWithCorners ι) r (fun y => (f y).val) s x :=
  ⟨fun h => (contMDiff_coe ι).contMDiffAt.comp_contMDiffWithinAt x h,
    contMDiffWithinAt_of_coe⟩

/-- Regularity at a point is equivalent to regularity of the underlying matrix-valued map. -/
lemma contMDiffAt_iff_coe {f : M → SU[ι]} {x : M} :
    ContMDiffAt I (modelWithCorners ι) r f x ↔
      ContMDiffAt I (ambientModelWithCorners ι) r (fun y => (f y).val) x :=
  contMDiffWithinAt_iff_coe

/-- A map into the special unitary group is `C^r` on a set exactly when its matrix inclusion is. -/
lemma contMDiffOn_iff_coe {f : M → SU[ι]} {s : Set M} :
    ContMDiffOn I (modelWithCorners ι) r f s ↔
      ContMDiffOn I (ambientModelWithCorners ι) r (fun y => (f y).val) s :=
  ⟨fun h x hx => contMDiffWithinAt_iff_coe.mp (h x hx),
    fun h x hx => contMDiffWithinAt_iff_coe.mpr (h x hx)⟩

/-- A map into the special unitary group is `C^r` exactly when its matrix inclusion is. -/
lemma contMDiff_iff_coe {f : M → SU[ι]} :
    ContMDiff I (modelWithCorners ι) r f ↔
      ContMDiff I (ambientModelWithCorners ι) r (fun y => (f y).val) := by
  rw [← contMDiffOn_univ, ← contMDiffOn_univ, contMDiffOn_iff_coe]

/-- The global matrix exponential into the special unitary group is real analytic. -/
lemma contMDiff_exp :
    ContMDiff (modelWithCorners ι) (modelWithCorners ι) ω (exp (ι := ι)) := by
  apply contMDiff_iff_coe.mpr
  simp only [coe_exp]
  exact (contDiff_exp_model ι).contMDiff

/-- The local generator coordinates are real analytic on the exponential chart target. -/
lemma contMDiffOn_expOpenPartialHomeomorph_symm :
    ContMDiffOn (modelWithCorners ι) (modelWithCorners ι) ω
      (expOpenPartialHomeomorph ι).symm (expOpenPartialHomeomorph ι).target := by
  have hleft : Homeomorph.mulLeft (1 : SU[ι]) = Homeomorph.refl _ :=
    Homeomorph.ext fun U => one_mul U
  have hchart : chartAt (modelSubmodule ι) (1 : SU[ι]) =
      (expOpenPartialHomeomorph ι).symm := by
    change (Homeomorph.mulLeft (1 : SU[ι])⁻¹).toOpenPartialHomeomorph.trans _ = _
    rw [inv_one, hleft, Homeomorph.refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.refl_trans]
  simpa only [hchart, OpenPartialHomeomorph.symm_source] using
    (contMDiffOn_chart (I := modelWithCorners ι) (n := ω) (x := (1 : SU[ι])))

/-- Regularity within a set is equivalent to regularity of each complex matrix entry. -/
lemma contMDiffWithinAt_iff_entries {f : M → SU[ι]} {s : Set M} {x : M} :
    ContMDiffWithinAt I (modelWithCorners ι) r f s x ↔
      ∀ i j, ContMDiffWithinAt I 𝓘(ℝ, ℂ) r (fun y => (f y).val i j) s x := by
  let e : (ι → ι → ℂ) ≃L[ℝ] Mat[ι] := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  rw [contMDiffWithinAt_iff_coe]
  constructor
  · intro h
    have h' := e.symm.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x h
    exact fun i j =>
      contMDiffWithinAt_pi_module_iff.mp (contMDiffWithinAt_pi_module_iff.mp h' i) j
  · intro h
    have h' : ContMDiffWithinAt I 𝓘(ℝ, ι → ι → ℂ) r (fun y i j => (f y).val i j) s x :=
      contMDiffWithinAt_pi_module_iff.mpr fun i => contMDiffWithinAt_pi_module_iff.mpr (h i)
    exact e.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x h'

/-- Regularity at a point is equivalent to regularity of each complex matrix entry. -/
lemma contMDiffAt_iff_entries {f : M → SU[ι]} {x : M} :
    ContMDiffAt I (modelWithCorners ι) r f x ↔
      ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) r (fun y => (f y).val i j) x :=
  contMDiffWithinAt_iff_entries

/-- Regularity on a set is equivalent to regularity of each complex matrix entry. -/
lemma contMDiffOn_iff_entries {f : M → SU[ι]} {s : Set M} :
    ContMDiffOn I (modelWithCorners ι) r f s ↔
      ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) r (fun x => (f x).val i j) s :=
  ⟨fun h i j x hx => contMDiffWithinAt_iff_entries.mp (h x hx) i j,
    fun h x hx => contMDiffWithinAt_iff_entries.mpr (fun i j => h i j x hx)⟩

/-- Global regularity is equivalent to regularity of each complex matrix entry. -/
lemma contMDiff_iff_entries {f : M → SU[ι]} :
    ContMDiff I (modelWithCorners ι) r f ↔
      ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) r (fun x => (f x).val i j) := by
  simpa only [contMDiffOn_univ] using
    (contMDiffOn_iff_entries (I := I) (r := r) (f := f) (s := univ))

end

/-!
## D. The smooth group operations

Products and inverses of smoothly varying gauge transformations must again vary smoothly.
Matrix multiplication and conjugate transpose give these operations on SU(n); the matrix
regularity criterion proves their real analyticity.
-/

/-- Matrix multiplication and inversion are real analytic on the special unitary group. -/
instance instLieGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LieGroup (modelWithCorners ι) ω (SU[ι]) where
  contMDiff_mul := by
    intro p
    apply contMDiffWithinAt_of_coe
    exact (contDiff_mul.comp_contMDiff
      (((contMDiff_coe ι).comp contMDiff_fst).prodMk_space
        ((contMDiff_coe ι).comp contMDiff_snd))).contMDiffAt
  contMDiff_inv := by
    intro U
    apply contMDiffWithinAt_of_coe
    change ContMDiffAt (modelWithCorners ι) (ambientModelWithCorners ι) ω
      (fun V : SU[ι] => V.valᴴ) U
    exact ((starL' ℝ : Mat[ι] ≃L[ℝ] Mat[ι]).contDiff.comp_contMDiff
      (contMDiff_coe ι)).contMDiffAt

end Matrix.specialUnitaryGroup
