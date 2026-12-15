/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Physlib.Mathematics.ForMathlib.Geometry.Manifold.Sphere
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Geometry of the complex unitary group

The real analytic Lie group structure on unitary complex scalars.

## i. Overview

The unitary complex scalars describe phases in `U(1)`. They are identified
with the unit circle without changing their complex coordinate or their group
operations. Transporting the circle atlas lets one check the regularity of a
phase through its usual complex value.

## ii. Key results

* `Unitary.complexToCircle`: the canonical homeomorphism with the circle.
* `Unitary.instLieGroupComplex`: the real analytic Lie group structure.
* `Unitary.contMDiffOn_iff_coe_complex`: the complex coordinate detects regularity.

## iii. Table of contents

- A. The circle atlas
- B. The Lie group and its complex coordinate

## iv. References

* None.
-/

public section

open Set
open scoped Topology ContDiff Manifold RealInnerProductSpace InnerProductSpace

noncomputable section

namespace Unitary

open ComplexConjugate

/-!
## A. The circle atlas
-/

/-- A complex scalar is unitary exactly when it lies on the unit circle. -/
lemma mem_unitary_iff_mem_sphere (z : ℂ) :
    z ∈ unitary ℂ ↔ z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · exact CStarRing.norm_of_mem_unitary
  · intro h
    rw [Unitary.mem_iff_self_mul_star, Complex.star_def, Complex.mul_conj']
    simp [h]

/-- The unitary complex scalars and the unit circle have the same complex coordinates. -/
def complexToCircle : unitary ℂ ≃ₜ Circle :=
  Homeomorph.setCongr (Set.ext mem_unitary_iff_mem_sphere)

/-- The circle identification leaves the complex coordinate unchanged. -/
@[simp] lemma coe_complexToCircle (u : unitary ℂ) :
    (complexToCircle u : ℂ) = (u : ℂ) := by
  unfold complexToCircle
  rfl

/-- The identification of unitary complex scalars with the circle preserves multiplication. -/
lemma complexToCircle_mul (u v : unitary ℂ) :
    complexToCircle (u * v) = complexToCircle u * complexToCircle v := Subtype.ext rfl

/-- The identification of unitary complex scalars with the circle preserves inversion. -/
lemma complexToCircle_inv (u : unitary ℂ) :
    complexToCircle u⁻¹ = (complexToCircle u)⁻¹ := by
  apply Subtype.ext
  exact (Circle.coe_inv_eq_conj (complexToCircle u)).symm

/-- Unitary complex scalars are locally compact in their usual topology. -/
instance instLocallyCompactSpaceComplex : LocallyCompactSpace (unitary ℂ) :=
  complexToCircle.isClosedEmbedding.locallyCompactSpace

local notation "R1" => EuclideanSpace ℝ (Fin 1)

/-- The pullback of a chart of the circle along the canonical homeomorphism. -/
private def complexCircleChart (e : OpenPartialHomeomorph Circle R1) :
    OpenPartialHomeomorph (unitary ℂ) R1 := complexToCircle.transOpenPartialHomeomorph e

/-- The circle atlas on unitary complex scalars. -/
@[no_expose] instance instChartedSpaceComplex : ChartedSpace R1 (unitary ℂ) where
  atlas := complexCircleChart '' atlas R1 Circle
  chartAt u := complexCircleChart (chartAt R1 (complexToCircle u))
  mem_chart_source u := mem_chart_source R1 (complexToCircle u)
  chart_mem_atlas u := mem_image_of_mem complexCircleChart (chart_mem_atlas R1 (complexToCircle u))

/-- Unitary complex scalars form a real analytic manifold. -/
instance instIsManifoldComplex : IsManifold (𝓡 1) ω (unitary ℂ) where
  compatible := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    simp only [complexCircleChart, Homeomorph.transOpenPartialHomeomorph_symm_trans]
    exact StructureGroupoid.compatible _ ha hb

private lemma contDiffAt_comp_symm (e : OpenPartialHomeomorph Circle R1) {c : Circle}
    (hc : c ∈ e.source) : ContDiffAt ℝ ω (fun y => e (e.symm y)) (e c) := by
  exact contDiff_id.contDiffAt.congr_of_eventuallyEq (e.eventually_right_inverse' hc)

/-- The identification with the circle is real analytic. -/
lemma contMDiff_complexToCircle : ContMDiff (𝓡 1) (𝓡 1) ω complexToCircle := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨complexToCircle.continuous.continuousAt, ?_⟩
  let e : OpenPartialHomeomorph Circle R1 := chartAt R1 (complexToCircle u)
  change ContDiffWithinAt ℝ ω (fun y => e (complexToCircle (complexToCircle.symm (e.symm y)))) _
    (e (complexToCircle u))
  simp only [Homeomorph.apply_symm_apply]
  exact (contDiffAt_comp_symm e (mem_chart_source R1 (complexToCircle u))).contDiffWithinAt

/-- The inverse identification with the circle is real analytic. -/
lemma contMDiff_complexToCircle_symm : ContMDiff (𝓡 1) (𝓡 1) ω complexToCircle.symm := by
  intro c
  rw [contMDiffAt_iff]
  refine ⟨complexToCircle.symm.continuous.continuousAt, ?_⟩
  let e : OpenPartialHomeomorph Circle R1 := chartAt R1 c
  change ContDiffWithinAt ℝ ω (fun y => (chartAt R1 (complexToCircle (complexToCircle.symm c)))
    (complexToCircle (complexToCircle.symm (e.symm y)))) _ (e c)
  simp only [Homeomorph.apply_symm_apply]
  exact (contDiffAt_comp_symm e (mem_chart_source R1 c)).contDiffWithinAt

/-!
## B. The Lie group and its complex coordinate
-/

/-- Multiplication and inversion of unitary complex scalars are real analytic. -/
instance instLieGroupComplex : LieGroup (𝓡 1) ω (unitary ℂ) where
  contMDiff_mul := by
    have h : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ω
        (fun p : unitary ℂ × unitary ℂ => complexToCircle p.1 * complexToCircle p.2) :=
      (contMDiff_complexToCircle.comp contMDiff_fst).mul
        (contMDiff_complexToCircle.comp contMDiff_snd)
    simpa only [Function.comp_def, ← complexToCircle_mul, Homeomorph.symm_apply_apply] using
      (contMDiff_complexToCircle_symm.comp h)
  contMDiff_inv := by
    simpa only [Function.comp_def, ← complexToCircle_inv, Homeomorph.symm_apply_apply] using
      (contMDiff_complexToCircle_symm.comp contMDiff_complexToCircle.inv)

attribute [local instance] finrank_real_complex_fact'

/-- The inclusion of unitary complex scalars into the complex plane is `C^r`. -/
lemma contMDiff_coe_complex {r : ℕ∞ω} :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) r ((↑) : unitary ℂ → ℂ) := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) r (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  exact h.comp (contMDiff_complexToCircle.of_le le_top)

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {r : ℕ∞ω}

/-- A unitary scalar valued map is `C^r` on a set exactly when its complex coordinate is. -/
lemma contMDiffOn_iff_coe_complex {f : M → unitary ℂ} {s : Set M} :
    ContMDiffOn I (𝓡 1) r f s ↔ ContMDiffOn I 𝓘(ℝ, ℂ) r (fun x => (f x : ℂ)) s := by
  constructor
  · intro h
    exact contMDiff_coe_complex.comp_contMDiffOn h
  · intro h
    have hc : ContMDiffOn I (𝓡 1) r (fun x => complexToCircle (f x)) s :=
      contMDiffOn_sphere_iff_coe.mpr h
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      (contMDiff_complexToCircle_symm.of_le (show r ≤ ω from le_top)).comp_contMDiffOn hc

/-- A unitary scalar valued map is `C^r` exactly when its complex coordinate is. -/
lemma contMDiff_iff_coe_complex {f : M → unitary ℂ} :
    ContMDiff I (𝓡 1) r f ↔ ContMDiff I 𝓘(ℝ, ℂ) r (fun x => (f x : ℂ)) := by
  rw [← contMDiffOn_univ, ← contMDiffOn_univ, contMDiffOn_iff_coe_complex]

end

end Unitary
