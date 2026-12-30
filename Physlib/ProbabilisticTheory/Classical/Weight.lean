/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Density
public import Physlib.ProbabilisticTheory.Classical.CompletelyPositive
public import Physlib.ProbabilisticTheory.Classical.Reversible

/-!
# Densities of classical systems

Liouville's theorem for the density of a classical system.

## i. Overview

A measure `λ` such as the volume of a phase space gives the weight `f ↦ ∫ f dλ`. It can be infinite.
A density `h` gives the averages `∫ h f dλ`.

Let every configuration `x` move to `φ x`. If `φ` preserves the volume, then the density `h` evolves
to `h ∘ φ⁻¹`. The density is carried along with the configurations. This is Liouville's theorem.

## ii. Key results

- `ProbabilisticTheory.Classical.ofMeasure` : the weight `f ↦ ∫ f dλ` of a measure.
- `ProbabilisticTheory.Classical.withDensity_ofMeasure` : a density `h` gives the averages
  `∫ h f dλ`.
- `ProbabilisticTheory.Classical.liouville` : a volume-preserving change of the configuration
  evolves the density `h` to `h ∘ φ⁻¹`.

## iii. Table of contents

- A. The weight of a measure
- B. Liouville's theorem

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Classical

open MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## A. The weight of a measure -/

/-- The weight `f ↦ ∫ f dμ` of a measure `μ`. -/
noncomputable def ofMeasure (μ : Measure X) : Weight (measurable X) where
  toFun f := ∫⁻ x, ENNReal.ofReal (f.1 x) ∂μ
  map_add' f g := by
    rw [← lintegral_add_left (measurable_coe _).ennreal_ofReal]
    exact lintegral_congr fun x ↦ ENNReal.ofReal_add (le_def.mp f.2 x) (le_def.mp g.2 x)
  map_smul' c f := by
    rw [RingHom.id_apply, ENNReal.smul_def, smul_eq_mul,
      ← lintegral_const_mul _ (measurable_coe _).ennreal_ofReal]
    simp [ENNReal.ofReal_mul]

lemma ofMeasure_apply (μ : Measure X) (f : PosCone (measurable X)) :
    ofMeasure μ f = ∫⁻ x, ENNReal.ofReal (f.1 x) ∂μ := rfl

/-- When every configuration `y` moves to `φ y`, a measure moves to its image under `φ`. -/
lemma ofMeasure_comap_koopman (φ : Y → X) (hφ : Measurable φ) (μ : Measure Y) :
    (ofMeasure μ).comap (koopman φ hφ) = ofMeasure (μ.map φ) :=
  Weight.ext fun f ↦ (lintegral_map (measurable_coe f.1).ennreal_ofReal hφ).symm

/-- A density `h` gives the averages `∫ h f dμ`. -/
lemma withDensity_ofMeasure (μ : Measure X) (h : PosCone (measurable X)) :
    (ofMeasure μ).withDensity (toSelfAdjoint h.1).1 =
      ofMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h.1 x)) := by
  refine Weight.ext fun (f : PosCone (measurable X)) ↦ ?_
  have hf : 0 ≤ h.1 * f.1 := le_def.mpr fun x ↦ by
    simpa using mul_nonneg (le_def.mp h.2 x) (le_def.mp f.2 x)
  have H : CFC.sqrt (toSelfAdjoint h.1).1 * (toSelfAdjoint f.1).1 * CFC.sqrt (toSelfAdjoint h.1).1 =
      (toSelfAdjoint (h.1 * f.1)).1 := by
    rw [mul_right_comm, CFC.sqrt_mul_sqrt_self _ h.2]
    rfl
  refine (Weight.withDensity_apply _ f).trans ((Weight.congr_coe (B := ⟨h.1 * f.1, hf⟩) H).trans ?_)
  refine Eq.trans (lintegral_congr fun x ↦ ?_) (lintegral_withDensity_eq_lintegral_mul μ
    (measurable_coe h.1).ennreal_ofReal (measurable_coe f.1).ennreal_ofReal).symm
  exact (congrArg ENNReal.ofReal (mul_apply h.1 f.1 x)).trans
    (ENNReal.ofReal_mul (le_def.mp h.2 x))

/-! ## B. Liouville's theorem -/

/-- If the change `φ` of the configuration preserves the measure `μ`, it evolves the density `h` to
`h ∘ φ⁻¹`. -/
lemma liouville {μ : Measure X} (φ : X ≃ᵐ X) (hφ : MeasurePreserving φ μ μ)
    (h : PosCone (measurable X)) :
    ((ofMeasure μ).withDensity (toSelfAdjoint h.1).1).comap (ofMeasurableEquiv φ).toChannel =
      (ofMeasure μ).withDensity (toSelfAdjoint (ofMeasurableEquiv φ.symm h.1)).1 := by
  have hw : (ofMeasure μ).comap (ofMeasurableEquiv φ).toChannel = ofMeasure μ :=
    (ofMeasure_comap_koopman φ φ.measurable μ).trans (congrArg ofMeasure hφ.map_eq)
  exact Weight.withDensity_comap (𝒜 := lp.measurableSubalgebra X) (w := ofMeasure μ)
    (α := ofMeasurableEquiv φ) (isCompletelyPositive_of_source _)
    (isCompletelyPositive_of_source _) hw h

end ProbabilisticTheory.Classical
