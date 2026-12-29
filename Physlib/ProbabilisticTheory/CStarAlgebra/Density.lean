/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Algebra.Order.Star.Conjugate
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Physlib.ProbabilisticTheory.CStarAlgebra.Reversible
public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.ProbabilisticTheory.Weight.Channel

/-!
# Densities

A reversible channel evolves a density by its inverse.

## i. Overview

A density operator `ρ` gives the expectation values `tr (ρ A)`. A probability density `h` on a phase
space gives the averages `∫ h f dλ`. Both are a positive observable `h` together with a weight `w`,
which is the trace or the volume. The expectation values are `w (√h A √h)`.

Suppose that a reversible channel `α` preserves the weight. The evolution of the state is then the
evolution `h ↦ α⁻¹ h` of its density. This is Liouville's theorem for a classical system and
`ρ ↦ U ρ U⋆` for a quantum system.

A weight is tracial if `w (x⋆ x) = w (x x⋆)`. Every unitary preserves such a weight.

## ii. Key results

- `Weight.withDensity` : the weight `A ↦ w (√h A √h)` with the density `h`.
- `Weight.withDensity_comap` : a reversible channel `α` that preserves `w` evolves the density `h`
  to `α⁻¹ h`.
- `Weight.IsTracial.withDensity_comap_ofUnitary` : a unitary `U` evolves the density `h` to
  `U h U⋆`.

## iii. Table of contents

- A. Weights with a density
- B. The evolution of a density
- C. Tracial weights

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory Channel

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-- A positive operator as an element of the positive cone. -/
abbrev ProbabilisticTheory.PosCone.ofNonneg {a : 𝒜} (ha : 0 ≤ a) : PosCone (ofCStarAlgebra 𝒜) :=
  ⟨⟨a, ha.isSelfAdjoint⟩, ha⟩

lemma CFC.star_sqrt (a : 𝒜) : star (CFC.sqrt a) = CFC.sqrt a :=
  (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq

lemma CFC.sqrt_mul_sqrt_mul {a : 𝒜} (ha : 0 ≤ a) (x : 𝒜) :
    CFC.sqrt a * (CFC.sqrt a * x) = a * x := by
  rw [← mul_assoc, CFC.sqrt_mul_sqrt_self a ha]

namespace Weight

variable {w : Weight (ofCStarAlgebra 𝒜)}

/-- The value of a weight only depends on the operator. -/
lemma congr_coe {A B : PosCone (ofCStarAlgebra 𝒜)} (h : (A.1 : 𝒜) = B.1) : w A = w B :=
  congrArg w (Subtype.ext (Subtype.ext h))

/-! ## A. Weights with a density -/

/-- The weight `A ↦ w (√h A √h)` with the density `h`. -/
noncomputable def withDensity (w : Weight (ofCStarAlgebra 𝒜)) (h : 𝒜) :
    Weight (ofCStarAlgebra 𝒜) :=
  w.comp (restrict (StarOrderedRing.conjPositiveLinearMap ℂ (CFC.sqrt h)))

lemma withDensity_apply (h : 𝒜) (A : PosCone (ofCStarAlgebra 𝒜)) : w.withDensity h A =
    w (PosCone.ofNonneg ((CFC.sqrt_nonneg h).isSelfAdjoint.conjugate_nonneg A.2)) :=
  congrArg w (Subtype.ext (Subtype.ext (congrArg (CFC.sqrt h * (A.1 : 𝒜) * ·)
    (CFC.sqrt_nonneg h).isSelfAdjoint.star_eq)))

/-! ## B. The evolution of a density -/

/-- A reversible channel `α` that preserves the weight `w` evolves the density `h` to `α⁻¹ h`. -/
lemma withDensity_comap {α : Reversible (ofCStarAlgebra 𝒜) (ofCStarAlgebra 𝒜)}
    (hα : α.toChannel.IsCompletelyPositive) (hα' : α.symm.toChannel.IsCompletelyPositive)
    (hw : w.comap α.toChannel = w) (h : PosCone (ofCStarAlgebra 𝒜)) :
    (w.withDensity h.1).comap α.toChannel = w.withDensity (α.symm h.1 : 𝒜) := by
  obtain ⟨E, rfl⟩ : ∃ E : 𝒜 ≃⋆ₐ[ℂ] 𝒜, reversibleOfStarAlgEquiv E = α :=
    ⟨_, congrArg Subtype.val (completelyPositiveReversibleEquiv.symm_apply_apply ⟨α, hα, hα'⟩)⟩
  have hs : CFC.sqrt (h.1 : 𝒜) = E (CFC.sqrt (E.symm h.1)) :=
    CFC.sqrt_unique (by rw [← map_mul, CFC.sqrt_mul_sqrt_self _ (map_nonneg E.symm h.2),
      E.apply_symm_apply]) (map_nonneg E (CFC.sqrt_nonneg _))
  conv_rhs => rw [← hw]
  refine Weight.ext fun A ↦ congrArg w (Subtype.ext (Subtype.ext ?_))
  change CFC.sqrt (h.1 : 𝒜) * E A.1 * star (CFC.sqrt (h.1 : 𝒜)) =
    E (CFC.sqrt (E.symm h.1) * A.1 * star (CFC.sqrt (E.symm h.1)))
  simp [hs, map_star]

/-! ## C. Tracial weights -/

/-- A weight is tracial if `w (x⋆ x) = w (x x⋆)`. -/
def IsTracial (w : Weight (ofCStarAlgebra 𝒜)) : Prop := ∀ x : 𝒜,
  w (PosCone.ofNonneg (star_mul_self_nonneg x)) = w (PosCone.ofNonneg (mul_star_self_nonneg x))

/-- A state is tracial exactly when its weight is tracial. -/
lemma isTracial_toWeight_iff {ω : (ofCStarAlgebra 𝒜).State} :
    ω.toWeight.IsTracial ↔ State.IsTracial ω :=
  forall_congr' fun x ↦ ENNReal.ofReal_eq_ofReal_iff
    (map_nonneg ω (PosCone.ofNonneg (star_mul_self_nonneg x)).2)
    (map_nonneg ω (PosCone.ofNonneg (mul_star_self_nonneg x)).2)

/-- A tracial weight agrees on `A = x⋆ x` and `B = x x⋆`. -/
lemma IsTracial.apply_eq (hw : w.IsTracial) (x : 𝒜) {A B : PosCone (ofCStarAlgebra 𝒜)}
    (hA : star x * x = A.1) (hB : x * star x = B.1) : w A = w B :=
  (congr_coe hA.symm).trans ((hw x).trans (congr_coe hB))

/-- For a tracial weight the density and the observable can be exchanged,
`w (√h A √h) = w (√A h √A)`. -/
lemma IsTracial.withDensity_comm (hw : w.IsTracial) (h A : PosCone (ofCStarAlgebra 𝒜)) :
    w.withDensity h.1 A = w.withDensity A.1 h := by
  rw [withDensity_apply, withDensity_apply]
  apply hw.apply_eq (CFC.sqrt (A.1 : 𝒜) * CFC.sqrt (h.1 : 𝒜)) <;>
    simp only [star_mul, CFC.star_sqrt, mul_assoc, CFC.sqrt_mul_sqrt_mul h.2,
      CFC.sqrt_mul_sqrt_mul A.2]

/-- Every unitary `U` preserves a tracial weight, `w (U⋆ A U) = w A`. -/
lemma IsTracial.comap_ofUnitary (hw : w.IsTracial) (U : unitary 𝒜) :
    w.comap (ofUnitary U).toChannel = w := by
  refine Weight.ext fun A ↦ hw.apply_eq (CFC.sqrt (A.1 : 𝒜) * U) ?_ ?_
  · refine Eq.trans ?_ (coe_ofUnitary U A.1).symm
    simp only [star_mul, CFC.star_sqrt, mul_assoc, CFC.sqrt_mul_sqrt_mul A.2]
  · simp [CFC.star_sqrt, mul_assoc, ← mul_assoc (U : 𝒜), CFC.sqrt_mul_sqrt_self _ A.2]

/-- For a tracial weight a unitary `U` evolves the density `h` to `U h U⋆`. -/
lemma IsTracial.withDensity_comap_ofUnitary (hw : w.IsTracial) (U : unitary 𝒜)
    (h : PosCone (ofCStarAlgebra 𝒜)) :
    (w.withDensity h.1).comap (ofUnitary U).toChannel =
      w.withDensity (U * h.1 * star (U : 𝒜)) := by
  have hU := isCompletelyPositive_ofUnitary U
  rw [withDensity_comap hU.1 hU.2 (hw.comap_ofUnitary U) h, coe_ofUnitary_symm]

end Weight
