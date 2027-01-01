/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Physlib.QuantumMechanics.HilbertSpaces.DensityOperator
public import Physlib.QuantumMechanics.HilbertSpaces.Effect

/-!
# Vector states

The vector state of a ray of a Hilbert space.

## i. Overview

A ray of the Hilbert space defines the projection `|v⟩⟨v|` for a unit vector `v` on the ray. This
projection is a sharp effect and a density operator. The state of the density operator is the vector
state of the ray. It sends `A` to `⟪v, A v⟫`.

## ii. Key results

- `QuantumMechanics.DensityOperator.ofRay` : the density operator of a ray, the projection onto it.
- `QuantumMechanics.vectorState` : the vector state of a ray.
- `QuantumMechanics.extend_vectorState_mk` : the vector state of `v` sends `A` to
  `⟪v, A v⟫ / ‖v‖²`.
- `QuantumMechanics.vectorState_inj` : different rays give different vector states.
- `QuantumMechanics.apply_toEffect_eq_one_iff` : the vector state of a ray is the only state in
  which the ray is certain.

## iii. Table of contents

- A. The density operator of a ray
- B. Vector states
- C. The state in which a ray is certain

## iv. References

* None.

-/

@[expose] public section

open ProbabilisticTheory ContinuousLinearMap InnerProductSpace Projectivization
open scoped ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The density operator of a ray -/

/-- The effect of the ray through `v` is the projection `|v⟩⟨v| / ‖v‖²`. -/
lemma coe_toEffect_mk (v : H) (hv : v ≠ 0) :
    ((mk ℂ v hv).submodule.toEffect : 𝓑(H)) = ((‖v‖ : ℂ) ^ 2)⁻¹ • rankOne ℂ v v := by
  ext w
  simp [submodule_mk, Submodule.starProjection_singleton, smul_smul, div_eq_inv_mul]

namespace DensityOperator

/-- The density operator of a ray, the projection `|v⟩⟨v|` for a unit vector `v` on the ray. -/
noncomputable def ofRay (p : ℙ ℂ H) : DensityOperator H :=
  ⟨((‖p.rep‖ : ℂ) ^ 2)⁻¹ • TraceClass.rankOne p.rep p.rep,
    smul_nonneg (by positivity) (nonneg_iff_isPositive.mpr (isPositive_rankOne_self p.rep)), by
    rw [map_smul, ← one_smul 𝓑(H) (TraceClass.rankOne _ _), TraceClass.trace_smul_rankOne]
    simp [inner_self_eq_norm_sq_to_K, p.rep_ne_zero]⟩

/-- The density operator of a ray is the effect of the ray. -/
lemma toOperator_ofRay (p : ℙ ℂ H) :
    (ofRay p).1.toOperator = p.submodule.toEffect := by
  conv_rhs => rw [← p.mk_rep, coe_toEffect_mk]
  simp [ofRay]

/-- Different rays give different density operators. -/
lemma ofRay_injective : Function.Injective (ofRay (H := H)) := by
  refine fun p q h ↦ submodule_injective (Submodule.starProjection_inj.mp ?_)
  rw [← Submodule.coe_toEffect, ← toOperator_ofRay, h, toOperator_ofRay, Submodule.coe_toEffect]

end DensityOperator

/-! ## B. Vector states -/

/-- The vector state of a ray, the state of its density operator. -/
noncomputable def vectorState (p : ℙ ℂ H) : (quantum H).State := (DensityOperator.ofRay p).toState

TODO "Define the vector states of a representation of a C⋆-algebra on a Hilbert space."

/-- The vector state of the ray through `v` sends `A` to `⟪v, A v⟫ / ‖v‖²`. -/
lemma extend_vectorState_mk (v : H) (hv : v ≠ 0) (A : 𝓑(H)) :
    (vectorState (mk ℂ v hv)).extend A = ⟪v, A v⟫_ℂ / ‖v‖ ^ 2 := by
  have h : (DensityOperator.ofRay (mk ℂ v hv)).1 = ((‖v‖ : ℂ) ^ 2)⁻¹ • TraceClass.rankOne v v :=
    TraceClass.toOperator_injective
      ((DensityOperator.toOperator_ofRay _).trans (coe_toEffect_mk v hv))
  rw [vectorState, DensityOperator.extend_toState, TraceClass.trace_mulRight, h, smul_comm,
    map_smul, TraceClass.trace_smul_rankOne, smul_eq_mul, div_eq_inv_mul]

/-- Different rays give different vector states. -/
lemma vectorState_inj {p q : ℙ ℂ H} : vectorState p = vectorState q ↔ p = q :=
  (DensityOperator.toState_injective.comp DensityOperator.ofRay_injective).eq_iff

/-! ## C. The state in which a ray is certain -/

/-- A ray `p` with the projection `P` is certain in its vector state `ω_p`, that is `ω_p(P) = 1`. -/
lemma vectorState_apply_toEffect (p : ℙ ℂ H) : vectorState p p.submodule.toEffect = 1 := by
  rw [← Complex.ofReal_eq_one, ← State.extend_apply, Submodule.coe_toEffect]
  induction p using Projectivization.ind with | h v hv => ?_
  simp [extend_vectorState_mk, submodule_mk, inner_self_eq_norm_sq_to_K, hv,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self v)]

/-- The projection `P` onto a ray `p` satisfies `P A P = ω_p(A) P` for every operator `A`, where
`ω_p` is the vector state of `p`. -/
lemma starProjection_mul_mul_starProjection (p : ℙ ℂ H) (A : 𝓑(H)) :
    p.submodule.starProjection * A * p.submodule.starProjection =
      (vectorState p).extend A • p.submodule.starProjection := by
  induction p using Projectivization.ind with | h v hv => ?_
  ext w
  simp [submodule_mk, extend_vectorState_mk, Submodule.starProjection_singleton, smul_smul,
    mul_comm, div_mul_div_comm]

/-- A system is certain to be found in the ray `p` exactly when its state is the vector state
of `p`. -/
lemma apply_toEffect_eq_one_iff (ω : (quantum H).State) (p : ℙ ℂ H) :
    ω p.submodule.toEffect = 1 ↔ ω = vectorState p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ vectorState_apply_toEffect p⟩
  have hp := isStarProjection_starProjection (U := p.submodule)
  rw [← Complex.ofReal_eq_one, ← State.extend_apply, Submodule.coe_toEffect] at h
  ext A
  rw [← Complex.ofReal_inj, ← State.extend_apply, ← State.extend_apply,
    ← ω.extend_mul_mul_of_extend_eq_one hp h, starProjection_mul_mul_starProjection, map_smul, h,
    smul_eq_mul, mul_one]

end QuantumMechanics
