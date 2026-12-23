/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.Effect
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState

/-!
# Effects of subspaces

The sharp effects of a quantum system are exactly the closed subspaces of its Hilbert space.

## i. Overview

The orthogonal projection onto a closed subspace `K` of the Hilbert space `H` is an effect of the
quantum system. This effect is sharp. A smaller subspace gives a smaller effect and the orthogonal
complement `Kᗮ` gives the complementary effect `1 - P`.

Every sharp effect is the projection onto its range. So the sharp effects are exactly the closed
subspaces.

The effects of an increasing family of subspaces whose union is dense increase to the unit effect.

## ii. Key results

- `Submodule.toEffect` : the effect of a subspace.
- `Submodule.toEffect_orthogonal` : the orthogonal complement gives the complementary effect.
- `Submodule.starProjectionOrderIso` : the closed subspaces correspond to their projections.
- `Submodule.sharpEffectOrderIso` : the sharp effects are exactly the closed subspaces.
- `Submodule.tendsto_vectorState_toEffect` : in a vector state the probabilities of an increasing
  family of subspaces whose union is dense tend to one.
- `Submodule.isLUB_toEffect` : the effects of an increasing family of subspaces whose union is
  dense increase to the unit effect.

## iii. Table of contents

- A. The projection of a subspace as an effect
- B. Sharp effects are closed subspaces
- C. Increasing families of subspaces

## iv. References

-/

@[expose] public section

open Filter Topology ProbabilisticTheory Effect QuantumMechanics
open scoped LinearAlgebra.Projectivization

namespace Submodule

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. The projection of a subspace as an effect -/

/-- The effect of a subspace `K`, the orthogonal projection onto `K`. -/
noncomputable def toEffect (K : Submodule ℂ H) [K.HasOrthogonalProjection] : (quantum H).Effect :=
  ofProjection (isStarProjection_starProjection (U := K))

@[simp]
lemma coe_toEffect (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    (K.toEffect : 𝓑(H)) = K.starProjection := rfl

/-- The order of effects is the inclusion of subspaces. -/
lemma toEffect_le_toEffect_iff {K L : Submodule ℂ H} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] : K.toEffect ≤ L.toEffect ↔ K ≤ L := by
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, coe_toEffect, coe_toEffect]
  exact starProjection_le_starProjection_iff

/-- The orthogonal complement gives the complementary effect. -/
lemma toEffect_orthogonal (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    Kᗮ.toEffect = complement K.toEffect := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_complement]
  simpa using starProjection_orthogonal' K

/-- The effect of a subspace is sharp. -/
lemma isSharp_toEffect (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    IsSharp K.toEffect :=
  isSharp_ofProjection (isStarProjection_starProjection (U := K))

/-! ## B. Sharp effects are closed subspaces -/

/-- The closed subspaces of `H` correspond to the projections onto them. -/
noncomputable def starProjectionOrderIso :
    ClosedSubmodule ℂ H ≃o {P : 𝓑(H) // IsStarProjection P} where
  toFun K := ⟨K.toSubmodule.starProjection, isStarProjection_starProjection⟩
  invFun P := ⟨(P : 𝓑(H)).range,
    ContinuousLinearMap.IsIdempotentElem.isClosed_range P.2.isIdempotentElem⟩
  left_inv K := ClosedSubmodule.toSubmodule_injective (range_starProjection K.toSubmodule)
  right_inv P := by
    have := ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range P.2.isIdempotentElem
    exact Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff isStarProjection_starProjection
      P.2).mpr (range_starProjection _))
  map_rel_iff' := starProjection_le_starProjection_iff.trans
    ClosedSubmodule.toSubmodule_le_toSubmodule

/-- The sharp effects of a quantum system are exactly the closed subspaces of its Hilbert space. -/
noncomputable def sharpEffectOrderIso :
    ClosedSubmodule ℂ H ≃o {e : (quantum H).Effect // IsSharp e} :=
  starProjectionOrderIso.trans projectionOrderIso

/-! ## C. Increasing families of subspaces -/

variable {ι : Type*} [Preorder ι] {K : ι → Submodule ℂ H} [∀ i, (K i).HasOrthogonalProjection]

/-- An increasing family of subspaces has an increasing family of effects. -/
lemma monotone_coe_toEffect (hK : Monotone K) :
    Monotone fun i ↦ ((K i).toEffect : (quantum H).Observables) :=
  fun _ _ h ↦ toEffect_le_toEffect_iff.mpr (hK h)

/-- In a vector state the probabilities of an increasing family of subspaces whose union is dense
tend to one. -/
lemma tendsto_vectorState_toEffect (hK : Monotone K) (hK' : ⊤ ≤ (⨆ i, K i).topologicalClosure)
    (p : ℙ ℂ H) :
    Tendsto (fun i ↦ vectorState p ((K i).toEffect : (quantum H).Observables)) atTop (𝓝 1) := by
  induction p using Projectivization.ind with | h v hv => ?_
  have h := ((starProjection_tendsto_self K hK v hK').inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := v))).re.div_const (‖v‖ ^ 2)
  rw [inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))] at h
  exact h.congr fun i ↦ (vectorState_mk_apply v hv _).symm

/-- The effects of an increasing family of subspaces whose union is dense increase to the unit
effect. -/
lemma isLUB_toEffect [IsDirectedOrder ι] [Nonempty ι] (hK : Monotone K)
    (hK' : ⊤ ≤ (⨆ i, K i).topologicalClosure) :
    IsLUB (Set.range fun i ↦ ((K i).toEffect : (quantum H).Observables)) 1 := by
  refine ⟨Set.forall_mem_range.mpr fun i ↦ (K i).toEffect.2.2, ?_⟩
  intro A hA
  refine le_iff_forall_vectorState_le.mpr ?_
  intro p
  rw [map_one]
  exact le_of_tendsto' (tendsto_vectorState_toEffect hK hK' p)
    fun i ↦ OrderHomClass.mono (vectorState p) (hA ⟨i, rfl⟩)

end Submodule
