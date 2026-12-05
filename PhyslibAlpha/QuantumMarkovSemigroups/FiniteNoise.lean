/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.CompletelyPositive
public import PhyslibAlpha.QuantumMarkovSemigroups.NormalGKSL

import PhyslibAlpha.ProbabilisticTheory.CStarAlgebra.MatrixComposite

/-!
# Bounded Lindblad dynamics with finitely many noise operators

A bounded Hamiltonian and finitely many noise operators give normal quantum channels at all
nonnegative times.

## i. Overview

A finite family of bounded noise operators gives a normal CP jump map on `B(H)`.
The normal GKSL theorem then supplies channels in the existing Physlib API.

Adapted from `archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/Lindblad.lean` and
`archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/FiniteDimCE.lean` at `6bdd7cb48`.

## ii. Key results

* `finiteNoiseJump_isCompletelyPositive` proves complete positivity of the finite jump map.
* `finiteNoiseChannel` gives the Physlib channel at any nonnegative time.

## iii. Table of contents

- A. Finite noise and its time channels

## iv. References

G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48 (1976),
119–130.
-/

@[expose] public section

open ContinuousLinearMap InnerProductSpace NormedSpace ProbabilisticTheory
open scoped CStarAlgebra InnerProductSpace

namespace PhyslibAlpha.ProbabilisticTheory

open WStarAlgebraStructure

/-! ## A. Finite noise and its time channels -/

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]

local notation "𝓑" => (H →L[ℂ] H)

/-- The jump map `a ↦ ∑ i, Vᵢ⋆ a Vᵢ` of a finite family of bounded noise operators. -/
noncomputable def finiteNoiseJump (V : ι → 𝓑) : 𝓑 →L[ℂ] 𝓑 :=
  ∑ r, mulLeftRight ℂ 𝓑 (star (V r)) (V r)

@[simp]
lemma finiteNoiseJump_apply (V : ι → 𝓑) (a : 𝓑) :
    finiteNoiseJump V a = ∑ r, star (V r) * a * V r := by
  simp [finiteNoiseJump, sum_apply]

private lemma sandwich_isCompletelyPositive (V : 𝓑) :
    (mulLeftRight ℂ 𝓑 (star V) V).IsCompletelyPositive := by
  apply isCompletelyPositive_of_re_inner_gram_nonneg
  · intro a
    simp [mul_assoc]
  · intro n a v
    let x := ∑ i, a i (V (v i))
    have hx : (∑ i, ∑ j, ⟪v i,
        mulLeftRight ℂ 𝓑 (star V) V (star (a i) * a j) (v j)⟫_ℂ) = ⟪x, x⟫_ℂ := by
      simp only [x, mulLeftRight_apply, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right,
        sum_inner, inner_sum]
      exact Finset.sum_comm
    rw [hx]
    exact inner_self_nonneg (𝕜 := ℂ)

/-- A finite family of bounded noise operators gives a completely positive jump map. -/
lemma finiteNoiseJump_isCompletelyPositive (V : ι → 𝓑) :
    (finiteNoiseJump V).IsCompletelyPositive := by
  intro n M hM
  have hsum : M.map (finiteNoiseJump V) =
      ∑ r, M.map (mulLeftRight ℂ 𝓑 (star (V r)) (V r)) := by
    apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.sum_apply]
    simp only [CStarMatrix.map_apply, finiteNoiseJump, sum_apply]
  rw [hsum]
  exact Finset.sum_nonneg fun r _ => sandwich_isCompletelyPositive (V r) n M hM

/-- A finite jump map is normal since each sandwich is a composition of normal multipliers. -/
lemma finiteNoiseJump_isNormalMap (V : ι → 𝓑) : IsNormalMap (finiteNoiseJump V) := by
  change (∑ r, mulLeftRight ℂ 𝓑 (star (V r)) (V r)) ∈ normalEndomorphisms 𝓑
  refine (normalEndomorphisms 𝓑).sum_mem fun r _ => ?_
  exact (normalEndomorphisms 𝓑).mul_mem
    (isNormalMap_rightMul (V r)) (isNormalMap_leftMul (star (V r)))

/-- The nonnegative-time channel of a bounded Hamiltonian and a finite family of noise
operators, as a completely positive Physlib channel. -/
noncomputable def finiteNoiseChannel (H₀ : selfAdjoint 𝓑) (V : ι → 𝓑)
    (t : ℝ) (ht : 0 ≤ t) :
    {Φ : _root_.Channel (ofCStarAlgebra 𝓑) (ofCStarAlgebra 𝓑) // Φ.IsCompletelyPositive} :=
  let htmap := (normal_ucp_semigroup_of_christensenEvans H₀
    (finiteNoiseJump_isCompletelyPositive V) (finiteNoiseJump_isNormalMap V)).2.2.2.2 t ht
  _root_.Channel.completelyPositiveEquiv.symm ⟨htmap.2.1.toCompletelyPositiveMap, htmap.1⟩

end PhyslibAlpha.ProbabilisticTheory
