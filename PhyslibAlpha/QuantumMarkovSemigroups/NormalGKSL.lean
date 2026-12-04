/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ProbabilisticTheory.WStarAlgebra.Concrete
public import PhyslibAlpha.QuantumMarkovSemigroups.HilbertDecomposition
public import PhyslibAlpha.QuantumMarkovSemigroups.NormalMaps

/-!
# The bounded normal GKSL theorem

Normal unital completely positive dynamics on `B(H)` has a normal Hamiltonian and jump map
decomposition.

## i. Overview

On bounded operators, the trace-class predual makes left and right multiplication
normal. This gives normality of both the derivative of the time maps and the jump map
in the Christensen–Evans decomposition.

## ii. Key results

* `exists_normal_christensenEvans_of_normal_ucp_semigroup` extracts the normal jump map.
* `normal_ucp_semigroup_of_christensenEvans` constructs normal UCP time maps from the data.

## iii. Table of contents

- A. Normal multiplication
- B. Both directions of the bounded normal GKSL theorem

## iv. References

G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48 (1976),
119–130.

E. Christensen and D. E. Evans, *Cohomology of operator algebras and quantum dynamical
semigroups*, J. London Math. Soc. (2) 20 (1979), 358–368.
-/

public section

open ContinuousLinearMap NormedSpace
open scoped CStarAlgebra

namespace PhyslibAlpha.ProbabilisticTheory

open WStarAlgebraStructure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => (H →L[ℂ] H)

/-! ## A. Normal multiplication -/

/-- Left multiplication on bounded operators is normal by cyclicity of the trace. -/
lemma isNormalMap_leftMul (K : 𝓑) : IsNormalMap (ContinuousLinearMap.mul ℂ 𝓑 K) := by
  intro ξ
  change TraceClass H at ξ
  have hξ : IsTraceClass (ξ.1 * K) := by
    simpa only [one_mul] using isTraceClass_mul_mul (A := (1 : 𝓑)) (B := K)
      (TraceClass.isTraceClass_coe ξ)
  let η : TraceClass H := ⟨ξ.1 * K, hξ⟩
  refine ⟨η, fun a => ?_⟩
  change TraceClass.tracePairing (K * a) ξ = TraceClass.tracePairing a η
  rw [TraceClass.tracePairing_apply, TraceClass.tracePairing_apply]
  have hcycle := trace_mul_cycle (A := K) (TraceClass.isTraceClass_mul_coe a ξ)
  exact (TraceClass.trace_transport (mul_assoc K a ξ.1) _).trans
    (hcycle.trans (TraceClass.trace_transport (mul_assoc a ξ.1 K) _))

/-- Right multiplication on bounded operators is normal by associativity under the trace. -/
lemma isNormalMap_rightMul (K : 𝓑) : IsNormalMap ((ContinuousLinearMap.mul ℂ 𝓑).flip K) := by
  intro ξ
  change TraceClass H at ξ
  let η : TraceClass H := ⟨K * ξ.1, TraceClass.isTraceClass_mul_coe K ξ⟩
  refine ⟨η, fun a => ?_⟩
  change TraceClass.tracePairing (a * K) ξ = TraceClass.tracePairing a η
  rw [TraceClass.tracePairing_apply, TraceClass.tracePairing_apply]
  exact TraceClass.trace_transport (mul_assoc a K ξ.1) _

/-! ## B. Both directions of the bounded normal GKSL theorem -/

/-- A norm-continuous normal UCP semigroup on bounded operators has a normal bounded
generator with a self-adjoint Hamiltonian and a normal completely positive jump map. -/
lemma exists_normal_christensenEvans_of_normal_ucp_semigroup (T : ℝ → 𝓑 →L[ℂ] 𝓑)
    (hT : ContinuousOn T (Set.Ici 0)) (hzero : T 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t)
    (hone : ∀ t : ℝ, 0 ≤ t → T t 1 = 1)
    (hcp : ∀ t : ℝ, 0 ≤ t → (T t).IsCompletelyPositive)
    (hnormal : ∀ t : ℝ, 0 ≤ t → IsNormalMap (T t)) :
    ∃ (H₀ : selfAdjoint 𝓑) (J : 𝓑 →L[ℂ] 𝓑), J.IsCompletelyPositive ∧ IsNormalMap J ∧
      IsNormalMap (christensenEvansGenerator H₀ J) ∧
      HasDerivWithinAt T (christensenEvansGenerator H₀ J) (Set.Ici 0) 0 ∧
      ∀ t : ℝ, 0 ≤ t → T t = exp (t • christensenEvansGenerator H₀ J) := by
  obtain ⟨H₀, J, hJ, hd, hexp⟩ :=
    exists_christensenEvans_of_ucp_semigroup T hT hzero hadd hone hcp
  have hL := isNormalMap_of_hasDerivWithinAt hd hzero hnormal
  let K := christensenEvansCoefficient H₀ J
  have hsplit : J = christensenEvansGenerator H₀ J -
      ContinuousLinearMap.mul ℂ 𝓑 K - (ContinuousLinearMap.mul ℂ 𝓑).flip (star K) := by
    change J = J + _ + _ - _ - _
    abel
  have hj : IsNormalMap J := by
    rw [hsplit]
    exact (normalEndomorphisms 𝓑).sub_mem
      ((normalEndomorphisms 𝓑).sub_mem hL (isNormalMap_leftMul K)) (isNormalMap_rightMul (star K))
  exact ⟨H₀, J, hJ, hj, hL, hd, hexp⟩

/-- A self-adjoint Hamiltonian and a normal CP jump map generate a norm-continuous semigroup
of normal UCP maps by exponentiating the Christensen–Evans formula. -/
lemma normal_ucp_semigroup_of_christensenEvans (H₀ : selfAdjoint 𝓑) {J : 𝓑 →L[ℂ] 𝓑}
    (hJ : J.IsCompletelyPositive) (hJn : IsNormalMap J) :
    let L := christensenEvansGenerator H₀ J
    IsNormalMap L ∧ Continuous (fun t : ℝ => exp (t • L)) ∧
      exp ((0 : ℝ) • L) = 1 ∧
      (∀ s t : ℝ, exp ((s + t) • L) = exp (s • L) * exp (t • L)) ∧
      (∀ t : ℝ, 0 ≤ t → exp (t • L) 1 = 1 ∧ (exp (t • L)).IsCompletelyPositive ∧
        IsNormalMap (exp (t • L))) := by
  let K := christensenEvansCoefficient H₀ J
  have hLn : IsNormalMap (christensenEvansGenerator H₀ J) :=
    (normalEndomorphisms 𝓑).add_mem
      ((normalEndomorphisms 𝓑).add_mem hJn (isNormalMap_leftMul K)) (isNormalMap_rightMul (star K))
  obtain ⟨hc, hzero, hadd, hucp⟩ := ucp_semigroup_of_christensenEvans H₀ hJ
  exact ⟨hLn, hc, hzero, hadd, fun t ht => ⟨(hucp t ht).1, (hucp t ht).2, (hLn.real_smul t).exp⟩⟩

end PhyslibAlpha.ProbabilisticTheory
