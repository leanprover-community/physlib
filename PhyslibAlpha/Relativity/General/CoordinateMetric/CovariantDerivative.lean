/-
Copyright (c) 2026 Yusuf Ali-Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yusuf Ali-Khan
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann

/-!

# Covariant derivatives in components and the Ricci identity

The Levi-Civita covariant derivative of tensor fields in chart components, and its commutator

## i. Overview

The covariant derivative `∇_c T^{a…}_{b…}` is the partial derivative `∂_c T^{a…}_{b…}`, plus a term
`Γ^a_{ce} T^{e…}_{b…}` for each upper index, minus a term `Γ^e_{cb} T^{a…}_{e…}` for each lower
index. This file takes that formula as the definition for the ranks met in the Ricci and Bianchi
identities. The derivative index comes first, directly after the spacetime point.

The Riemann tensor of `CoordinateMetric/Riemann.lean` is defined by its formula in the Christoffel
symbols, in the convention `[∇_c, ∇_k] V^a = R^a_{bck} V^b`. The Ricci identity proved here is that
convention as a theorem. For a fixed direction `k`, `∇_k V` is again a vector field, and applying
`∇_c` to it gives the operator commutator `∇_c (∇_k V) - ∇_k (∇_c V)`. The second covariant
derivative `∇_c ∇_k V^a` instead differentiates the `(1, 1)` tensor `∇ V`. The two differ by
`Γ^e_{ck} ∇_e V^a`, which is symmetric in `c` and `k`.

## ii. Key results

- `CoordinateMetric.covariantDerivOneZero`, `CoordinateMetric.covariantDerivOneOne`,
  `CoordinateMetric.covariantDerivZeroTwo`, `CoordinateMetric.covariantDerivOneThree` : the
  covariant derivative of fields of type `(1, 0)`, `(1, 1)`, `(0, 2)` and `(1, 3)`.
- `CoordinateMetric.covariantDerivZeroTwo_gComp` : the metric is parallel, `∇_c g_{ab} = 0`.
- `CoordinateMetric.covariantDerivOneZero_commutator` : the commutator of the operators `∇_c` and
  `∇_k` on vector fields.
- `CoordinateMetric.ricci_identity` : the Ricci identity
  `∇_c ∇_k V^a - ∇_k ∇_c V^a = R^a_{bck} V^b`.

## iii. Table of contents

- A. The covariant derivative in components
- B. The commutator of covariant derivatives in fixed directions
- C. The Ricci identity

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.1 and 3.2.
  [ref: wald_1984_general_relativity]

-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace CoordinateMetric

/-!

## A. The covariant derivative in components

-/

/-- The covariant derivative of a vector field: `∇_c V^a = ∂_c V^a + Γ^a_{ce} V^e`. -/
noncomputable def covariantDerivOneZero {d : ℕ} (C : CoordinateMetric d)
    (V : SpaceTime d → Fin 1 ⊕ Fin d → ℝ) (x : SpaceTime d) (c a : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ c (fun y => V y a) x + ∑ e, C.christoffel x a c e * V x e

/-- The covariant derivative of a field of type `(1, 1)`:
`∇_c T^a_b = ∂_c T^a_b + Γ^a_{ce} T^e_b - Γ^e_{cb} T^a_e`. -/
noncomputable def covariantDerivOneOne {d : ℕ} (C : CoordinateMetric d)
    (T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (x : SpaceTime d)
    (c a b : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ c (fun y => T y a b) x + ∑ e, C.christoffel x a c e * T x e b
    - ∑ e, C.christoffel x e c b * T x a e

/-- The covariant derivative of a field of type `(0, 2)`:
`∇_c T_{ab} = ∂_c T_{ab} - Γ^e_{ca} T_{eb} - Γ^e_{cb} T_{ae}`. -/
noncomputable def covariantDerivZeroTwo {d : ℕ} (C : CoordinateMetric d)
    (T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (x : SpaceTime d)
    (c a b : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ c (fun y => T y a b) x - ∑ e, C.christoffel x e c a * T x e b
    - ∑ e, C.christoffel x e c b * T x a e

/-- The covariant derivative of a field of type `(1, 3)`:
`∇_e T^a_{bcd} = ∂_e T^a_{bcd} + Γ^a_{ef} T^f_{bcd} - Γ^f_{eb} T^a_{fcd} - Γ^f_{ec} T^a_{bfd}
- Γ^f_{ed} T^a_{bcf}`. -/
noncomputable def covariantDerivOneThree {d : ℕ} (C : CoordinateMetric d)
    (T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (x : SpaceTime d) (e a b c k : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ e (fun y => T y a b c k) x + ∑ f, C.christoffel x a e f * T x f b c k
    - ∑ f, C.christoffel x f e b * T x a f c k - ∑ f, C.christoffel x f e c * T x a b f k
    - ∑ f, C.christoffel x f e k * T x a b c f

/-- The metric is parallel: `∇_c g_{ab} = 0`. -/
lemma covariantDerivZeroTwo_gComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (c a b : Fin 1 ⊕ Fin d) :
    C.covariantDerivZeroTwo C.gComp x c a b = 0 := by
  rw [covariantDerivZeroTwo, C.metric_compatibility hx c a b]
  ring

/-!

## B. The commutator of covariant derivatives in fixed directions

-/

/-- The derivative of a finite sum of products of differentiable scalar fields. -/
lemma _root_.SpaceTime.deriv_sum_mul_at {d : ℕ} {ι : Type*} [Fintype ι] (μ : Fin 1 ⊕ Fin d)
    {F G : ι → SpaceTime d → ℝ} {x : SpaceTime d} (hF : ∀ i, DifferentiableAt ℝ (F i) x)
    (hG : ∀ i, DifferentiableAt ℝ (G i) x) :
    ∂_ μ (fun y => ∑ i, F i y * G i y) x = ∑ i, (∂_ μ (F i) x * G i x + F i x * ∂_ μ (G i) x) := by
  rw [SpaceTime.deriv_sum_at μ (fun i y => F i y * G i y) fun i => (hF i).fun_mul (hG i)]
  exact Finset.sum_congr rfl fun i _ => SpaceTime.deriv_mul_at μ (hF i) (hG i)

/-- Two covariant derivatives in fixed directions, expanded in partial derivatives. -/
lemma covariantDerivOneZero_covariantDerivOneZero {d : ℕ} (C : CoordinateMetric d)
    {x : SpaceTime d} (hdom : C.domain ∈ nhds x)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    {V : SpaceTime d → Fin 1 ⊕ Fin d → ℝ} (hV : ∀ a, ContDiffAt ℝ 2 (fun y => V y a) x)
    (c k a : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneZero (fun y => C.covariantDerivOneZero V y k) x c a =
      ∂_ c (∂_ k fun y => V y a) x
        + ∑ b, ∂_ c (fun y => C.christoffel y a k b) x * V x b
        + ∑ b, C.christoffel x a k b * ∂_ c (fun y => V y b) x
        + ∑ b, C.christoffel x a c b * ∂_ k (fun y => V y b) x
        + ∑ b, (∑ e, C.christoffel x a c e * C.christoffel x e k b) * V x b := by
  have hΓ := C.christoffel_differentiableAt hdom hg
  have hVD : ∀ a, DifferentiableAt ℝ (fun y => V y a) x :=
    fun a => (hV a).differentiableAt two_ne_zero
  have hsum : (∑ e, C.christoffel x a c e * ∑ b, C.christoffel x e k b * V x b) =
      ∑ b, (∑ e, C.christoffel x a c e * C.christoffel x e k b) * V x b := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [covariantDerivOneZero]
  rw [SpaceTime.deriv_add_at c (SpaceTime.deriv_differentiableAt k (hV a))
      (DifferentiableAt.fun_sum fun b _ => (hΓ a k b).fun_mul (hVD b)),
    SpaceTime.deriv_sum_mul_at c (hΓ a k) hVD]
  simp only [mul_add, Finset.sum_add_distrib, hsum]
  ring

/-- The commutator of the covariant derivatives in the directions `c` and `k` of a `C²` vector
field is the curvature applied to the field: `∇_c (∇_k V)^a - ∇_k (∇_c V)^a = R^a_{bck} V^b`. -/
lemma covariantDerivOneZero_commutator {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    {V : SpaceTime d → Fin 1 ⊕ Fin d → ℝ} (hV : ∀ a, ContDiffAt ℝ 2 (fun y => V y a) x)
    (c k a : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneZero (fun y => C.covariantDerivOneZero V y k) x c a
        - C.covariantDerivOneZero (fun y => C.covariantDerivOneZero V y c) x k a =
      ∑ b, C.riemannComp x a b c k * V x b := by
  rw [C.covariantDerivOneZero_covariantDerivOneZero hdom hg hV,
    C.covariantDerivOneZero_covariantDerivOneZero hdom hg hV, SpaceTime.deriv_comm_at c k (hV a)]
  simp only [riemannComp_formula, Finset.sum_sub_distrib, add_mul, sub_mul, Finset.sum_add_distrib]
  ring

/-!

## C. The Ricci identity

-/

/-- The Ricci identity: for a `C²` vector field `V`, the second covariant derivatives satisfy
`∇_c ∇_k V^a - ∇_k ∇_c V^a = R^a_{bck} V^b`. -/
theorem ricci_identity {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    {V : SpaceTime d → Fin 1 ⊕ Fin d → ℝ} (hV : ∀ a, ContDiffAt ℝ 2 (fun y => V y a) x)
    (c k a : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneOne (fun y i j => C.covariantDerivOneZero V y j i) x c a k
        - C.covariantDerivOneOne (fun y i j => C.covariantDerivOneZero V y j i) x k a c =
      ∑ b, C.riemannComp x a b c k * V x b := by
  have hsplit : ∀ i j : Fin 1 ⊕ Fin d,
      C.covariantDerivOneOne (fun y i j => C.covariantDerivOneZero V y j i) x i a j =
        C.covariantDerivOneZero (fun y => C.covariantDerivOneZero V y j) x i a
          - ∑ e, C.christoffel x e i j * C.covariantDerivOneZero V x e a :=
    fun i j => rfl
  have htorsion : (∑ e, C.christoffel x e c k * C.covariantDerivOneZero V x e a) =
      ∑ e, C.christoffel x e k c * C.covariantDerivOneZero V x e a :=
    Finset.sum_congr rfl fun e _ => by rw [C.christoffel_symm x e c k]
  rw [hsplit, hsplit, htorsion, ← C.covariantDerivOneZero_commutator hdom hg hV]
  ring

end CoordinateMetric

end GeneralRelativity
