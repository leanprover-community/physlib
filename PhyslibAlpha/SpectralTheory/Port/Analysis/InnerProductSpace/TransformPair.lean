/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The adjoint of an operator given by a bounded transform pair

If `C` is bounded self-adjoint with `range C = D(T)` and `T (C a) = A a` for a bounded `A`
commuting with `C`, with `A† C = C A†`, `A A† = A† A` and `C² + A† A = 1`, then `T†` is the
operator given by the same `C` and `A†` (`LinearPMap.adjoint_eq_of_transform_pair`).  This is
the maximality step of [Rudin, *Functional Analysis*, 13.24(c)][rudin1991functional] in bounded
form.

## Main results

* `LinearPMap.adjoint_eq_of_transform_pair`

## References

* [W. Rudin, *Functional Analysis*, 13.24][rudin1991functional]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/TransformPair.lean`, with the author's permission.
-/

@[expose] public section

open scoped LinearPMap
open ContinuousLinearMap

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of an operator given by a bounded transform pair.  Let `C` be bounded
self-adjoint and `A` bounded with `C A = A C`, `C A† = A† C`, `A† A = A A†` and
`C² + A† A = 1`.  If `T` has domain `range C` with `T (C a) = A a` and `S` has domain
`range C` with `S (C b) = A† b`, then `T† = S`.  (The bounded-algebra
form of the maximality argument: for `y ∈ D(T†)` with `w = T† y` one has
`C w = A† y`, so `y = C(Cy) + A A† y = C (C y + A w) ∈ range C`.) -/
theorem adjoint_eq_of_transform_pair {T S : H →ₗ.[ℂ] H} {C A : H →L[ℂ] H}
    (hC : IsSelfAdjoint C) (hdense : Dense (T.domain : Set H))
    (hTdom : T.domain = LinearMap.range (C : H →ₗ[ℂ] H))
    (hSdom : S.domain = LinearMap.range (C : H →ₗ[ℂ] H))
    (hT : ∀ a (h : C a ∈ T.domain), T ⟨C a, h⟩ = A a)
    (hS : ∀ b (h : C b ∈ S.domain), S ⟨C b, h⟩ = ContinuousLinearMap.adjoint A b)
    (hCA : Commute C A) (hCA' : Commute C (ContinuousLinearMap.adjoint A))
    (hAA : Commute A (ContinuousLinearMap.adjoint A))
    (hsum : C * C + ContinuousLinearMap.adjoint A * A = 1) : T† = S := by
  have hCs : ∀ y z, inner ℂ (C y) z = inner ℂ y (C z) := isSelfAdjoint_iff_isSymmetric.mp hC
  have hmemT : ∀ a, C a ∈ T.domain := fun a => by rw [hTdom]; exact ⟨a, rfl⟩
  have hmemS : ∀ b, C b ∈ S.domain := fun b => by rw [hSdom]; exact ⟨b, rfl⟩
  -- `S ≤ T†`
  have hformal : T.IsFormalAdjoint S := by
    intro u v
    obtain ⟨a, ha⟩ : (u : H) ∈ LinearMap.range (C : H →ₗ[ℂ] H) := hTdom ▸ u.2
    obtain ⟨b, hb⟩ : (v : H) ∈ LinearMap.range (C : H →ₗ[ℂ] H) := hSdom ▸ v.2
    have hu : u = ⟨C a, hmemT a⟩ := Subtype.ext ha.symm
    have hv : v = ⟨C b, hmemS b⟩ := Subtype.ext hb.symm
    rw [hu, hv, hT, hS]
    change inner ℂ (A a) (C b) = inner ℂ (C a) (ContinuousLinearMap.adjoint A b)
    rw [← hCs, ContinuousLinearMap.adjoint_inner_right A]
    change inner ℂ ((C * A) a) b = inner ℂ ((A * C) a) b
    rw [hCA.eq]
  have hle : S ≤ T† := hformal.le_adjoint hdense
  -- `T† ≤ S`
  have key : ∀ y : T†.domain, ∃ hy : (y : H) ∈ S.domain, T† y = S ⟨y, hy⟩ := by
    intro y
    set w := T† y with hw
    have hCw : C w = ContinuousLinearMap.adjoint A y := by
      refine ext_inner_right ℂ fun a => ?_
      have hu := adjoint_isFormalAdjoint hdense y ⟨C a, hmemT a⟩
      rw [hT] at hu
      change inner ℂ w (C a) = inner ℂ (y : H) (A a) at hu
      rw [hCs, ContinuousLinearMap.adjoint_inner_left]
      exact hu
    have hy_eq : (y : H) = C (C y + A w) := by
      calc (y : H) = (C * C + ContinuousLinearMap.adjoint A * A) y := by rw [hsum]; rfl
        _ = C (C y) + ContinuousLinearMap.adjoint A (A y) := rfl
        _ = C (C y) + A (ContinuousLinearMap.adjoint A y) := by
            congr 1
            change (ContinuousLinearMap.adjoint A * A) y = (A * ContinuousLinearMap.adjoint A) y
            rw [hAA.eq]
        _ = C (C y) + A (C w) := by rw [hCw]
        _ = C (C y) + C (A w) := by
            congr 1
            change (A * C) w = (C * A) w
            rw [hCA.eq]
        _ = C (C y + A w) := by rw [_root_.map_add]
    have hy : (y : H) ∈ S.domain := by rw [hSdom]; exact ⟨C y + A w, hy_eq.symm⟩
    refine ⟨hy, ?_⟩
    rw [show (⟨y, hy⟩ : S.domain) = ⟨C (C y + A w), hmemS _⟩ from Subtype.ext hy_eq, hS,
      _root_.map_add]
    calc w = (C * C + ContinuousLinearMap.adjoint A * A) w := by rw [hsum]; rfl
      _ = C (C w) + ContinuousLinearMap.adjoint A (A w) := rfl
      _ = C (ContinuousLinearMap.adjoint A y) + ContinuousLinearMap.adjoint A (A w) := by rw [hCw]
      _ = ContinuousLinearMap.adjoint A (C y) + ContinuousLinearMap.adjoint A (A w) := by
          congr 1
          change (C * ContinuousLinearMap.adjoint A) y = (ContinuousLinearMap.adjoint A * C) y
          rw [hCA'.eq]
  have hle' : T† ≤ S :=
    ⟨fun y hy => (key ⟨y, hy⟩).1, fun y z hyz => by
      obtain ⟨hy, h⟩ := key y
      rw [h]
      congr 1
      exact Subtype.ext hyz⟩
  exact LinearPMap.eq_of_le_of_domain_eq hle' (le_antisymm hle'.1 hle.1)

end LinearPMap
