/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
/-!
# Hodge numbers of the quintic threefold and its mirror

The counting behind the Greene-Plesser mirror pair: (h¹¹, h²¹) = (1, 101) for the quintic
and (101, 1) for its mirror.

## i. Overview

The quintic threefold is a degree 5 hypersurface in complex projective space `ℙ⁴`, the
standard example of a Calabi-Yau threefold in string compactification. Greene and Plesser
constructed its mirror as a quotient by `(ℤ/5)³` of the Fermat quintic family, and
Batyrev showed that such mirror pairs come from a reflexive polytope `Δ` and its dual `Δ*`.

This file proves the lattice counts behind the Hodge numbers. There are 126 degree 5 monomials
in 5 variables; removing the 25 dimensions of `GL(5)` leaves `h²¹ = 101`. The total Chern class
`(1 + H)⁵ / (1 + 5H)` has vanishing first Chern class and `c₃ = -40 H³`, so with `∫ H³ = 5` the
Euler characteristic is `-200 = 2 (h¹¹ - h²¹)`. The same series shows that a degree `d`
hypersurface in `ℙⁿ` is Calabi-Yau exactly when `d = n + 1`, and gives the Euler
characteristics 24 of the quartic K3 surface and 0 of the plane cubic. A monomial is kept by
the Greene-Plesser phase rotations exactly when its exponents are congruent mod 5, which leaves
6 monomials and, after removing 5 rescalings, one deformation of the mirror. Finally the
interior lattice point counts of the faces of `Δ` and `Δ*` are computed, which fed into
Batyrev's formula give `(1, 101)`, and with `Δ` and `Δ*` exchanged `(101, 1)`.

Batyrev's formula itself, linking lattice points to Hodge numbers, is not proved here.

## ii. Key results

- `MirrorSymmetry.Quintic.card_sym` : there are 126 quintic monomials in 5 variables.
- `MirrorSymmetry.Quintic.chernCoeff_one_eq_zero_iff` : a hypersurface of degree `d` in `ℙⁿ` is
  Calabi-Yau exactly when `d = n + 1`.
- `MirrorSymmetry.Quintic.euler_quartic_K3` : the quartic K3 surface has Euler characteristic 24.
- `MirrorSymmetry.Quintic.euler` : the Euler characteristic is `-200`.
- `MirrorSymmetry.Quintic.invariant_iff_congruent` : the Greene-Plesser invariance criterion.
- `MirrorSymmetry.Quintic.card_invariant` : 6 monomials are kept by the Greene-Plesser group.
- `MirrorSymmetry.Quintic.batyrevH21_eq` : Batyrev's sum for `Δ` gives 101.
- `MirrorSymmetry.Quintic.batyrevH11_eq` : Batyrev's sum for `Δ*` gives 1.

## iii. Table of contents

- A. Monomials and complex deformations
- B. The Chern class and the Euler characteristic
- C. The Greene-Plesser group
- D. Lattice points of the polytopes
  - D.1. The polytope of the quintic
  - D.2. The dual polytope
  - D.3. Batyrev's sums

## iv. References

- B. R. Greene and M. R. Plesser, *Duality in Calabi-Yau moduli space*,
  Nucl. Phys. B 338 (1990) 15-37.
- V. V. Batyrev, *Dual polyhedra and mirror symmetry for Calabi-Yau hypersurfaces in toric
  varieties*, J. Algebraic Geom. 3 (1994) 493-545.
- P. Candelas, X. C. de la Ossa, P. S. Green and L. Parkes, *A pair of Calabi-Yau manifolds as
  an exactly soluble superconformal theory*, Nucl. Phys. B 359 (1991) 21-74.

-/

@[expose] public section

namespace MirrorSymmetry.Quintic

/-!

## A. Monomials and complex deformations

-/

/-- The exponent vectors of degree 5 monomials in 5 variables. -/
def degreeFive : List (List ℕ) := do
  let a ← List.range 6; let b ← List.range 6; let c ← List.range 6
  let d ← List.range 6; let e ← List.range 6
  if a + b + c + d + e = 5 then pure [a, b, c, d, e] else []

/-- Degree 5 monomials in 5 variables are multisets of size 5 of 5 letters, and there are
  `C(9, 5) = 126` of them. -/
lemma card_sym : Fintype.card (Sym (Fin 5) 5) = 126 := by
  rw [Sym.card_sym_eq_choose]; decide

/-- The list has no repeated exponent vector, so its length counts distinct monomials. -/
lemma degreeFive_nodup : degreeFive.Nodup := by decide +kernel

/-- The list has 126 entries, matching `card_sym`. -/
lemma degreeFive_length : degreeFive.length = 126 := by decide +kernel

/-- The complex deformations of the quintic are its 126 coefficients modulo the 25
  dimensions of `GL(5)`, giving `h²¹ = 101`. -/
lemma card_sym_sub_gl : Fintype.card (Sym (Fin 5) 5) - 5 ^ 2 = 101 := by
  rw [card_sym]; norm_num

/-!

## B. The Chern class and the Euler characteristic

-/

/-- The coefficient of `Hᵏ` in `(1 + H)ⁿ⁺¹ (1 + dH)⁻¹`, the total Chern class of a smooth
  degree `d` hypersurface in `ℙⁿ`, where `H` is the hyperplane class. -/
def chernCoeff (n d k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + 1) j : ℤ) * (-(d : ℤ)) ^ (k - j)

/-- The first Chern class of a degree `d` hypersurface in `ℙⁿ` is `(n + 1 - d) H`. -/
lemma chernCoeff_one (n d : ℕ) : chernCoeff n d 1 = (n + 1 : ℤ) - d := by
  simp [chernCoeff, Finset.sum_range_succ]; ring

/-- A smooth degree `d` hypersurface in `ℙⁿ` has vanishing first Chern class, so is
  Calabi-Yau, exactly when `d = n + 1`. -/
lemma chernCoeff_one_eq_zero_iff (n d : ℕ) : chernCoeff n d 1 = 0 ↔ d = n + 1 := by
  rw [chernCoeff_one]; omega

/-- The quintic (`n = 4`, `d = 5`) has `c₂ = 10 H²` and `c₃ = -40 H³`. -/
lemma chernCoeff_quintic : chernCoeff 4 5 2 = 10 ∧ chernCoeff 4 5 3 = -40 := by
  simp [chernCoeff, Finset.sum_range_succ, Nat.choose]

/-- With `∫ H³ = 5`, the Euler characteristic `∫ c₃` of the quintic is `-200`, which equals
  `2 (h¹¹ - h²¹)` for `(h¹¹, h²¹) = (1, 101)`. -/
lemma euler : chernCoeff 4 5 3 * 5 = -200 ∧ chernCoeff 4 5 3 * 5 = 2 * (1 - 101) := by
  rw [chernCoeff_quintic.2]; norm_num

/-- The quartic K3 surface (`n = 3`, `d = 4`) has `c₂ = 6 H²` and, with `∫ H² = 4`, Euler
  characteristic 24. -/
lemma euler_quartic_K3 : chernCoeff 3 4 2 * 4 = 24 := by
  simp [chernCoeff, Finset.sum_range_succ, Nat.choose]

/-- The plane cubic (`n = 2`, `d = 3`), an elliptic curve, has Euler characteristic
  `∫ c₁ = 0`. -/
lemma euler_cubic_curve : chernCoeff 2 3 1 * 3 = 0 := by
  rw [chernCoeff_one]; norm_num

/-!

## C. The Greene-Plesser group

-/

/-- The phase rotation `xᵢ ↦ ω^{aᵢ} xᵢ` with `∑ aᵢ = 0` multiplies `x^m` by `ω^{∑ aᵢ mᵢ}`.
  The monomial `x^m` is kept by all of them exactly when its exponents are all equal in the
  exponent ring. For the quintic the ring is `ZMod 5` and the rotations form `(ℤ/5)⁴`; the
  overall rotation `aᵢ = 1` acts trivially on degree 5 polynomials, and the quotient by it is
  the Greene-Plesser group `(ℤ/5)³`. -/
lemma invariant_iff_congruent {R : Type*} [CommRing R] {n : ℕ} (m : Fin (n + 1) → R) :
    (∀ a : Fin (n + 1) → R, ∑ i, a i = 0 → ∑ i, a i * m i = 0) ↔ ∀ i, m i = m 0 := by
  constructor
  · intro h i
    by_cases hi : i = 0
    · rw [hi]
    -- test against the rotation `eᵢ - e₀`, which picks out `mᵢ - m₀`
    have := h (fun j => if j = i then 1 else if j = 0 then -1 else 0) (by
      simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', Ne.symm hi])
    simp only [ite_mul, one_mul, neg_mul, zero_mul] at this
    rw [Finset.sum_ite, Finset.sum_ite] at this
    simp [Finset.filter_eq', Finset.filter_ne', Ne.symm hi] at this
    linear_combination this
  · intro h a ha
    simp_rw [h]; rw [← Finset.sum_mul, ha, zero_mul]

/-- Six degree 5 monomials satisfy the criterion of `invariant_iff_congruent`, all exponents
  equal in `ZMod 5`: the five `xᵢ⁵` and
  `x₁x₂x₃x₄x₅`. Removing the 5 rescalings of the coordinates leaves one deformation of the
  mirror, its `h²¹ = 1`. -/
lemma card_invariant :
    (degreeFive.filter
      (fun m => m.all (fun e => decide ((e : ZMod 5) = (m.headD 0 : ZMod 5))))).length = 6 := by
  decide +kernel

/-!

## D. Lattice points of the polytopes

### D.1. The polytope of the quintic

The polytope `Δ` of the quintic is the simplex of degree 5 exponent vectors, shifted so its
unique interior point `(1, 1, 1, 1, 1)` sits at the origin.

-/

/-- A facet of `Δ` sets one exponent to 0; its interior points have the other four at least 1.
  There are 4 of them on each of the 5 facets. -/
lemma card_facet_interior :
    (degreeFive.filter (fun m => m.headD 1 == 0 && (m.drop 1).all (· ≥ 1))).length = 4 := by
  decide +kernel

/-- A 2-face of `Δ` sets two exponents to 0; its interior points have the other three at
  least 1. There are 6 of them. -/
lemma card_twoFace_interior :
    (degreeFive.filter (fun m => m.take 2 == [0, 0] && (m.drop 2).all (· ≥ 1))).length = 6 := by
  decide +kernel

/-!

### D.2. The dual polytope

-/

/-- The lattice points of `ℤ⁴` in the box `[-1, 1]⁴`. -/
def box : List (List ℤ) := do
  let a ← [-1, 0, 1]; let b ← [-1, 0, 1]; let c ← [-1, 0, 1]; let d ← [-1, 0, 1]
  pure [a, b, c, d]

/-- Membership in the dual polytope `Δ*`: `⟨v, x⟩ ≥ -1` for each vertex `v` of `Δ`. In the
  first four coordinates the vertices of `Δ` are `5eⱼ - (1, 1, 1, 1)` for `j < 4`, pairing to
  `5xⱼ - ∑ x`, and `-(1, 1, 1, 1)`, pairing to `-∑ x`. The vertices of `Δ*` are
  `e₁, …, e₄` and `-(1, 1, 1, 1)`, so `Δ*` lies in the box. -/
def inDual (x : List ℤ) : Bool :=
  (-(x.sum) ≥ -1) && (List.range 4).all (fun i => 5 * x.getD i 0 - x.sum ≥ -1)

/-- `Δ*` has exactly 6 lattice points. -/
lemma card_dual : (box.filter inDual).length = 6 := by decide +kernel

/-- The 6 lattice points of `Δ*` are its 5 vertices and the origin. So no face of `Δ*` of
  dimension 1 to 3 has an interior lattice point, which is where the zeros in the sums
  below come from. -/
lemma dual_points :
    box.filter inDual = [[-1, -1, -1, -1], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0],
      [0, 1, 0, 0], [1, 0, 0, 0]] := by decide +kernel

/-!

### D.3. Batyrev's sums

For a reflexive 4-polytope `Δ`, Batyrev's formula reads
`h²¹ = l(Δ) - 5 - ∑_Γ l*(Γ) + ∑_Θ l*(Θ) l*(Θ*)`, with `Γ` the facets and `Θ` the 2-faces of
`Δ`, `l` counting lattice points and `l*` interior ones; `h¹¹` is the same with `Δ` and `Δ*`
exchanged. `Δ` has 5 facets and 10 two-faces, all alike under permuting the coordinates, so
one facet (`card_facet_interior`) and one 2-face (`card_twoFace_interior`) are counted and the
counts multiplied. Each dual face `Θ*` is an edge of `Δ*`, and the facets of `Δ*` are
tetrahedra on its vertices; by `dual_points` none has an interior lattice point. Those
interior counts enter the sums below as `0`, justified by `dual_points` and not computed
from a face lattice.

-/

/-- Batyrev's sum for `Δ`, built from the lattice counts above. -/
def batyrevH21 : ℤ :=
  degreeFive.length - 5 - 5 * (degreeFive.filter
    (fun m => m.headD 1 == 0 && (m.drop 1).all (· ≥ 1))).length +
    10 * ((degreeFive.filter (fun m => m.take 2 == [0, 0] && (m.drop 2).all (· ≥ 1))).length * 0)

/-- Batyrev's sum for `Δ*`: `Δ*` has 6 lattice points and no interior points on its faces. -/
def batyrevH11 : ℤ := (box.filter inDual).length - 5 - 0 + 0

/-- Batyrev's sum for `Δ` gives `h²¹ = 101` for the quintic, which is `h¹¹` of its mirror. -/
lemma batyrevH21_eq : batyrevH21 = 101 := by
  simp only [batyrevH21, degreeFive_length, card_facet_interior, card_twoFace_interior]; norm_num

/-- Batyrev's sum for `Δ*` gives `h¹¹ = 1` for the quintic, which is `h²¹` of its mirror. -/
lemma batyrevH11_eq : batyrevH11 = 1 := by
  simp only [batyrevH11, card_dual]; norm_num

end MirrorSymmetry.Quintic
