/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Physlib.ClassicalMechanics.NewtonianGravity.GravitationalConstant
public import PhyslibAlpha.Relativity.Modified.Common.TorsionTrace
public import PhyslibAlpha.Relativity.Modified.EinsteinCartan.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!

# Modified torsion and Cartan spin-torsion inversion

The modified torsion tensor and Cartan's algebraic spin-torsion equation in four dimensions.

## i. Overview

Write `T^k_{ij}` for the torsion on the four-dimensional Lorentz index set `Fin 1 ⊕ Fin 3` and
`T_i = T^m_{im}` for its trace `torsionTrace` from `Modified/Common/TorsionTrace`. The modified
torsion `S^k_{ij} = T^k_{ij} + δ^k_i T_j - δ^k_j T_i` is the combination that appears in the
Palatini variation. In four dimensions Cartan's equation `S^k_{ij} = κ spin^k_{ij}` (with
`κ = 8 π G` in units where `c = 1`) is algebraically invertible, and vanishing spin implies
vanishing torsion.

## ii. Key results

- `modifiedTorsion` : the modified torsion built from `torsionTrace`.
- `invertModifiedTorsion`, `torsionTrace_modifiedTorsion`, `torsionTrace_invertModifiedTorsion`,
  `invertModifiedTorsion_modifiedTorsion`, `modifiedTorsion_invertModifiedTorsion` : 4D algebraic
  inversion and trace identities.
- `cartan_algebraic_inversion`, `cartan_algebraic_inversion_einstein`,
  `cartan_vacuum_torsion_zero` : Cartan's spin-torsion inversion and vanishing torsion in spinless
  vacuum.

## iii. Table of contents

- A. Cartan algebraic spin-torsion inversion in four dimensions

## iv. References

* Élie Cartan, *Sur une généralisation de la notion de courbure de Riemann et les espaces à
  torsion*, *Comptes Rendus de l'Académie des Sciences (Paris)* 174, pp. 593-595 (1922)
  (https://gallica.bnf.fr/ark:/12148/bpt6k3127j/f593.item). [ref: Cartan1922]
* Friedrich W. Hehl et al., *General Relativity with Spin and Torsion: Foundations and Prospects*,
  *Reviews of Modern Physics* 48, pp. 393-416 (1976), Sec. II
  (https://doi.org/10.1103/RevModPhys.48.393). [ref: Hehl1976]
* I. L. Shapiro, *Physical Aspects of the Space-Time Torsion*, *Physics Reports* 357, pp. 113-213
  (2002), Sec. 2 (https://arxiv.org/pdf/hep-th/0103093#page=4). [ref: Shapiro2002torsion]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace EinsteinCartan

open GeneralRelativity.Modified.Common

/-!

## A. Cartan algebraic spin-torsion inversion in four dimensions

In four spacetime dimensions, the linear map `T ↦ S` sending torsion to modified torsion is
explicitly invertible, so Cartan's spin-torsion equation determines torsion algebraically from
spin density.

-/

/-- Modified torsion tensor `S^k_{ij} = T^k_{ij} + δ^k_i T_j - δ^k_j T_i` entering the 4D Palatini
variation of Einstein–Cartan theory, with `T_i = torsionTrace T i`. -/
def modifiedTorsion (T : AffineConnection 3) : AffineConnection 3 :=
  fun k i j => T k i j
    + (if k = i then torsionTrace T j else 0)
    - (if k = j then torsionTrace T i else 0)

private lemma sum_four_sumType (f : Fin 1 ⊕ Fin 3 → ℝ) :
    (∑ m : Fin 1 ⊕ Fin 3, f m) =
      f (Sum.inl 0) + (f (Sum.inr 0) + (f (Sum.inr 1) + f (Sum.inr 2))) := by
  rw [Fintype.sum_sum_type]
  simp [Fin.sum_univ_three]
  ring

/-- When a torsion tensor `T` is antisymmetric in its lower two indices, `modifiedTorsion T` is
also antisymmetric in its lower two indices. -/
lemma modifiedTorsion_antisymm (T : AffineConnection 3)
    (hT : ∀ k i j, T k i j = -T k j i) (k i j : Fin 1 ⊕ Fin 3) :
    modifiedTorsion T k i j = -modifiedTorsion T k j i := by
  simp only [modifiedTorsion, hT k i j]
  ring

/-- In four dimensions, contracting `modifiedTorsion T` gives `-2` times `torsionTrace T`. -/
lemma torsionTrace_modifiedTorsion (T : AffineConnection 3)
    (i : Fin 1 ⊕ Fin 3) :
    torsionTrace (modifiedTorsion T) i = -2 * torsionTrace T i := by
  simp only [torsionTrace, modifiedTorsion, sum_four_sumType]
  rcases i with i | j
  · fin_cases i
    simp only [Fin.zero_eta, ↓reduceIte, reduceCtorEq]
    ring
  · fin_cases j <;> simp <;> ring

/-- Inverse of `modifiedTorsion` in four dimensions, recovering torsion
`T^k_{ij} = S^k_{ij} + ½ (δ^k_i S_j - δ^k_j S_i)` from the Palatini source `S`. -/
noncomputable def invertModifiedTorsion (S : AffineConnection 3) : AffineConnection 3 :=
  fun k i j => S k i j
    + (1 / 2) * ((if k = i then torsionTrace S j else 0)
      - (if k = j then torsionTrace S i else 0))

/-- In four dimensions, contracting `invertModifiedTorsion S` gives `-(1 / 2)` times
`torsionTrace S`. -/
lemma torsionTrace_invertModifiedTorsion (S : AffineConnection 3)
    (j : Fin 1 ⊕ Fin 3) :
    torsionTrace (invertModifiedTorsion S) j = -(1 / 2) * torsionTrace S j := by
  simp only [torsionTrace, invertModifiedTorsion, sum_four_sumType]
  rcases j with j | l
  · fin_cases j
    simp only [Fin.zero_eta, ↓reduceIte, reduceCtorEq]
    ring
  · fin_cases l <;> simp <;> ring

/-- Scaling a source `S` by a real constant `κ` scales `invertModifiedTorsion S` by `κ`. -/
lemma invertModifiedTorsion_smul (κ : ℝ) (S : AffineConnection 3) (k i j : Fin 1 ⊕ Fin 3) :
    invertModifiedTorsion (fun a b c => κ * S a b c) k i j =
      κ * invertModifiedTorsion S k i j := by
  have htr : torsionTrace (fun a b c => κ * S a b c) = fun m => κ * torsionTrace S m := by
    ext m
    simp only [torsionTrace]
    rw [Finset.mul_sum]
  simp only [invertModifiedTorsion, htr]
  split_ifs <;> ring

/-- The inverse modified torsion of the zero source vanishes identically. -/
@[simp]
lemma invertModifiedTorsion_zero (k i j : Fin 1 ⊕ Fin 3) :
    invertModifiedTorsion (0 : AffineConnection 3) k i j = 0 := by
  simp [invertModifiedTorsion, torsionTrace]

/-- Applying `invertModifiedTorsion` to `modifiedTorsion T` recovers the torsion `T`. -/
lemma invertModifiedTorsion_modifiedTorsion (T : AffineConnection 3) :
    invertModifiedTorsion (modifiedTorsion T) = T := by
  ext k i j
  simp only [invertModifiedTorsion, torsionTrace_modifiedTorsion, modifiedTorsion]
  split_ifs <;> ring

/-- Applying `modifiedTorsion` to `invertModifiedTorsion S` recovers the source `S`. -/
lemma modifiedTorsion_invertModifiedTorsion (S : AffineConnection 3) :
    modifiedTorsion (invertModifiedTorsion S) = S := by
  ext k i j
  simp only [modifiedTorsion, torsionTrace_invertModifiedTorsion, invertModifiedTorsion]
  split_ifs <;> ring

/-- Cartan's algebraic spin-torsion field equation `modifiedTorsion T = κ * spin` uniquely
determines spacetime torsion linearly in the spin density. -/
lemma cartan_algebraic_inversion (κ : ℝ) (T spin : AffineConnection 3)
    (hcartan : ∀ k i j, modifiedTorsion T k i j = κ * spin k i j)
    (k i j : Fin 1 ⊕ Fin 3) :
    T k i j = κ * invertModifiedTorsion spin k i j := by
  have hEq : modifiedTorsion T = fun a b c => κ * spin a b c := by
    ext a b c
    exact hcartan a b c
  have hinv := congrFun (congrFun (congrFun (invertModifiedTorsion_modifiedTorsion T) k) i) j
  rw [← hinv, hEq, invertModifiedTorsion_smul]

/-- Cartan's spin-torsion inversion with Einstein coupling `κ = 8 π G` (in units with `c = 1`),
for Newton's gravitational constant `G`. -/
lemma cartan_algebraic_inversion_einstein (G : GravitationalConstant)
    (T spin : AffineConnection 3)
    (hcartan : ∀ k i j, modifiedTorsion T k i j = 8 * Real.pi * (G : ℝ) * spin k i j)
    (k i j : Fin 1 ⊕ Fin 3) :
    T k i j = 8 * Real.pi * (G : ℝ) * invertModifiedTorsion spin k i j :=
  cartan_algebraic_inversion (8 * Real.pi * (G : ℝ)) T spin hcartan k i j

/-- In spinless vacuum (`spin = 0`), Cartan's field equation forces torsion to vanish identically,
reducing Einstein–Cartan theory to torsion-free General Relativity. -/
lemma cartan_vacuum_torsion_zero (κ : ℝ) (T spin : AffineConnection 3)
    (hcartan : ∀ k i j, modifiedTorsion T k i j = κ * spin k i j)
    (hvac : ∀ k i j, spin k i j = 0) : T = 0 := by
  have hspin : spin = 0 := by
    ext a b c
    exact hvac a b c
  ext k i j
  rw [cartan_algebraic_inversion κ T spin hcartan k i j, hspin, invertModifiedTorsion_zero,
    mul_zero]
  rfl

end EinsteinCartan

end Modified

end GeneralRelativity
