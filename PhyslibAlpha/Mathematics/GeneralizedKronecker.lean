/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Physlib.Mathematics.KroneckerDelta.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Generalized Kronecker deltas and symmetric-group coset decompositions

The real-valued antisymmetric `k`-index generalized Kronecker delta
`δ^{a_0 … a_{k-1}}_{b_0 … b_{k-1}}`, pigeonhole vanishing for `n < k`, and coset decompositions
of `S_4` and `S_5`.

## i. Overview

Physlib's `KroneckerDelta.generalizedKroneckerDelta` is the integer-valued determinant of the
Kronecker matrix; `generalizedKroneckerDelta` here is its real-valued cast, the form in which the
Lovelock contraction is summed. In `n` dimensions, any `k`-index generalized Kronecker delta
vanishes identically whenever `n < k` by the pigeonhole principle. Pairing this with the coset
split `perm_fin5_fiber_split` underlies the proof of the four-dimensional Bach–Lanczos identity in
`Lovelock.Basic`.

## ii. Key results

- `generalizedKroneckerDelta` : the real-valued cast of Physlib's integer-valued generalized
  Kronecker delta.
- `generalizedKroneckerDelta_eq_zero_of_lt` : dimensional pigeonhole vanishing.
- `perm_fin5_fiber_split` : antisymmetric permutation-sum coset split on `S_5`.

## iii. Table of contents

- A. Generalized Kronecker delta and dimensional vanishing
- B. Antisymmetric coset decompositions of `S_4` and `S_5`

## iv. References

* Cornelius Lanczos, *A Remarkable Property of the Riemann-Christoffel Tensor in Four Dimensions*,
  *Annals of Mathematics* 39, pp. 842-850 (1938). [ref: Lanczos1938]
* David Lovelock, *The Einstein Tensor and Its Generalizations*, *Journal of Mathematical Physics*
  12, pp. 498-501 (1971), Sec. 2-3. [ref: Lovelock1971]
* David Lovelock, *The Four-Dimensionality of Space and the Einstein Tensor*, *Journal of
  Mathematical Physics* 13, pp. 874-876 (1972). [ref: Lovelock1972]
* T. Padmanabhan and D. Kothawala, *Lanczos-Lovelock Models of Gravity*, *Physics Reports* (2013),
  Sec. 2-3 (https://arxiv.org/pdf/1302.2151#page=4). [ref: PadmanabhanKothawala2013]
-/

@[expose] public section

namespace GeneralizedKronecker

open Equiv

/-!

## A. Generalized Kronecker delta and dimensional vanishing

The antisymmetrized `k`-index generalized Kronecker delta encodes total antisymmetrization across
`k` spacetime indices and vanishes identically whenever the spacetime dimension `n` is smaller than
`k`.

-/

/-- Generalized `k`-index Kronecker delta `δ^{a_0 … a_{k-1}}_{b_0 … b_{k-1}}` in `n` dimensions,
as the real-valued cast of the determinant `KroneckerDelta.generalizedKroneckerDelta`. -/
def generalizedKroneckerDelta {n k : ℕ} (a b : Fin k → Fin n) : ℝ :=
  (KroneckerDelta.generalizedKroneckerDelta a b : ℝ)

/-- The real-valued generalized Kronecker delta as the signed sum over all permutations
`σ ∈ S_k` of the index equalities `a t = b (σ t)`. -/
private lemma generalizedKroneckerDelta_eq_signed_sum {n k : ℕ} (a b : Fin k → Fin n) :
    generalizedKroneckerDelta a b =
      ∑ σ : Perm (Fin k), ((Perm.sign σ : ℤ) : ℝ) *
        ∏ t : Fin k, if a t = b (σ t) then 1 else 0 := by
  let M : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun i j => ((KroneckerDelta.kroneckerDelta (a i) (b j) : ℕ) : ℤ)
  have hM : KroneckerDelta.generalizedKroneckerDelta a b = M.det := rfl
  rw [generalizedKroneckerDelta, hM, ← Matrix.det_transpose M, Matrix.det_apply']
  simp [M, Matrix.transpose_apply, KroneckerDelta.kroneckerDelta, apply_ite]

/-- Pigeonhole vanishing of the integer-valued generalized Kronecker delta: in dimension `n < k`,
any `k`-index generalized Kronecker delta vanishes identically. -/
private lemma generalizedKroneckerDelta_eq_zero_of_lt_int {n k : ℕ} (h : n < k)
    (a b : Fin k → Fin n) : KroneckerDelta.generalizedKroneckerDelta a b = 0 := by
  obtain ⟨s₁, s₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt a (by simpa [Fintype.card_fin] using h)
  exact Matrix.det_zero_of_row_eq hne (by simp [heq])

/-- Pigeonhole vanishing of the generalized Kronecker delta: in dimension `n < k`, any `k`-index
generalized Kronecker delta vanishes identically. -/
lemma generalizedKroneckerDelta_eq_zero_of_lt {n k : ℕ} (h : n < k) (a b : Fin k → Fin n) :
    generalizedKroneckerDelta a b = 0 := by
  rw [generalizedKroneckerDelta, generalizedKroneckerDelta_eq_zero_of_lt_int h, Int.cast_zero]

/-- Reindexing a 5-index generalized Kronecker delta `δ^{i a b c d}_{j e f g h}` by permutation
inversion isolates the fiber condition `p 0 ↦ j` from the four tensor contraction indices. -/
lemma generalizedKroneckerDelta_five_eq_sum_perm {n : ℕ} (i j a b c d e f g h : Fin n) :
    generalizedKroneckerDelta ![i, a, b, c, d] ![j, e, f, g, h] =
      ∑ p : Perm (Fin 5), ((Perm.sign p : ℤ) : ℝ) *
        (if ![i, a, b, c, d] (p 0) = j then (1 : ℝ) else 0) *
        ((if ![i, a, b, c, d] (p 1) = e then (1 : ℝ) else 0) *
         (if ![i, a, b, c, d] (p 2) = f then (1 : ℝ) else 0) *
         (if ![i, a, b, c, d] (p 3) = g then (1 : ℝ) else 0) *
         (if ![i, a, b, c, d] (p 4) = h then (1 : ℝ) else 0)) := by
  rw [generalizedKroneckerDelta_eq_signed_sum]
  rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin 5)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hinv : Equiv.inv (Perm (Fin 5)) p = p⁻¹ := rfl
  rw [hinv, Perm.sign_inv, ← Equiv.prod_comp p]
  have hp : ∀ t : Fin 5,
      (if ![i, a, b, c, d] (p t) = ![j, e, f, g, h] (p⁻¹ (p t)) then (1 : ℝ) else 0) =
        (if ![i, a, b, c, d] (p t) = ![j, e, f, g, h] t then (1 : ℝ) else 0) := fun t => by
    rw [Perm.inv_def, Equiv.symm_apply_apply]
  simp_rw [hp]
  have h0 : (if ![i, a, b, c, d] (p 0) = ![j, e, f, g, h] 0 then (1 : ℝ) else 0) =
      (if ![i, a, b, c, d] (p 0) = j then (1 : ℝ) else 0) := rfl
  have h1 : (if ![i, a, b, c, d] (p 1) = ![j, e, f, g, h] 1 then (1 : ℝ) else 0) =
      (if ![i, a, b, c, d] (p 1) = e then (1 : ℝ) else 0) := rfl
  have h2 : (if ![i, a, b, c, d] (p 2) = ![j, e, f, g, h] 2 then (1 : ℝ) else 0) =
      (if ![i, a, b, c, d] (p 2) = f then (1 : ℝ) else 0) := rfl
  have h3 : (if ![i, a, b, c, d] (p 3) = ![j, e, f, g, h] 3 then (1 : ℝ) else 0) =
      (if ![i, a, b, c, d] (p 3) = g then (1 : ℝ) else 0) := rfl
  have h4 : (if ![i, a, b, c, d] (p 4) = ![j, e, f, g, h] 4 then (1 : ℝ) else 0) =
      (if ![i, a, b, c, d] (p 4) = h then (1 : ℝ) else 0) := rfl
  rw [Fin.prod_univ_five, h0, h1, h2, h3, h4]
  ring

/-!

## B. Antisymmetric coset decompositions of `S_4` and `S_5`

Splitting `S_5` by cosets of `S_4` turns the 120-term five-index Lovelock contraction into the
five explicit curvature invariants forming the Lanczos tensor `H^i_j`. The helper
`perm_fin4_split` factors each pair-antisymmetric `S_4` contraction into six signed index
pairings.

-/

private abbrev permFin4OfTuple (a : Fin 4) (b : Fin 3) (c : Fin 2) : Perm (Fin 4) :=
  Perm.decomposeFin.symm (a, Perm.decomposeFin.symm (b, Perm.decomposeFin.symm (c, 1)))

private lemma permFin4OfTuple_sign (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    Perm.sign (permFin4OfTuple a b c) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) * (if c = 0 then 1 else -1) := by
  simp only [permFin4OfTuple, Equiv.Perm.decomposeFin.symm_sign, map_one, mul_one, mul_assoc]

private lemma perm5_sign (k : Fin 5) (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    Perm.sign (Perm.decomposeFin.symm (k, permFin4OfTuple a b c)) =
      (if k = 0 then 1 else -1) * Perm.sign (permFin4OfTuple a b c) := by
  simp only [Equiv.Perm.decomposeFin.symm_sign]

private lemma permFin4OfTuple_apply_zero (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    permFin4OfTuple a b c 0 = a :=
  Perm.decomposeFin_symm_apply_zero _ _

private lemma permFin4OfTuple_apply_one (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    permFin4OfTuple a b c 1 = Equiv.swap 0 a b.succ := by
  simp [permFin4OfTuple, Perm.decomposeFin_symm_apply_one, Perm.decomposeFin_symm_apply_zero]

private lemma permFin4OfTuple_apply_two (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    permFin4OfTuple a b c 2 = Equiv.swap 0 a (Equiv.swap 0 b c.succ).succ := by
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  rw [permFin4OfTuple, h2, Perm.decomposeFin_symm_apply_succ, Perm.decomposeFin_symm_apply_one,
    Perm.decomposeFin_symm_apply_zero]

private lemma permFin4OfTuple_apply_three (a : Fin 4) (b : Fin 3) (c : Fin 2) :
    permFin4OfTuple a b c 3 =
      Equiv.swap 0 a (Equiv.swap 0 b (Equiv.swap 0 c (1 : Fin 2)).succ).succ := by
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [permFin4OfTuple, h3, Perm.decomposeFin_symm_apply_succ, h2, Perm.decomposeFin_symm_apply_succ,
    h1, Perm.decomposeFin_symm_apply_succ, Perm.one_apply]

private lemma sum_perm_fin4_eq (g : Perm (Fin 4) → ℝ) :
    (∑ q : Perm (Fin 4), g q) =
      ∑ a : Fin 4, ∑ b : Fin 3, ∑ c : Fin 2, g (permFin4OfTuple a b c) := by
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  rfl

/-- Six-coset decomposition of `S_4` for any 4-argument function antisymmetric in its first pair
and second pair. -/
private lemma perm_fin4_split (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h12 : ∀ a b c d, F a b c d = -F b a c d)
    (h34 : ∀ a b c d, F a b c d = -F a b d c) :
    (∑ q : Perm (Fin 4), ((Perm.sign q : ℤ) : ℝ) * F (q 0) (q 1) (q 2) (q 3))
      = 4 * (F 0 1 2 3 - F 0 2 1 3 + F 0 3 1 2 + F 1 2 0 3 - F 1 3 0 2 + F 2 3 0 1) := by
  rw [sum_perm_fin4_eq]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    permFin4OfTuple_sign, permFin4OfTuple_apply_zero, permFin4OfTuple_apply_one,
    permFin4OfTuple_apply_two, permFin4OfTuple_apply_three,
    Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl, show (1 : Fin 2).succ = 2 from rfl,
    Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one, Units.val_neg, Int.cast_neg]
  simp_rw [h12 1 0, h12 2 0, h12 3 0, h12 2 1, h12 3 1, h12 3 2]
  simp_rw [h34 _ _ 1 0, h34 _ _ 2 0, h34 _ _ 3 0, h34 _ _ 2 1, h34 _ _ 3 1, h34 _ _ 3 2]
  ring

private lemma perm5_fiber_term (k : Fin 5) (a : Fin 4) (b : Fin 3) (c : Fin 2)
    (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) :
    ((Perm.sign (Perm.decomposeFin.symm (k, permFin4OfTuple a b c)) : ℤ) : ℝ) *
      F (Perm.decomposeFin.symm (k, permFin4OfTuple a b c) 1)
        (Perm.decomposeFin.symm (k, permFin4OfTuple a b c) 2)
        (Perm.decomposeFin.symm (k, permFin4OfTuple a b c) 3)
        (Perm.decomposeFin.symm (k, permFin4OfTuple a b c) 4) =
      (if k = 0 then (1 : ℝ) else -1) *
        (((Perm.sign (permFin4OfTuple a b c) : ℤ) : ℝ) *
          F (Equiv.swap 0 k (permFin4OfTuple a b c 0).succ)
            (Equiv.swap 0 k (permFin4OfTuple a b c 1).succ)
            (Equiv.swap 0 k (permFin4OfTuple a b c 2).succ)
            (Equiv.swap 0 k (permFin4OfTuple a b c 3).succ)) := by
  have h1 : (1 : Fin 5) = (0 : Fin 4).succ := rfl
  have h2 : (2 : Fin 5) = (1 : Fin 4).succ := rfl
  have h3 : (3 : Fin 5) = (2 : Fin 4).succ := rfl
  have h4 : (4 : Fin 5) = (3 : Fin 4).succ := rfl
  rw [h1, h2, h3, h4, perm5_sign k a b c, Perm.decomposeFin_symm_apply_succ,
    Perm.decomposeFin_symm_apply_succ, Perm.decomposeFin_symm_apply_succ,
    Perm.decomposeFin_symm_apply_succ, Units.val_mul, Int.cast_mul]
  split_ifs <;> simp

/-- Coset fiber decomposition of the alternating permutation sum on `S_5` isolating index `p 0 = k`
into six signed curvature pairings on the remaining four coordinates. -/
lemma perm_fin5_fiber_split (k : Fin 5) (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (h12 : ∀ a b c d, F a b c d = -F b a c d)
    (h34 : ∀ a b c d, F a b c d = -F a b d c) :
    (∑ q : Perm (Fin 4),
      ((Perm.sign (Perm.decomposeFin.symm (k, q)) : ℤ) : ℝ) *
        F (Perm.decomposeFin.symm (k, q) 1) (Perm.decomposeFin.symm (k, q) 2)
          (Perm.decomposeFin.symm (k, q) 3) (Perm.decomposeFin.symm (k, q) 4))
      = ((if k = 0 then (1 : ℝ) else -1)) * 4 *
        (let s := fun m : Fin 4 => Equiv.swap 0 k m.succ
         F (s 0) (s 1) (s 2) (s 3) - F (s 0) (s 2) (s 1) (s 3) + F (s 0) (s 3) (s 1) (s 2)
           + F (s 1) (s 2) (s 0) (s 3) - F (s 1) (s 3) (s 0) (s 2)
           + F (s 2) (s 3) (s 0) (s 1)) := by
  let s : Fin 4 → Fin 5 := fun m => Equiv.swap 0 k m.succ
  have hsign : ∀ q : Perm (Fin 4),
      ((Perm.sign (Perm.decomposeFin.symm (k, q)) : ℤ) : ℝ) *
        F (Perm.decomposeFin.symm (k, q) 1) (Perm.decomposeFin.symm (k, q) 2)
          (Perm.decomposeFin.symm (k, q) 3) (Perm.decomposeFin.symm (k, q) 4) =
      (if k = 0 then (1 : ℝ) else -1) *
        (((Perm.sign q : ℤ) : ℝ) * F (s (q 0)) (s (q 1)) (s (q 2)) (s (q 3))) := by
    intro q
    let a := (Perm.decomposeFin q).1
    let q1 := (Perm.decomposeFin q).2
    let b := (Perm.decomposeFin q1).1
    let q2 := (Perm.decomposeFin q1).2
    let c := (Perm.decomposeFin q2).1
    let d := (Perm.decomposeFin q2).2
    have hq : q = permFin4OfTuple a b c := by
      have hd : d = 1 := Subsingleton.elim d 1
      dsimp [permFin4OfTuple, a, b, c, q1, q2]
      rw [← hd]
      simp [d, q2, q1]
    rw [hq]
    exact perm5_fiber_term k a b c F
  simp_rw [hsign, ← Finset.mul_sum]
  rw [perm_fin4_split (fun x y z w => F (s x) (s y) (s z) (s w))
    (fun a b c d => h12 (s a) (s b) (s c) (s d))
    (fun a b c d => h34 (s a) (s b) (s c) (s d))]
  ring

end GeneralizedKronecker
