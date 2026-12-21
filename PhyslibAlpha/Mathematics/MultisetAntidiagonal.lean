/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Mathlib.Data.Multiset.Antidiagonal
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
/-!
# Sums over the antidiagonal of a multiset

## i. Overview

Combinatorial identities for sums indexed by `Multiset.antidiagonal`: associativity and
exchange of nested antidiagonal sums, collapsing a sum whose terms vanish off one slot, and
the interaction with linear maps and tensor products. These are the bookkeeping behind the
all-orders Leibniz rules of the jet calculus.

## ii. Key results

- `sum_antidiagonal_assoc` : coassociativity of antidiagonal sums: summing over `s = u + v` and then
  `u = x + y` is summing over `s = x + t` and then `t = y + v`
- `sum_antidiagonal_exchange` : the exchange law of doubly-split antidiagonal sums
- `sum_antidiagonal_assoc_cycle` : a sum over triple splittings is invariant under the cyclic
  shift of the three parts
- `sum_linearMap_apply` : a multiset sum of linear maps, applied: the sum of the applications
- `tmul_sum` : a pure tensor against a multiset sum distributes over the sum

## iii. Table of contents

- A. Sums over the antidiagonal

## iv. References

* None.

-/

/-!

## A. Sums over the antidiagonal

-/

@[expose] public section

namespace Multiset

/-- Coassociativity of antidiagonal sums. Summing over `s = u + v` and then `u = x + y`
  is summing over `s = x + t` and then `t = y + v`. -/
lemma sum_antidiagonal_assoc {ι M : Type*} [AddCommMonoid M]
    (s : Multiset ι) (h : Multiset ι → Multiset ι → Multiset ι → M) :
    (s.antidiagonal.map fun p =>
      (p.1.antidiagonal.map fun q => h q.1 q.2 p.2).sum).sum =
    (s.antidiagonal.map fun p =>
      (p.2.antidiagonal.map fun q => h p.1 q.1 q.2).sum).sum := by
  induction s using Multiset.induction_on generalizing h with
  | empty => simp
  | cons κ s ih =>
      simp only [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq,
        Multiset.sum_map_add]
      rw [ih (fun x y v => h x y (κ ::ₘ v)), ih (fun x y v => h x (κ ::ₘ y) v),
        ih (fun x y v => h (κ ::ₘ x) y v)]
      abel

/-- The exchange law of doubly-split antidiagonal sums. Splitting `s = u + v` and then
  `u = x + y`, `v = z + w` is, with the middle parts exchanged, splitting `s = u' + v'`
  and then `u' = x + z`, `v' = y + w`. -/
lemma sum_antidiagonal_exchange {ι M : Type*} [AddCommMonoid M]
    (s : Multiset ι) (h : Multiset ι → Multiset ι → Multiset ι → Multiset ι → M) :
    (s.antidiagonal.map fun p =>
      (p.1.antidiagonal.map fun q =>
        (p.2.antidiagonal.map fun r => h q.1 q.2 r.1 r.2).sum).sum).sum =
    (s.antidiagonal.map fun p =>
      (p.1.antidiagonal.map fun q =>
        (p.2.antidiagonal.map fun r => h q.1 r.1 q.2 r.2).sum).sum).sum := by
  induction s using Multiset.induction_on generalizing h with
  | empty => simp
  | cons κ s ih =>
      simp only [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq,
        Multiset.sum_map_add]
      rw [ih (fun x y z w => h x y z (κ ::ₘ w)), ih (fun x y z w => h x y (κ ::ₘ z) w),
        ih (fun x y z w => h x (κ ::ₘ y) z w), ih (fun x y z w => h (κ ::ₘ x) y z w)]
      abel

/-- A multiset sum of linear maps, applied, is the sum of the applications. -/
lemma sum_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (S : Multiset (M →ₗ[R] N)) (x : M) :
    S.sum x = (S.map fun f => f x).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons f S ih => simp [ih]

/-- A pure tensor against a multiset sum distributes over the sum. -/
lemma tmul_sum {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (m : M) (S : Multiset N) :
    m ⊗ₜ[R] S.sum = (S.map fun n => m ⊗ₜ[R] n).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons n S ih => simp [TensorProduct.tmul_add, ih]

/-- Antidiagonal sums are symmetric under swapping the two parts. -/
lemma sum_antidiagonal_swap {ι M : Type*} [AddCommMonoid M]
    (s : Multiset ι) (h : Multiset ι → Multiset ι → M) :
    (s.antidiagonal.map fun p => h p.1 p.2).sum =
    (s.antidiagonal.map fun p => h p.2 p.1).sum := by
  induction s using Multiset.induction_on generalizing h with
  | empty => simp
  | cons κ s ih =>
      simp only [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
      rw [ih (fun a b => h a (κ ::ₘ b)), ih (fun a b => h (κ ::ₘ a) b)]
      abel

/-- A multiset sum of negations is the negation of the sum. -/
lemma sum_map_neg'' {ι M : Type*} [AddCommGroup M]
    (s : Multiset ι) (f : ι → M) :
    (s.map fun i => -f i).sum = -(s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      abel

/-- The exchange of a finite sum with a multiset sum. -/
lemma sum_map_finsetSum {α β M : Type*} [AddCommMonoid M]
    (m : Multiset α) (t : Finset β) (f : β → α → M) :
    (m.map fun a => ∑ b ∈ t, f b a).sum = ∑ b ∈ t, (m.map (f b)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [Multiset.map_cons, Multiset.sum_cons]

/-- The first part of a splitting of `s` is a sub-multiset of `s`. -/
lemma fst_le_of_mem_antidiagonal {ι : Type*} {s : Multiset ι} {p : Multiset ι × Multiset ι}
    (hp : p ∈ s.antidiagonal) : p.1 ≤ s :=
  Multiset.le_iff_exists_add.mpr ⟨p.2, (Multiset.mem_antidiagonal.mp hp).symm⟩

/-- The second part of a splitting of `s` is a sub-multiset of `s`. -/
lemma snd_le_of_mem_antidiagonal {ι : Type*} {s : Multiset ι} {p : Multiset ι × Multiset ι}
    (hp : p ∈ s.antidiagonal) : p.2 ≤ s :=
  Multiset.le_iff_exists_add.mpr
    ⟨p.1, by rw [add_comm]; exact (Multiset.mem_antidiagonal.mp hp).symm⟩

/-- A sum over the antidiagonal of a family vanishing off `p.1 = 0` collapses to the
  single term at `(0, s)`. -/
lemma sum_antidiagonal_eq_of_fst_ne_zero {ι M : Type*} [AddCommMonoid M]
    (s : Multiset ι) (F : Multiset ι × Multiset ι → M)
    (hF : ∀ p ∈ s.antidiagonal, p.1 ≠ 0 → F p = 0) :
    (s.antidiagonal.map F).sum = F (0, s) := by
  induction s using Multiset.induction_on generalizing F with
  | empty => simp [Multiset.antidiagonal_zero]
  | cons a t ih =>
    rw [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Multiset.map_map,
      show ((t.antidiagonal.map (F ∘ Prod.map (Multiset.cons a) id)).sum) = 0 from
        Multiset.sum_eq_zero fun x hx => by
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
          refine hF _ ?_ (Multiset.cons_ne_zero)
          rw [Multiset.antidiagonal_cons, Multiset.mem_add]
          exact Or.inr (Multiset.mem_map_of_mem _ hp),
      add_zero, ih (F ∘ Prod.map id (Multiset.cons a)) fun p hp hp1 => hF _ ?_ hp1]
    · rfl
    · rw [Multiset.antidiagonal_cons, Multiset.mem_add]
      exact Or.inl (Multiset.mem_map_of_mem _ hp)

/-- A sum over the antidiagonal of a family vanishing off `p.2 = 0` collapses to the
  single term at `(s, 0)`. -/
lemma sum_antidiagonal_eq_of_snd_ne_zero {ι M : Type*} [AddCommMonoid M]
    (s : Multiset ι) (F : Multiset ι × Multiset ι → M)
    (hF : ∀ p ∈ s.antidiagonal, p.2 ≠ 0 → F p = 0) :
    (s.antidiagonal.map F).sum = F (s, 0) := by
  rw [show (s.antidiagonal.map F).sum
      = (s.antidiagonal.map fun p => (fun a b => F (b, a)) p.2 p.1).sum from rfl,
    ← Multiset.sum_antidiagonal_swap s (fun a b => F (b, a))]
  refine Multiset.sum_antidiagonal_eq_of_fst_ne_zero s (fun p => F (p.2, p.1))
    fun p hp hp1 => hF _ ?_ hp1
  rw [Multiset.mem_antidiagonal] at hp ⊢
  rw [add_comm]
  exact hp

/-- The exchange of the second and third slot in a nested antidiagonal sum. -/
lemma sum_antidiagonal_middle_exchange {ι M : Type*} [AddCommMonoid M]
    (s : Multiset ι) (h : Multiset ι → Multiset ι → Multiset ι → M) :
    (s.antidiagonal.map fun p =>
        (p.1.antidiagonal.map fun q => h q.1 q.2 p.2).sum).sum
      = (s.antidiagonal.map fun p =>
        (p.1.antidiagonal.map fun q => h q.1 p.2 q.2).sum).sum := by
  rw [Multiset.sum_antidiagonal_assoc s h,
    Multiset.sum_antidiagonal_assoc s (fun a b c => h a c b)]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  exact Multiset.sum_antidiagonal_swap p.2 (fun a b => h p.1 a b)

/-- A nested antidiagonal sum over the splittings `s = x + y + z` is invariant under the cyclic
  shift `(x, y, z) ↦ (z, x, y)` of the summand. -/
lemma sum_antidiagonal_assoc_cycle {ι M : Type*} [AddCommMonoid M]
    (s : Multiset ι) (h : Multiset ι → Multiset ι → Multiset ι → M) :
    (s.antidiagonal.map fun p =>
        (p.1.antidiagonal.map fun q => h q.1 q.2 p.2).sum).sum
      = (s.antidiagonal.map fun p =>
        (p.1.antidiagonal.map fun q => h p.2 q.1 q.2).sum).sum := by
  rw [Multiset.sum_antidiagonal_assoc s h]
  exact Multiset.sum_antidiagonal_swap s (fun a b => (b.antidiagonal.map fun q => h a q.1 q.2).sum)

end Multiset
