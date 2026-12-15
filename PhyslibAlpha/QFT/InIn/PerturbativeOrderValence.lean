/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.PerturbativeOrder
public import PhyslibAlpha.QFT.Wick.Valence

/-!
# Finite insertion bounds at fixed coupling order

## i. Overview

At each insertion, add its number of fields to its coupling degree.
If the result is at least three, the connected Wick count bounds the
number of insertions in terms of the external list, loop number and
coupling order. Cubic and higher interactions may have degree zero,
whereas every quadratic insertion must cost at least one degree.

## ii. Key results

- `coefficient_zero_of_valence` eliminates an entire Dyson order.
- `hasSum_coefficient` reduces all insertion numbers to a finite sum.

## iii. Table of contents

- A. Selection by valence

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=15),
  Sec. 2.3. [ref: chen2017]
-/

open MeasureTheory QFT.Wick
@[expose] public noncomputable section
namespace QFT.InIn.Expansion

variable {α ι X : Type} {n : ℕ} [Fintype ι] [MeasurableSpace X]

/-!
## A. Selection by valence
-/

/-- Fixed branches and a single vertex assignment outside the valence bound. -/
lemma integrand_zero_of_valence (E : Expansion α) (ℓ : ℕ) (ext : List α)
    (V : Fin n → Vertex α) (K : Kernel α n) (b : Fin n → Branch) (t : Fin n → ℝ)
    {d : Fin n → ℕ} (hv : ∀ v, 3 ≤ (V v).fields.length + d v)
    (hn : ext.length + 2 * ℓ + ∑ v, d v < n + 2) :
    E.integrand ℓ ext V K b t = 0 := by
  let w := word ext fun v => (V v).fields
  have h : E.rule.select ℓ w = [] := List.eq_nil_iff_forall_not_mem.mpr
    fun _ hp => hn.not_ge (PairingRule.valence_budget hp hv)
  have ha : (E.rule.select ℓ w).attach = [] := List.eq_nil_of_length_eq_zero
    (by rw [List.length_attach, h]; rfl)
  unfold integrand
  dsimp only
  rw [ha, List.map_nil, List.sum_nil, mul_zero]

variable (E : Expansion α) (ℓ : ℕ) (ext : List α) {L : ι → Vertex α} {d : ι → ℕ}
    (q : ℕ)

/-- The bound needs no estimates on the time kernels. -/
lemma coefficient_zero_of_valence (K : X → Kernel α n) (μ : Measure X)
    (t : X → Fin n → ℝ) (hv : ∀ i, 3 ≤ (L i).fields.length + d i)
    (hn : ext.length + 2 * ℓ + q < n + 2) :
    E.coefficient d q ℓ L ext K μ t = 0 := by
  unfold coefficient
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun b _ => ?_
  rw [← (Finset.mem_filter.mp hc).2] at hn
  simp_rw [E.integrand_zero_of_valence ℓ ext (L ∘ c) _ b _ (d := d ∘ c)
    (fun v => hv (c v)) hn, integral_zero]

/-- The integration domain, regulator and kernel may vary with the insertion
number. Every term outside the displayed finite sum vanishes individually. -/
lemma hasSum_coefficient {Y : ℕ → Type} [∀ m, MeasurableSpace (Y m)]
    (K : ∀ m, Y m → Kernel α m) (μ : ∀ m, Measure (Y m)) (t : ∀ m, Y m → Fin m → ℝ)
    (hv : ∀ i, 3 ≤ (L i).fields.length + d i) :
    HasSum (fun m => E.coefficient d q ℓ L ext (K m) (μ m) (t m))
      (∑ m ∈ Finset.range (ext.length + 2 * ℓ + q - 1),
        E.coefficient d q ℓ L ext (K m) (μ m) (t m)) := by
  refine hasSum_sum_of_ne_finset_zero fun m hm =>
    E.coefficient_zero_of_valence ℓ ext q (K m) (μ m) (t m) hv ?_
  rw [Finset.mem_range] at hm
  omega

end QFT.InIn.Expansion
