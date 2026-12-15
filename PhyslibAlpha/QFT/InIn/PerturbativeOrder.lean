/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.QFT.InIn.Evaluation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Coupling orders in a contour expansion

## i. Overview

Fix the number n of labelled insertions, a loop order and a regulated chart.
Each vertex carries a degree in an additive commutative monoid. Natural numbers
count powers of one coupling. Tuples keep track of independent couplings.
Different interaction labels may have the same degree or the same fields.
Only the ordered choices of interaction labels are filtered. The original
Wick list, permutation signs, derivative labels and branch phases are retained.

## ii. Key results

- `coefficient_eq_integral` moves the filtered sum inside the regulated integral.
- `order_rescale` reconstructs the expansion from its homogeneous parts.
- `orderPolynomial_coeff` and `orderPolynomial_eval` identify the coefficient
  and the value of the single-coupling polynomial.

## iii. Table of contents

- A. Ordered choices at fixed coupling degree
- B. Rescaling the interactions
- C. A single coupling

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open MeasureTheory
@[expose] public noncomputable section
namespace QFT.InIn.Expansion

variable {α ι X γ : Type} {n : ℕ} [AddCommMonoid γ] [DecidableEq γ]
    [Fintype ι] [MeasurableSpace X]

/-!
## A. Ordered choices at fixed coupling degree
-/

/-- Total degree, including repeated insertions of the same interaction. -/
def degree (d : ι → γ) (choice : Fin n → ι) := ∑ v, d (choice v)

/-- Dyson coefficient of degree q at fixed insertion and loop numbers. -/
def coefficient (E : Expansion α) (d : ι → γ) (q : γ) (ℓ : ℕ)
    (L : ι → Vertex α) (ext : List α) (K : X → Kernel α n) (μ : Measure X)
    (t : X → Fin n → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ choice : Fin n → ι with degree d choice = q,
    ∑ b : Fin n → Branch, ∫ x, E.integrand ℓ ext (L ∘ choice) (K x) b (t x) ∂μ

/-- The same selection before chart integration. -/
def coefficientIntegrand (E : Expansion α) (d : ι → γ) (q : γ) (ℓ : ℕ)
    (L : ι → Vertex α) (ext : List α) (K : Kernel α n) (t : Fin n → ℝ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ choice : Fin n → ι with degree d choice = q,
    ∑ b : Fin n → Branch, E.integrand ℓ ext (L ∘ choice) K b t

variable {E : Expansion α} {ℓ : ℕ} {L : ι → Vertex α} {ext : List α}
    {K : X → Kernel α n} {μ : Measure X} {t : X → Fin n → ℝ}

/-- At a fixed regulator the selected finite sums commute with integration. -/
lemma coefficient_eq_integral (d : ι → γ) (q : γ) (h : E.IntegrableTerms ℓ L ext K μ t) :
    E.coefficient d q ℓ L ext K μ t =
      ∫ x, E.coefficientIntegrand d q ℓ L ext (K x) (t x) ∂μ := by
  unfold coefficient coefficientIntegrand
  rw [integral_const_mul, integral_finsetSum _ (fun c _ =>
    integrable_finsetSum _ fun b _ => h c b)]
  congr 1
  exact Finset.sum_congr rfl fun c _ => (integral_finsetSum _ fun b _ => h c b).symm

variable (E : Expansion α) (ℓ : ℕ) (L : ι → Vertex α) (ext : List α)
    (K : X → Kernel α n) (μ : Measure X) (t : X → Fin n → ℝ)

/-- A degree outside the finite image makes no contribution. -/
lemma coefficient_zero (d : ι → γ) (q : γ)
    (h : ∀ choice : Fin n → ι, degree d choice ≠ q) :
    E.coefficient d q ℓ L ext K μ t = 0 := by
  simp [coefficient, h]

/-- If one ordered assignment survives, retain all its branch integrals. -/
lemma coefficient_singleton (d : ι → γ) (q : γ) (c : Fin n → ι)
    (h : (Finset.univ.filter (fun i : Fin n → ι => degree d i = q)) = {c}) :
    E.coefficient d q ℓ L ext K μ t =
      (n.factorial : ℂ)⁻¹ * ∑ b : Fin n → Branch,
        ∫ x, E.integrand ℓ ext (L ∘ c) (K x) b (t x) ∂μ := by
  rw [coefficient, h, Finset.sum_singleton]

/-- With positive coupling degrees there are at most q insertions.
This bound allows linear and constant vertices. -/
lemma coefficient_zero_of_positive {d : ι → ℕ} {q : ℕ}
    (hd : ∀ i, 0 < d i) (hn : q < n) :
    E.coefficient d q ℓ L ext K μ t = 0 := by
  apply E.coefficient_zero
  intro c hc
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => Nat.succ_le_of_lt (hd (c v)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.succ_eq_add_one, zero_add,
    mul_one] at h
  exact hn.not_ge (hc ▸ h : n ≤ q)

/-- With one unit of degree per insertion the only degree is n. -/
lemma coefficient_unit (q : ℕ) :
    E.coefficient (fun _ => 1) q ℓ L ext K μ t =
      if n = q then E.order ℓ L ext K μ t else 0 := by
  by_cases h : n = q <;> simp [coefficient, degree, order, h]

/-!
## B. Rescaling the interactions
-/

/-- Multiply a vertex by a constant, leaving its ordered fields intact. -/
def rescale (r : ℂ) (V : Vertex α) : Vertex α :=
  ⟨V.fields, fun b t => r * V.coefficient b t⟩

/-- Pull all coupling weights through the signed graph evaluation. -/
lemma integrand_rescale (r : Fin n → ℂ) (V : Fin n → Vertex α) (P : Kernel α n)
    (b : Fin n → Branch) (u : Fin n → ℝ) :
    E.integrand ℓ ext (fun v => rescale (r v) (V v)) P b u =
      (∏ v, r v) * E.integrand ℓ ext V P b u := by
  unfold integrand
  simp only [rescale]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Group all ordered choices by degree. The character χ may evaluate several
couplings at once, including setting any of them to zero. -/
lemma order_rescale (d : ι → γ) (χ : γ → ℂ) (h0 : χ 0 = 1)
    (hm : ∀ p q, χ (p + q) = χ p * χ q) :
    E.order ℓ (fun i => rescale (χ (d i)) (L i)) ext K μ t =
      ∑ q ∈ Finset.univ.image (degree (n := n) d), χ q * E.coefficient d q ℓ L ext K μ t := by
  have hχ (choice : Fin n → ι) (s : Finset (Fin n)) :
      χ (∑ v ∈ s, d (choice v)) = ∏ v ∈ s, χ (d (choice v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert v s hv ih => rw [Finset.sum_insert hv, Finset.prod_insert hv, hm, ih]
  unfold order coefficient
  simp_rw [mul_left_comm (χ _) (n.factorial : ℂ)⁻¹, ← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_image' _ fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.mp hi).2, degree, hχ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x =>
    (E.integrand_rescale ℓ ext (fun v => χ (d (i v))) (L ∘ i) (K x) b (t x)).symm)

/-- Recover the original expansion by adding all distinct degrees once. -/
lemma order_eq_sum_coefficient (d : ι → γ) :
    E.order ℓ L ext K μ t =
      ∑ q ∈ Finset.univ.image (degree (n := n) d), E.coefficient d q ℓ L ext K μ t := by
  simpa [rescale] using E.order_rescale ℓ L ext K μ t d (fun _ => 1) rfl (by simp)

/-!
## C. A single coupling
-/

/-- The exact polynomial at fixed insertion number. -/
def orderPolynomial (d : ι → ℕ) : Polynomial ℂ :=
  ∑ q ∈ Finset.univ.image (degree (n := n) d),
    Polynomial.monomial q (E.coefficient d q ℓ L ext K μ t)

/-- Every coefficient, including those outside the attainable degrees, is
computed by selecting vertex assignments of that degree. -/
lemma orderPolynomial_coeff (d : ι → ℕ) (q : ℕ) :
    (E.orderPolynomial ℓ L ext K μ t d).coeff q = E.coefficient d q ℓ L ext K μ t := by
  rw [orderPolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single q]
  · simp
  · intro p _ hp
    simp [hp]
  · intro h
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at h
    simp [E.coefficient_zero ℓ L ext K μ t d q h]

/-- Evaluating at λ assigns λ raised to the indicated power to each vertex. -/
lemma orderPolynomial_eval (d : ι → ℕ) (z : ℂ) :
    (E.orderPolynomial ℓ L ext K μ t d).eval z =
      E.order ℓ (fun i => rescale (z ^ d i) (L i)) ext K μ t := by
  rw [orderPolynomial, Polynomial.eval_finsetSum,
    E.order_rescale ℓ L ext K μ t d (fun m => z ^ m) (pow_zero _) (pow_add _)]
  exact Finset.sum_congr rfl fun q _ => by rw [Polynomial.eval_monomial, mul_comm]

end QFT.InIn.Expansion
