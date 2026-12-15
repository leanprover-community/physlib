/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import PhyslibAlpha.QFT.InIn.Mixed

/-!
# Independent transfer vertices

Factor a star diagram into mixed external propagators.

## i. Overview

A central interaction is linked to independent quadratic vertices.
The branch and time of each leaf may enter its own edge in any way,
including through contour ordering. All regulators are held fixed.

## ii. Key results

- `sum_integral_starIntegrand_eq_integral_prod_mixed` integrates out the leaves.
- `sum_integral_starIntegrand_eq_neg_two_mul_im` pairs the conjugate branches.

## iii. Table of contents

- A. The graph and its external legs
- B. Factorization
- C. Branch reversal
- D. Transfer with branch labels

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S2.SS3),
  Eqs. (21)–(25). [ref: wang2026]
-/

open MeasureTheory Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. The graph and its external legs
-/

variable {n : ℕ}

/-- Edge kernels indexed by the leg, central and leaf branches, and their times. -/
abbrev Legs (n : ℕ) := Fin n → Bool → Bool → ℝ → ℝ → ℂ

/-- Joint integrand for a contact interaction with n independent transfer vertices. -/
def starIntegrand (V : Center) (K : Legs n) (a : Bool) (b : Fin n → Bool)
    (p : ℝ × (Fin n → ℝ)) :=
  phase a * V a p.1 * ∏ j, phase (b j) * K j a (b j) p.1 (p.2 j)

/-!
## B. Factorization
-/

/-- At a fixed regulator, replace all 2^(n+1) branch assignments and the joint
time integral by two central integrals of products of mixed propagators.
For n=3 and n=4 this is the common reduction for the cubic and quartic graphs.
The leaf measure is a product. Each edge may encode its own time ordering. -/
lemma sum_integral_starIntegrand_eq_integral_prod_mixed (μ : Measure ℝ) [SigmaFinite μ]
    (ν : Fin n → Measure ℝ) [∀ j, SigmaFinite (ν j)] (V : Center) (K : Legs n)
    (h : ∀ a b, Integrable (starIntegrand V K a b) (μ.prod (Measure.pi ν))) :
    (∑ a : Bool, ∑ b : Fin n → Bool,
      ∫ p, starIntegrand V K a b p ∂(μ.prod (Measure.pi ν))) =
    ∑ a : Bool, ∫ x, phase a * V a x * ∏ j, mixed (ν j) (K j) a x ∂μ := by
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [integral_prod _ (h a _)]
  rw [← integral_finsetSum _ (fun b _ => (h a b).integral_prod_left)]
  apply integral_congr_ae
  filter_upwards with x
  let f := fun (j : Fin n) (b : Bool) (t : ℝ) => phase b * K j a b x t
  have e (b : Fin n → Bool) :
      (∫ y, starIntegrand V K a b (x, y) ∂Measure.pi ν) =
        phase a * V a x * ∏ j, ∫ t, f j (b j) t ∂ν j := by
    dsimp only [starIntegrand]
    rw [integral_const_mul]
    congr 1
    exact integral_fintype_prod_eq_prod (E := fun _ => ℝ) (fun j => f j (b j))
  simp_rw [e]
  rw [← Finset.mul_sum]
  exact congrArg (phase a * V a x * ·)
    (Fintype.prod_sum (κ := fun _ => Bool) (fun j b => ∫ t, f j b t ∂ν j)).symm

/-!
## C. Branch reversal
-/

/-- For a real Lagrangian the reduced forward amplitude determines the entire graph. -/
lemma sum_integral_starIntegrand_eq_neg_two_mul_im (μ : Measure ℝ) [SigmaFinite μ]
    (ν : Fin n → Measure ℝ) [∀ j, SigmaFinite (ν j)] (V : Center) (K : Legs n)
    (h : ∀ a b, Integrable (starIntegrand V K a b) (μ.prod (Measure.pi ν)))
    (hv : ∀ x, V false x = conj (V true x))
    (hk : ∀ j b x t, K j false (!b) x t = conj (K j true b x t)) :
    (∑ a : Bool, ∑ b : Fin n → Bool,
      ∫ p, starIntegrand V K a b p ∂(μ.prod (Measure.pi ν))) =
      ↑(-2 * (∫ x, V true x * ∏ j, mixed (ν j) (K j) true x ∂μ).im) := by
  rw [sum_integral_starIntegrand_eq_integral_prod_mixed μ ν V K h, Fintype.sum_bool]
  simp_rw [mul_assoc, integral_const_mul, hv, fun j => mixed_flip (ν j) (K j) (hk j),
    ← map_prod, ← map_mul, integral_conj]
  exact phase_pair _

/-!
## D. Transfer with branch labels
-/

namespace Contour

/-- The central vertex and its independent transfer vertices, including all phases. -/
def starIntegrand (V : Center) (K : Fin n → Line) (a : Branch) (b : Fin n → Branch)
    (p : ℝ × (Fin n → ℝ)) :=
  a.phase * V a p.1 * ∏ j, (b j).phase * K j a (b j) p.1 (p.2 j)

/-- Integrated star with a separately chosen measure for each leaf. -/
def star (μ : Measure ℝ) (ν : Fin n → Measure ℝ) (V : Center) (K : Fin n → Line) : ℂ :=
  ∑ a : Branch, ∑ b : Fin n → Branch,
    ∫ p, starIntegrand V K a b p ∂μ.prod (Measure.pi ν)

/-- Factor independent leaf integrations into a product of mixed propagators. -/
lemma star_eq_prod_mixed (μ : Measure ℝ) [SigmaFinite μ]
    (ν : Fin n → Measure ℝ) [∀ j, SigmaFinite (ν j)] (V : Center) (K : Fin n → Line)
    (h : ∀ a b, Integrable (starIntegrand V K a b) (μ.prod (Measure.pi ν))) :
    star μ ν V K = ∑ a : Branch, ∫ x, a.phase * V a x * ∏ j, mixed (ν j) (K j) a x ∂μ := by
  simp only [star, mixed_eq]
  rw [← Equiv.sum_comp Branch.equivBool.symm, ← Equiv.sum_comp Branch.equivBool.symm
    (fun a => ∫ x, a.phase * V a x * ∏ j,
      InIn.mixed (ν j) (fun i k => K j ⟨i⟩ ⟨k⟩) a.isForward x ∂μ)]
  refine Eq.trans ?_ (sum_integral_starIntegrand_eq_integral_prod_mixed μ ν
    (V ∘ Branch.mk) (fun j a b => K j ⟨a⟩ ⟨b⟩) (fun a b => h ⟨a⟩ (Branch.mk ∘ b)))
  apply Finset.sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) Branch.equivBool.symm)]
  rfl

/-- For a reversal-symmetric star only the forward central integral is needed. -/
lemma star_eq_im (μ : Measure ℝ) [SigmaFinite μ]
    (ν : Fin n → Measure ℝ) [∀ j, SigmaFinite (ν j)] (V : Center) (K : Fin n → Line)
    (h : ∀ a b, Integrable (starIntegrand V K a b) (μ.prod (Measure.pi ν)))
    (hv : ∀ x, V .backward x = conj (V .forward x))
    (hk : ∀ j b x t, K j .backward b.flip x t = conj (K j .forward b x t)) :
    star μ ν V K =
      ↑(-2 * (∫ x, V .forward x * ∏ j, mixed (ν j) (K j) .forward x ∂μ).im) := by
  rw [star_eq_prod_mixed μ ν V K h, Branch.sum_eq]
  simp_rw [mul_assoc, integral_const_mul, hv, fun j => mixed_flip (ν j) (K j) (hk j),
    ← map_prod, ← map_mul, integral_conj]
  exact phase_pair _

end Contour

end QFT.InIn
