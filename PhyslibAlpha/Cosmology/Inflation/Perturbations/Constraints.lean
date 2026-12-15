/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Lapse and shift in scalar cosmological perturbations

Eliminate the two scalar constraints at nonzero spatial momentum.

## i. Overview

Work with one real Fourier coordinate in unitary gauge. The gradient
bilinear is k²ζ² and the Laplacian is −k². Time derivatives use cosmic time.
The total derivative is retained explicitly.

## ii. Key results

- `constraints` differentiates the density in the lapse and shift variables.
- `eliminate` recovers the scalar coefficients and the boundary term.
- `constant_tensor_coefficients` reduces both coefficients for constant tensor weight.

## iii. Table of contents

- A. Auxiliary fields
- B. Reduced action and boundary
- C. Einstein gravity

## iv. References

- Kobayashi, Yamaguchi and Yokoyama, [Generalized G-inflation](https://arxiv.org/pdf/1105.5723#page=9),
  Eqs. (4.24) and (4.29)–(4.33). [ref: kobayashi2011]
-/

@[expose] public noncomputable section
namespace Cosmology.Inflation.Perturbations.Constraints

/-!
## A. Auxiliary fields
-/

/-- Cosmic-time quadratic density for curvature q, velocity u, lapse perturbation
n and scalar shift β. The tensor coefficients are G and F. -/
def raw (a G F S Θ k q u n β : ℝ) :=
  a^3 * (-3*G*u^2 + F*k^2/a^2*q^2 + S*n^2 - 2*Θ*n*(-k^2*β/a^2) +
    2*G*u*(-k^2*β/a^2) + 6*Θ*n*u + 2*G*n*k^2/a^2*q)

/-- Both actual partial derivatives vanish. -/
def Stationary (a G F S Θ k q u n β : ℝ) :=
  deriv (fun x => raw a G F S Θ k q u x β) n = 0 ∧
  deriv (raw a G F S Θ k q u n) β = 0

variable {a k Θ : ℝ}

lemma constraints (ha : a ≠ 0) (hk : k ≠ 0) (G F S Θ q u n β : ℝ) :
    Stationary a G F S Θ k q u n β ↔
    S*n + Θ*k^2*β/a^2 + 3*Θ*u + G*k^2/a^2*q = 0 ∧ Θ*n - G*u = 0 := by
  have hn := hasDerivAt_id' n
  have hb := hasDerivAt_id' β
  have dn := (((((((hn.pow 2).const_mul S).const_add (-3*G*u^2 + F*k^2/a^2*q^2)).sub
    ((hn.const_mul (2*Θ)).mul_const (-k^2*β/a^2))).add_const (2*G*u*(-k^2*β/a^2))).add
    ((hn.const_mul (6*Θ)).mul_const u)).add
    ((((hn.const_mul (2*G)).mul_const (k^2)).div_const (a^2)).mul_const q)).const_mul (a^3)
  have d := (hb.const_mul (-k^2)).div_const (a^2)
  have db := (((((d.const_mul (2*Θ*n)).const_sub (-3*G*u^2 + F*k^2/a^2*q^2 + S*n^2)).add
    (d.const_mul (2*G*u))).add_const (6*Θ*n*u)).add_const
    (2*G*n*k^2/a^2*q)).const_mul (a^3)
  have en : HasDerivAt (fun x => raw a G F S Θ k q u x β)
      (2*a^3*(S*n + Θ*k^2*β/a^2 + 3*Θ*u + G*k^2/a^2*q)) n := by
    apply dn.congr_deriv
    ring
  have eb : HasDerivAt (raw a G F S Θ k q u n) (2*a*k^2*(Θ*n-G*u)) β := by
    apply db.congr_deriv
    field_simp
    ring
  rw [Stationary, en.deriv, eb.deriv]
  simp [ha, hk]

lemma solve (ha : a ≠ 0) (hk : k ≠ 0) (hΘ : Θ ≠ 0) (G F S q u n β : ℝ) :
    Stationary a G F S Θ k q u n β ↔
    n = G*u/Θ ∧ β = -a^2 / (Θ*k^2) * (S*(G*u/Θ) + 3*Θ*u + G*k^2/a^2*q) := by
  rw [constraints ha hk, and_comm, sub_eq_zero, mul_comm Θ n, ← eq_div_iff hΘ]
  apply and_congr_right
  intro hn
  rw [hn]
  field_simp
  constructor <;> intro h <;> linear_combination h

/-!
## B. Reduced action and boundary
-/

/-- Scalar kinetic coefficient. -/
def kinetic (G S Θ : ℝ) := 3*G + S*G^2/Θ^2

/-- Scalar gradient coefficient with d the time derivative of aG²/Θ. -/
def gradient (a F d : ℝ) := d/a - F

lemma eliminate (ha : a ≠ 0) (hk : k ≠ 0) (hΘ : Θ ≠ 0) {G F S n β u t d : ℝ}
    {q B : ℝ → ℝ} (hq : HasDerivAt q u t) (hb : HasDerivAt B d t)
    (hB : B t = a * G^2 / Θ) (hs : Stationary a G F S Θ k (q t) u n β) :
    raw a G F S Θ k (q t) u n β =
      a^3 * (kinetic G S Θ * u^2 - gradient a F d * k^2/a^2 * q t^2) +
      deriv (fun x => B x * k^2 * q x^2) t := by
  have hn := ((solve ha hk hΘ _ _ _ _ _ _ _).mp hs).1
  have hd : HasDerivAt (fun x => B x * k^2 * q x^2) _ t :=
    (hb.mul_const (k^2)).mul (hq.pow 2)
  rw [hd.deriv, hB, hn, raw, kinetic, gradient]
  field_simp
  ring

/-!
## C. Einstein gravity
-/

/-- For constant tensor weight P and mixing HP, the two reduced coefficients
agree when the lapse coefficient is (ε − 3)H²P and ε = −Ḣ/H². -/
lemma constant_tensor_coefficients {A H : ℝ → ℝ} {t ε P : ℝ}
    (ha : A t ≠ 0) (hh : H t ≠ 0) (hp : P ≠ 0)
    (da : HasDerivAt A (A t * H t) t) (dh : HasDerivAt H (-ε * (H t)^2) t) :
    kinetic P ((ε-3)*(H t)^2*P) (H t * P) = ε*P ∧
    gradient (A t) P (deriv (fun x => A x * P^2 / (H x * P)) t) = ε*P := by
  have hd := ((da.mul_const (P^2)).fun_div (dh.mul_const P) (mul_ne_zero hh hp)).deriv
  unfold kinetic gradient
  rw [hd]
  constructor <;> field_simp <;> ring

end Cosmology.Inflation.Perturbations.Constraints
