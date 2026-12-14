/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# Time-dependent quadratic scalar actions

Derive the canonical momenta and equations of motion for coupled scalar fields.

## i. Overview

At a fixed wavenumber, extend the real quadratic Lagrangian to complex mode
amplitudes by bilinearity. The kinetic matrix K and the position matrix Ω
are symmetric. The velocity mixing B can be arbitrary. Its antisymmetric
part contributes to the velocity term, while its time derivative multiplies
the fields. The equations also apply when K is singular.

## ii. Key results

- `Action` specifies the three time-dependent matrices in the Lagrangian `density`.
- `hasDerivAt_density` gives the first variation along arbitrary field and velocity directions.
- `partials` computes `momentum` and `force` by differentiating with respect to v and q.
- `euler_iff` expresses the `Euler` equations as q′ = v and p′ = Bᵀv − Ωq, with p = Kv + Bq.
- `second_order` gives Kv′ + (K′ + B − Bᵀ)v + (B′ + Ω)q = 0.

## iii. Table of contents

- A. Quadratic density and gradients
- B. Equations of motion

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong
  Mixing](https://arxiv.org/html/2607.14891v2#S2), Sec. 2. [ref: wang2026]
-/

open Complex
@[expose] public noncomputable section
namespace QFT.Quadratic

/-!
## A. Quadratic density and gradients
-/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Field amplitudes indexed by species. -/
abbrev Row (ι : Type) := ι → ℂ

/-- A trajectory of all fields. -/
abbrev Path (ι : Type) := ℝ → Row ι

/-- Coefficients of a quadratic density in one Fourier sector. -/
structure Action (ι : Type) where
  /-- Kinetic coefficients. -/
  K : ℝ → ι → ι → ℂ
  /-- Velocity-position coefficients. -/
  B : ℝ → ι → ι → ℂ
  /-- Position coefficients, including gradients. -/
  Ω : ℝ → ι → ι → ℂ
  /-- Symmetry of the kinetic term. -/
  kin : ∀ t i j, K t i j = K t j i
  /-- Symmetry of the position term. -/
  pot : ∀ t i j, Ω t i j = Ω t j i

/-- Bilinear matrix contraction, extended without conjugation. -/
def form (A : ι → ι → ℂ) (x y : Row ι) := ∑ i, ∑ j, x i * A i j * y j

omit [DecidableEq ι] in
private lemma hasDerivAt_form (A : ι → ι → ℂ) (x y u v : Row ι) :
    HasDerivAt (fun z : ℂ => form A (fun i => x i + z * u i) (fun i => y i + z * v i))
      (form A u y + form A x v) 0 := by
  unfold form
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  simpa using! (((((hasDerivAt_id' (0:ℂ)).mul_const (u i)).const_add (x i)).mul_const
    (A i j)).mul (((hasDerivAt_id' (0:ℂ)).mul_const (v j)).const_add (y j)))

/-- The Fourier Lagrangian ½ vᵀKv + vᵀBq − ½ qᵀΩq. -/
def density (L : Action ι) (t : ℝ) (q v : Row ι) :=
  form (L.K t) v v / 2 + form (L.B t) v q - form (L.Ω t) q q / 2

omit [DecidableEq ι] in
/-- First variation of the density at fixed time, varying both position and velocity. -/
lemma hasDerivAt_density (L : Action ι) (t : ℝ) (q v a b : Row ι) :
    HasDerivAt (fun z : ℂ => density L t (fun i => q i + z * a i) (fun i => v i + z * b i))
      ((form (L.K t) b v + form (L.K t) v b) / 2 +
        (form (L.B t) b q + form (L.B t) v a) -
        (form (L.Ω t) a q + form (L.Ω t) q a) / 2) 0 :=
  (((hasDerivAt_form (L.K t) v v b b).div_const 2).add
    (hasDerivAt_form (L.B t) v q b a)).sub ((hasDerivAt_form (L.Ω t) q q a a).div_const 2)

/-- Coordinate basis vector. -/
def axis (i : ι) : Row ι := fun j => if j = i then 1 else 0

/-- Directional derivative along field i. -/
def partialAt (f : Row ι → ℂ) (x : Row ι) (i : ι) :=
  deriv (fun z : ℂ => f (fun j => x j + z * axis i j)) 0

/-- Momentum of the Fourier sector. -/
def momentum (L : Action ι) (t : ℝ) (q v : Row ι) (i : ι) :=
  ∑ j, (L.K t i j * v j + L.B t i j * q j)

/-- Position gradient of the Fourier sector. -/
def force (L : Action ι) (t : ℝ) (q v : Row ι) (i : ι) :=
  ∑ j, (L.B t j i * v j - L.Ω t i j * q j)

/-- Differentiating the density gives p = Kv + Bq and ∂L/∂q = Bᵀv − Ωq. -/
lemma partials (L : Action ι) (t : ℝ) (q v : Row ι) (i : ι) :
    partialAt (density L t q) v i = momentum L t q v i ∧
    partialAt (fun x => density L t x v) q i = force L t q v i := by
  have hk : form (L.K t) v (axis i) = form (L.K t) (axis i) v := by
    simp [form, axis, mul_comm, L.kin t _ i]
  have hp : form (L.Ω t) q (axis i) = form (L.Ω t) (axis i) q := by
    simp [form, axis, mul_comm, L.pot t _ i]
  constructor
  · have hd := (hasDerivAt_density L t q v 0 (axis i)).deriv
    simp only [Pi.zero_apply, mul_zero, add_zero, hk] at hd
    refine hd.trans ?_
    simp [form, axis, momentum, Finset.sum_add_distrib]
  · have hd := (hasDerivAt_density L t q v (axis i) 0).deriv
    simp only [Pi.zero_apply, mul_zero, add_zero, hp] at hd
    refine hd.trans ?_
    simp [form, axis, force, Finset.sum_sub_distrib, mul_comm]

/-!
## B. Equations of motion
-/

/-- The Euler–Lagrange equation expressed through actual partial derivatives. -/
def Euler (L : Action ι) (q v : Path ι) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => q s i) (v t i) t ∧
    HasDerivAt (fun s => partialAt (density L s (q s)) (v s) i)
      (partialAt (fun x => density L t x (v t)) (q t) i) t

lemma euler_iff (L : Action ι) (q v : Path ι) (t : ℝ) :
    Euler L q v t ↔ ∀ i, HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => momentum L s (q s) (v s) i) (force L t (q t) (v t) i) t := by
  simp only [Euler, (partials _ _ _ _ _).1, (partials _ _ _ _ _).2]

/-- K v′ + (K′ + B − Bᵀ) v + (B′ + Ω) q = 0 componentwise.
Along an Euler–Lagrange trajectory on an open interval, v′ is q″. -/
lemma second_order {L : Action ι} {q v : Path ι} {t : ℝ}
    {a : Row ι} {dK dB : ι → ι → ℂ} (h : Euler L q v t)
    (ha : ∀ i, HasDerivAt (fun s => v s i) (a i) t)
    (hk : ∀ i j, HasDerivAt (fun s => L.K s i j) (dK i j) t)
    (hb : ∀ i j, HasDerivAt (fun s => L.B s i j) (dB i j) t) (i : ι) :
    ∑ j, (L.K t i j * a j + (dK i j + L.B t i j - L.B t j i) * v t j +
      (dB i j + L.Ω t i j) * q t j) = 0 := by
  have he := (euler_iff _ _ _ _).mp h
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j s => L.K s i j * v s j + L.B s i j * q s j)
    (fun j _ => ((hk i j).mul (ha j)).add ((hb i j).mul (he j).1))
  have eq := hd.unique (he i).2
  rw [← sub_eq_zero, force, ← Finset.sum_sub_distrib] at eq
  apply Eq.trans _ eq
  exact Finset.sum_congr rfl fun j _ => by ring

end QFT.Quadratic
