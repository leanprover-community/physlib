/-
Copyright (c) 2026 Rithwik Ranganathan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rithwik Ranganathan
-/
module

public import Physlib.ClassicalMechanics.HamiltonianMechanics.HamiltonsEquations
public import Physlib.Mathematics.Calculus.Gradient
public import Physlib.Mathematics.KroneckerDelta.Basic
/-!

# The Poisson bracket

The Poisson bracket of phase-space observables and their Hamiltonian time evolution.

## i. Overview

The Poisson bracket packages, into a single antisymmetric bilinear operation on phase-space
functions, the way an observable evolves along a Hamiltonian flow. Following the convention of
`hamiltonEqOp` in `HamiltonsEquations.lean`, a phase-space function is a function `f : X → X → ℝ`
read as `f p q` for `p` a momentum and `q` a position, both valued in a real inner product space
`X`. The bracket of two such functions is

$$\{f, g\} := \left\langle \frac{\partial f}{\partial q}, \frac{\partial g}{\partial p}
  \right\rangle - \left\langle \frac{\partial f}{\partial p}, \frac{\partial g}{\partial q}
  \right\rangle,$$

built from the same currying-and-`gradient` idiom `hamiltonEqOp` already uses to express partial
derivatives on phase space.

## ii. Key results

- `poissonBracket` : the Poisson bracket of two phase-space functions.
- `poissonBracket_eq_of_hasGradientAt` : computes the bracket from known partial gradients.
- `poissonBracket_antisymm` : the bracket is antisymmetric.
- `poissonBracket_self` : every observable Poisson-commutes with itself.
- `poissonBracket_position_momentum`, `poissonBracket_position_position`,
  `poissonBracket_momentum_momentum` : the canonical bracket relations for Euclidean coordinates.
- `poissonBracket_add_left`, `poissonBracket_add_right`, `poissonBracket_const_mul_left`,
  `poissonBracket_const_mul_right` : the bracket is bilinear, that is additive and homogeneous in
  each argument.
- `poissonBracket_mul_left`, `poissonBracket_mul_right` : the bracket satisfies the Leibniz rule
  in each argument.
- `deriv_comp_eq_inner_gradient_add` : the time derivative of a phase-space function composed with
  a trajectory is the sum of its gradients paired with the trajectory's velocities.
- `deriv_comp_eq_poissonBracket` : along a solution of Hamilton's equations, the time derivative of
  an observable is its Poisson bracket with the Hamiltonian.
- `hasDerivAt_comp_eq_poissonBracket` gives the same identity at a single real time.
- `observable_eq_of_poissonBracket_eq_zero` gives conservation on a time interval.
- `hamiltonian_eq_along_trajectory` : a time-independent Hamiltonian is conserved along its
  trajectories (conservation of energy).

## iii. Table of contents

- A. The definition of the Poisson bracket
- B. Antisymmetry
- C. Bilinearity
- D. The Leibniz rule
- E. Time evolution along a Hamiltonian flow
  - E.1. The chain rule for a phase-space function along a trajectory
  - E.2. Time evolution as the Poisson bracket with the Hamiltonian
- F. Canonical coordinate relations

## iv. References

* G. J. Sussman and J. Wisdom, "Structure and Interpretation of Classical Mechanics", Section 3.2.
  <https://groups.csail.mit.edu/mac/users/gjs/6946/sicm-html/book-Z-H-37.html>.
  [ref: sussman_wisdom_sicm]
-/

@[expose] public section

open InnerProductSpace KroneckerDelta Time

namespace ClassicalMechanics

variable {X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

TODO "Add the Jacobi identity for `poissonBracket`."

/-!

## A. The definition of the Poisson bracket

-/

/-- The Poisson bracket of two phase-space functions `f g : X → X → ℝ`, each read as `f p q` for
a momentum `p` and a position `q`, at a point `(p, q)` of phase space. -/
noncomputable def poissonBracket (f g : X → X → ℝ) (p q : X) : ℝ :=
  ⟪gradient (fun q' => f p q') q, gradient (fun p' => g p' q) p⟫_ℝ -
  ⟪gradient (fun p' => f p' q) p, gradient (fun q' => g p q') q⟫_ℝ

/-- The Poisson bracket of two phase-space functions whose partial gradients at `(p, q)` are
known. -/
lemma poissonBracket_eq_of_hasGradientAt {f g : X → X → ℝ} {p q fp fq gp gq : X}
    (hfp : HasGradientAt (fun p' => f p' q) fp p) (hfq : HasGradientAt (fun q' => f p q') fq q)
    (hgp : HasGradientAt (fun p' => g p' q) gp p) (hgq : HasGradientAt (fun q' => g p q') gq q) :
    poissonBracket f g p q = ⟪fq, gp⟫_ℝ - ⟪fp, gq⟫_ℝ := by
  rw [poissonBracket, hfq.gradient, hgp.gradient, hfp.gradient, hgq.gradient]

/-!

## B. Antisymmetry

-/

/-- The Poisson bracket is antisymmetric. -/
lemma poissonBracket_antisymm (f g : X → X → ℝ) (p q : X) :
    poissonBracket f g p q = -poissonBracket g f p q := by
  simp only [poissonBracket, neg_sub]
  rw [real_inner_comm (gradient (fun p' => g p' q) p) (gradient (fun q' => f p q') q),
    real_inner_comm (gradient (fun q' => g p q') q) (gradient (fun p' => f p' q) p)]

/-- The Poisson bracket of a phase-space function with itself vanishes. -/
lemma poissonBracket_self (f : X → X → ℝ) (p q : X) : poissonBracket f f p q = 0 := by
  have h := poissonBracket_antisymm f f p q
  linarith

/-!

## C. Bilinearity

The bracket is additive and homogeneous under scaling by a constant in each argument. We prove
this for the first argument; the second-argument versions follow from `poissonBracket_antisymm`.

-/

/-- The Poisson bracket is additive in its first argument, for functions differentiable in both
phase-space directions. -/
lemma poissonBracket_add_left (f₁ f₂ g : X → X → ℝ) (p q : X)
    (hf₁p : DifferentiableAt ℝ (fun p' => f₁ p' q) p)
    (hf₂p : DifferentiableAt ℝ (fun p' => f₂ p' q) p)
    (hf₁q : DifferentiableAt ℝ (fun q' => f₁ p q') q)
    (hf₂q : DifferentiableAt ℝ (fun q' => f₂ p q') q) :
    poissonBracket (fun p' q' => f₁ p' q' + f₂ p' q') g p q =
      poissonBracket f₁ g p q + poissonBracket f₂ g p q := by
  simp only [poissonBracket]
  rw [gradient_add hf₁q hf₂q, gradient_add hf₁p hf₂p, inner_add_left, inner_add_left]
  ring

/-- The Poisson bracket is homogeneous of degree one in its first argument, for a function
differentiable in both phase-space directions. -/
lemma poissonBracket_const_mul_left (c : ℝ) (f g : X → X → ℝ) (p q : X)
    (hfp : DifferentiableAt ℝ (fun p' => f p' q) p)
    (hfq : DifferentiableAt ℝ (fun q' => f p q') q) :
    poissonBracket (fun p' q' => c * f p' q') g p q = c * poissonBracket f g p q := by
  simp only [poissonBracket]
  rw [gradient_const_mul c hfq, gradient_const_mul c hfp, inner_smul_left, inner_smul_left]
  simp [mul_sub]

/-- The Poisson bracket is additive in its second argument. -/
lemma poissonBracket_add_right (f g₁ g₂ : X → X → ℝ) (p q : X)
    (hg₁p : DifferentiableAt ℝ (fun p' => g₁ p' q) p)
    (hg₂p : DifferentiableAt ℝ (fun p' => g₂ p' q) p)
    (hg₁q : DifferentiableAt ℝ (fun q' => g₁ p q') q)
    (hg₂q : DifferentiableAt ℝ (fun q' => g₂ p q') q) :
    poissonBracket f (fun p' q' => g₁ p' q' + g₂ p' q') p q =
      poissonBracket f g₁ p q + poissonBracket f g₂ p q := by
  rw [poissonBracket_antisymm f, poissonBracket_add_left g₁ g₂ f p q hg₁p hg₂p hg₁q hg₂q,
    poissonBracket_antisymm g₁ f, poissonBracket_antisymm g₂ f]
  ring

/-- The Poisson bracket is homogeneous of degree one in its second argument. -/
lemma poissonBracket_const_mul_right (c : ℝ) (f g : X → X → ℝ) (p q : X)
    (hgp : DifferentiableAt ℝ (fun p' => g p' q) p)
    (hgq : DifferentiableAt ℝ (fun q' => g p q') q) :
    poissonBracket f (fun p' q' => c * g p' q') p q = c * poissonBracket f g p q := by
  rw [poissonBracket_antisymm f, poissonBracket_const_mul_left c g f p q hgp hgq,
    poissonBracket_antisymm g f]
  ring

/-!

## D. The Leibniz rule

-/

/-- The Poisson bracket satisfies the Leibniz rule in its first argument. -/
lemma poissonBracket_mul_left (f₁ f₂ g : X → X → ℝ) (p q : X)
    (hf₁p : DifferentiableAt ℝ (fun p' => f₁ p' q) p)
    (hf₂p : DifferentiableAt ℝ (fun p' => f₂ p' q) p)
    (hf₁q : DifferentiableAt ℝ (fun q' => f₁ p q') q)
    (hf₂q : DifferentiableAt ℝ (fun q' => f₂ p q') q) :
    poissonBracket (fun p' q' => f₁ p' q' * f₂ p' q') g p q =
      poissonBracket f₁ g p q * f₂ p q + f₁ p q * poissonBracket f₂ g p q := by
  simp only [poissonBracket]
  rw [(hf₁q.hasGradientAt.mul hf₂q.hasGradientAt).gradient,
    (hf₁p.hasGradientAt.mul hf₂p.hasGradientAt).gradient]
  simp only [inner_add_left, real_inner_smul_left]
  ring

/-- The Poisson bracket satisfies the Leibniz rule in its second argument. -/
lemma poissonBracket_mul_right (f g₁ g₂ : X → X → ℝ) (p q : X)
    (hg₁p : DifferentiableAt ℝ (fun p' => g₁ p' q) p)
    (hg₂p : DifferentiableAt ℝ (fun p' => g₂ p' q) p)
    (hg₁q : DifferentiableAt ℝ (fun q' => g₁ p q') q)
    (hg₂q : DifferentiableAt ℝ (fun q' => g₂ p q') q) :
    poissonBracket f (fun p' q' => g₁ p' q' * g₂ p' q') p q =
      poissonBracket f g₁ p q * g₂ p q + g₁ p q * poissonBracket f g₂ p q := by
  rw [poissonBracket_antisymm f, poissonBracket_mul_left g₁ g₂ f p q hg₁p hg₂p hg₁q hg₂q,
    poissonBracket_antisymm g₁ f, poissonBracket_antisymm g₂ f]
  ring

/-!

## E. Time evolution along a Hamiltonian flow

-/

/-!

### E.1. The chain rule for a phase-space function along a trajectory

-/

/-- The time derivative of a phase-space function `f` composed with trajectories `p q : Time → X`
is the sum of the gradients of `f` paired with the velocities `∂ₜ p` and `∂ₜ q`. -/
lemma deriv_comp_eq_inner_gradient_add (f : X → X → ℝ) (p q : Time → X) (t : Time)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p t, q t)) :
    ∂ₜ (fun t => f (p t) (q t)) t =
      ⟪gradient (fun p' => f p' (q t)) (p t), ∂ₜ p t⟫_ℝ +
      ⟪gradient (fun q' => f (p t) q') (q t), ∂ₜ q t⟫_ℝ := by
  have hF : HasFDerivAt (fun t => f (p t) (q t))
      ((fderiv ℝ (Function.uncurry f) (p t, q t)).comp ((fderiv ℝ p t).prod (fderiv ℝ q t))) t :=
    HasFDerivAt.comp (f := fun t => (p t, q t)) t hf.hasFDerivAt
      (hp.hasFDerivAt.prodMk hq.hasFDerivAt)
  rw [Time.deriv_eq, hF.fderiv]
  have hchain := fderiv_uncurry f (p t, q t) (∂ₜ p t, ∂ₜ q t) hf
  change (fderiv ℝ (Function.uncurry f) (p t, q t)) _ = _ at hchain
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ← Time.deriv_eq, inner_gradient_left] using hchain

/-!

### E.2. Time evolution as the Poisson bracket with the Hamiltonian

-/

/-- Along a solution of Hamilton's equations for a Hamiltonian `H`, the time derivative of a
phase-space observable `f` is its Poisson bracket with `H t`. -/
theorem deriv_comp_eq_poissonBracket (H : Time → X → X → ℝ) (p q : Time → X) (f : X → X → ℝ)
    (t : Time) (heq : hamiltonEqOp H p q = 0)
    (hp : DifferentiableAt ℝ p t) (hq : DifferentiableAt ℝ q t)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p t, q t)) :
    ∂ₜ (fun t => f (p t) (q t)) t = poissonBracket f (H t) (p t) (q t) := by
  obtain ⟨hq', hp'⟩ := (hamiltonEqOp_eq_zero_iff_hamiltons_equations H p q).mp heq
  rw [deriv_comp_eq_inner_gradient_add f p q t hp hq hf, hq' t, hp' t, inner_neg_right]
  unfold poissonBracket
  ring

/-- The Poisson bracket gives the derivative of an observable at a real time where the
position and momentum derivatives satisfy Hamilton's equations. -/
lemma hasDerivAt_comp_eq_poissonBracket (H f : X → X → ℝ) {p q : ℝ → X} {t : ℝ}
    (hp : HasDerivAt p (-gradient (fun p' => H (p t) p') (q t)) t)
    (hq : HasDerivAt q (gradient (fun q' => H q' (q t)) (p t)) t)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p t, q t)) :
    HasDerivAt (fun s => f (p s) (q s)) (poissonBracket f H (p t) (q t)) t := by
  have hpq : HasDerivAt (fun s => (p s, q s))
      (-gradient (fun q' => H (p t) q') (q t), gradient (fun p' => H p' (q t)) (p t)) t :=
    by simpa [ContinuousLinearMap.prod_apply] using
      (hp.hasFDerivAt.prodMk hq.hasFDerivAt).hasDerivAt
  have hd := hf.hasFDerivAt.comp_hasDerivAt t hpq
  have hbr := fderiv_uncurry f (p t, q t)
    (-gradient (fun q' => H (p t) q') (q t), gradient (fun p' => H p' (q t)) (p t)) hf
  change (fderiv ℝ (Function.uncurry f) (p t, q t)) _ = _ at hbr
  rw [hbr, ← inner_gradient_left, ← inner_gradient_left, inner_neg_right,
    neg_add_eq_sub, ← poissonBracket] at hd
  exact hd

/-- A time-independent observable takes the same value at any two times in an interval
where the trajectory satisfies Hamilton's equations and the observable Poisson-commutes
with the possibly time-dependent Hamiltonian along the trajectory. -/
lemma observable_eq_of_poissonBracket_eq_zero (H : ℝ → X → X → ℝ) {p q : ℝ → X}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hp : ∀ t ∈ s, HasDerivAt p (-gradient (fun q' => H t (p t) q') (q t)) t)
    (hq : ∀ t ∈ s, HasDerivAt q (gradient (fun p' => H t p' (q t)) (p t)) t)
    (f : X → X → ℝ) (hf : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry f) (p t, q t))
    (hbr : ∀ t ∈ s, poissonBracket f (H t) (p t) (q t) = 0)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) : f (p t₁) (q t₁) = f (p t₂) (q t₂) := by
  have hd t (ht : t ∈ s) : HasDerivAt (fun u => f (p u) (q u)) 0 t := by
    simpa only [hbr t ht] using
      hasDerivAt_comp_eq_poissonBracket (H t) f (hp t ht) (hq t ht) (hf t ht)
  have bound := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht => (hd t ht).hasDerivWithinAt) (fun _ _ => (norm_zero (E := ℝ)).le) h₂ h₁
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using bound

/-- Conservation of energy: a time-independent Hamiltonian `H` takes the same value at any two
times in an interval where the trajectory satisfies Hamilton's equations for `H`, since `H`
Poisson-commutes with itself. -/
lemma hamiltonian_eq_along_trajectory (H : X → X → ℝ) {p q : ℝ → X} {s : Set ℝ}
    (hs : Convex ℝ s)
    (hp : ∀ t ∈ s, HasDerivAt p (-gradient (fun q' => H (p t) q') (q t)) t)
    (hq : ∀ t ∈ s, HasDerivAt q (gradient (fun p' => H p' (q t)) (p t)) t)
    (hH : ∀ t ∈ s, DifferentiableAt ℝ (Function.uncurry H) (p t, q t))
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) : H (p t₁) (q t₁) = H (p t₂) (q t₂) :=
  observable_eq_of_poissonBracket_eq_zero (fun _ => H) hs hp hq H hH
    (fun _ _ => poissonBracket_self H _ _) h₁ h₂

/-!

## F. Canonical coordinate relations

For Euclidean phase space, position and momentum coordinates satisfy
`{qᵢ, pⱼ} = δᵢⱼ`, while brackets between two position coordinates or two momentum coordinates
vanish.
The argument order remains momentum first, position second, as in `poissonBracket`.

-/

/-- The Poisson bracket of a position coordinate with a momentum coordinate is the Kronecker
delta. -/
@[simp]
lemma poissonBracket_position_momentum {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (fun _ q => q i) (fun p _ => p j) p q = δ[i,j] := by
  simp [poissonBracket, gradient_coord, gradient_fun_const, EuclideanSpace.inner_single_left,
    PiLp.single_apply, kroneckerDelta, eq_comm]

/-- The Poisson bracket of two position coordinates vanishes. -/
@[simp]
lemma poissonBracket_position_position {ι : Type*} [Fintype ι] (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (fun _ q => q i) (fun _ q => q j) p q = 0 := by
  simp [poissonBracket, gradient_fun_const]

/-- The Poisson bracket of two momentum coordinates vanishes. -/
@[simp]
lemma poissonBracket_momentum_momentum {ι : Type*} [Fintype ι] (i j : ι)
    (p q : EuclideanSpace ℝ ι) :
    poissonBracket (fun p _ => p i) (fun p _ => p j) p q = 0 := by
  simp [poissonBracket, gradient_fun_const]

end ClassicalMechanics
