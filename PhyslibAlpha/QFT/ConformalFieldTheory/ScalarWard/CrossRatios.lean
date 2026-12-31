/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

import Mathlib.Analysis.ODE.ExistUnique
public import PhyslibAlpha.QFT.ConformalFieldTheory.ScalarWard.ThreePoint

/-!
# Cross ratios and the scalar four-point prefactor

The two cross ratios have zero weights and the prefactor carries all four scaling dimensions.

## i. Overview

We use squared Euclidean distances in a fixed length unit. We write the two real cross ratios
as products of two-point functions to obtain their Ward identities by the product rule.
The complex-valued functions `crossU` and `crossV` agree with the two entries of `crossRatios`
at distinct insertions. All values assigned at collisions are immaterial.

A convenient choice of prefactor combines a three-point function for the first three
insertions and a two-point function for the last two. The weight of the last point is
subtracted from that of the third in the three-point factor. For identical dimensions
this gives the product of the two-point functions for the first and last pairs.

The converse follows by integrating each generator locally. Along such a curve the cross
ratios are constant, so only the prefactor needs to be differentiated.

## ii. Key results

- `crossU_ward` and `crossV_ward` give the Ward identities for each cross ratio.
- `fourPointPrefactor_ward` works for arbitrary complex weights in all dimensions.
- `WardOnSeparated.fourPoint_reduced` removes the four weights from a solution.
- `fourPoint_factor_unique` gives uniqueness on the image of the chosen invariants.
- `WardAt.of_local_factor` only requires differentiability of the resulting correlator.

## iii. Table of contents

- A. Pair factors and cross ratios
- B. Squared distances
- C. The conformal prefactor
- D. Reduction to zero weights
- E. The converse by local integral curves

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Section 5.1, Eqs. (66)–(68) and Exercise 5.3](https://arxiv.org/pdf/1602.07982#page=23).
  [ref: SimmonsDuffin:2016gjk]
-/

@[expose] public section

noncomputable section

namespace ConformalFieldTheory.ScalarWard

variable {n d : ℕ}

/-!
## A. Pair factors and cross ratios
-/

/-- A squared separation raised to the power −μ. -/
def pairFactor (i j : Fin n) (μ : ℂ) : (Fin n → Fin d → ℝ) → ℂ :=
  twoPointPowerLaw μ ∘ selectPoints ![i, j]

lemma pairFactor_ward (i j : Fin n) (h : i ≠ j) (μ : ℂ) :
    WardOnSeparated (slotWeights ![i, j] (fun _ => μ)) (pairFactor (d := d) i j μ) :=
  (twoPointPowerLaw_ward μ).pullback (ι := ![i, j])
    (by simp [Function.Injective, Fin.forall_fin_two, h, Ne.symm h])

/-- u = x₀₁² x₂₃² / (x₀₂² x₁₃²). -/
def crossU : (Fin 4 → Fin d → ℝ) → ℂ :=
  pairFactor 0 1 (-1) * pairFactor 2 3 (-1) * pairFactor 0 2 1 * pairFactor 1 3 1

/-- v = x₀₃² x₁₂² / (x₀₂² x₁₃²). -/
def crossV : (Fin 4 → Fin d → ℝ) → ℂ :=
  pairFactor 0 3 (-1) * pairFactor 1 2 (-1) * pairFactor 0 2 1 * pairFactor 1 3 1

lemma crossU_ward : WardOnSeparated 0 (crossU (d := d)) := by
  intro x hx
  have pair (i j : Fin 4) (h : i ≠ j) (μ : ℂ) := pairFactor_ward i j h μ x hx
  rw [crossU]
  convert (((pair 0 1 (by decide) (-1)).mul (pair 2 3 (by decide) (-1))).mul
    (pair 0 2 (by decide) 1)).mul (pair 1 3 (by decide) 1) using 1
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, slotWeights, Fin.sum_univ_two]
  fin_cases i <;> simp

lemma crossV_ward : WardOnSeparated 0 (crossV (d := d)) := by
  intro x hx
  have pair (i j : Fin 4) (h : i ≠ j) (μ : ℂ) := pairFactor_ward i j h μ x hx
  rw [crossV]
  convert (((pair 0 3 (by decide) (-1)).mul (pair 1 2 (by decide) (-1))).mul
    (pair 0 2 (by decide) 1)).mul (pair 1 3 (by decide) 1) using 1
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, slotWeights, Fin.sum_univ_two]
  fin_cases i <;> simp

/-!
## B. Squared distances
-/

/-- Squared Euclidean distance in a configuration with any number of slots. -/
def squaredDistance (x : Fin n → Fin d → ℝ) (i j : Fin n) := dotProduct (x i - x j) (x i - x j)

lemma pairFactor_squaredDistance {x : Fin n → Fin d → ℝ} (hx : Function.Injective x)
    (i j : Fin n) (hij : i ≠ j) :
    pairFactor i j (-1) x = (squaredDistance x i j : ℂ) ∧
    pairFactor i j 1 x = (squaredDistance x i j : ℂ)⁻¹ := by
  have hd : 0 < squaredDistance x i j :=
    squaredSeparation_pos (x := ![x i, x j]) (hx.ne hij)
  have hn : squaredSeparation (selectPoints ![i, j] x) = squaredDistance x i j := rfl
  have he : Complex.exp (Real.log (squaredDistance x i j) : ℂ) = (squaredDistance x i j : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hd]
  simp [pairFactor, twoPointPowerLaw, hn, he, Complex.exp_neg]

/-- On separated points the exponential definitions agree with the usual
ratios of products of squared Euclidean distances. -/
lemma cross_ratios {x : Fin 4 → Fin d → ℝ} (hx : Function.Injective x) :
    crossU x = ((squaredDistance x 0 1 * squaredDistance x 2 3 : ℝ) : ℂ) /
      ((squaredDistance x 0 2 * squaredDistance x 1 3 : ℝ) : ℂ) ∧
    crossV x = ((squaredDistance x 0 3 * squaredDistance x 1 2 : ℝ) : ℂ) /
      ((squaredDistance x 0 2 * squaredDistance x 1 3 : ℝ) : ℂ) := by
  simp only [crossU, crossV, Pi.mul_apply, (pairFactor_squaredDistance hx 0 1 (by decide)).1,
    (pairFactor_squaredDistance hx 2 3 (by decide)).1,
    (pairFactor_squaredDistance hx 0 2 (by decide)).2,
    (pairFactor_squaredDistance hx 1 3 (by decide)).2,
    (pairFactor_squaredDistance hx 0 3 (by decide)).1,
    (pairFactor_squaredDistance hx 1 2 (by decide)).1, Complex.ofReal_mul, div_eq_mul_inv,
    mul_inv, mul_assoc]
  exact ⟨trivial, trivial⟩

/-- The conventional pair of real cross ratios. -/
def crossRatios (x : Fin 4 → Fin d → ℝ) : ℝ × ℝ :=
  (squaredDistance x 0 1 * squaredDistance x 2 3 / (squaredDistance x 0 2 * squaredDistance x 1 3),
    squaredDistance x 0 3 * squaredDistance x 1 2 / (squaredDistance x 0 2 * squaredDistance x 1 3))

lemma crossRatios_spec {x : Fin 4 → Fin d → ℝ} (hx : Function.Injective x) :
    (crossU x, crossV x) = (((crossRatios x).1 : ℂ), ((crossRatios x).2 : ℂ)) := by
  rw [(cross_ratios hx).1, (cross_ratios hx).2]
  simp only [crossRatios, Complex.ofReal_div]

lemma crossRatios_re {x : Fin 4 → Fin d → ℝ} (hx : Function.Injective x) :
    ((crossU x).re, (crossV x).re) = crossRatios x := by
  have he := congrArg (fun z : ℂ × ℂ => (z.1.re, z.2.re)) (crossRatios_spec hx)
  simpa only [Complex.ofReal_re, Prod.mk.eta] using he

/-!
## C. The conformal prefactor
-/

/-- A prefactor for four independently chosen scalar weights. -/
def fourPointPrefactor (Δ : Fin 4 → ℂ) : (Fin 4 → Fin d → ℝ) → ℂ :=
  (threePointPowerLaw ![Δ 0, Δ 1, Δ 2 - Δ 3] ∘ selectPoints ![0, 1, 2]) *
    pairFactor 2 3 (Δ 3)

lemma fourPointPrefactor_ward (Δ : Fin 4 → ℂ) :
    WardOnSeparated Δ (fourPointPrefactor (d := d) Δ) := by
  intro x hx
  have hι : Function.Injective (![0, 1, 2] : Fin 3 → Fin 4) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have h3 := (threePointPowerLaw_ward ![Δ 0, Δ 1, Δ 2 - Δ 3]).pullback hι x hx
  rw [fourPointPrefactor]
  convert h3.mul (pairFactor_ward 2 3 (by decide) (Δ 3) x hx) using 1
  funext i
  fin_cases i <;> simp [slotWeights, Fin.sum_univ_two, Fin.sum_univ_three]

lemma fourPointPrefactor_neg_mul (Δ : Fin 4 → ℂ) (x : Fin 4 → Fin d → ℝ) :
    fourPointPrefactor (-Δ) x * fourPointPrefactor Δ x = 1 := by
  have he : ![(-Δ) 0, (-Δ) 1, (-Δ) 2 - (-Δ) 3] = -![Δ 0, Δ 1, Δ 2 - Δ 3] := by
    funext i
    fin_cases i <;> simp
    ring
  simp only [fourPointPrefactor, Pi.mul_apply, Function.comp_apply, he]
  rw [mul_mul_mul_comm, threePointPowerLaw_neg_mul, one_mul]
  simp [pairFactor, twoPointPowerLaw, ← Complex.exp_add]

/-- At zero weights there is no prefactor. -/
lemma fourPointPrefactor_zero (x : Fin 4 → Fin d → ℝ) : fourPointPrefactor 0 x = 1 := by
  simp [fourPointPrefactor, threePointPowerLaw, pairFactor, twoPointPowerLaw]

lemma fourPointPrefactor_ne_zero (Δ : Fin 4 → ℂ) (x : Fin 4 → Fin d → ℝ) :
    fourPointPrefactor Δ x ≠ 0 :=
  mul_ne_zero (threePointPowerLaw_ne_zero _ _) (twoPointPowerLaw_ne_zero _ _)

/-- For four identical dimensions the chosen prefactor pairs the first two and last two
insertions. -/
lemma fourPointPrefactor_equal (δ : ℂ) (x : Fin 4 → Fin d → ℝ) :
    fourPointPrefactor (fun _ => δ) x = pairFactor 0 1 δ x * pairFactor 2 3 δ x := by
  have he : (δ + δ) / 2 = δ := by ring
  simp [fourPointPrefactor, threePointPowerLaw, pairFactor, twoPointPowerLaw, he]
  rfl

/-!
## D. Reduction to zero weights
-/

variable {Δ : Fin 4 → ℂ} {G : (Fin 4 → Fin d → ℝ) → ℂ}

/-- The inverse prefactor reduces the Ward identities to their zero-weight case. -/
lemma WardOnSeparated.fourPoint_reduced (h : WardOnSeparated Δ G) :
    WardOnSeparated 0 (G * fourPointPrefactor (-Δ)) :=
  h.mul_neg (fourPointPrefactor_ward (-Δ))

/-- A normalized correlator constant on each fiber descends to a function of the invariants. -/
lemma fourPoint_factor_of_fibers {A : Type*} (k : (Fin 4 → Fin d → ℝ) → A)
    (S : (Fin 4 → Fin d → ℝ) → Prop)
    (hf : ∀ x y, S x → S y → k x = k y →
      G x * fourPointPrefactor (-Δ) x = G y * fourPointPrefactor (-Δ) y) :
    ∃ F : A → ℂ, ∀ x, S x → G x = fourPointPrefactor Δ x * F (k x) := by
  classical
  let P (a : A) (x : Fin 4 → Fin d → ℝ) := S x ∧ k x = a
  let H : (Fin 4 → Fin d → ℝ) → ℂ := G * fourPointPrefactor (-Δ)
  let F := fun a => if h : ∃ x, P a x then H h.choose else 0
  refine ⟨F, fun x hx => ?_⟩
  have hu : ∃ y, P (k x) y := ⟨x, hx, rfl⟩
  have he : F (k x) = H x := by
    dsimp only [F]
    rw [dite_eq_left hu]
    exact hf _ _ hu.choose_spec.1 hx hu.choose_spec.2
  rw [he]
  simp only [H, Pi.mul_apply]
  rw [mul_comm (fourPointPrefactor Δ x), mul_assoc, fourPointPrefactor_neg_mul, mul_one]

/-- The free function is unique on the image of the separated configurations. -/
lemma fourPoint_factor_unique {A : Type*} {k : (Fin 4 → Fin d → ℝ) → A} {F L : A → ℂ}
    (hf : ∀ x, Function.Injective x → G x = fourPointPrefactor Δ x * F (k x))
    (hl : ∀ x, Function.Injective x → G x = fourPointPrefactor Δ x * L (k x)) :
    ∀ x, Function.Injective x → F (k x) = L (k x) :=
  fun x hx => mul_left_cancel₀ (fourPointPrefactor_ne_zero Δ x) ((hf x hx).symm.trans (hl x hx))

/-!
## E. The converse by local integral curves
-/

open Filter Topology

section

variable {x : Fin n → Fin d → ℝ}
  {G P U V : (Fin n → Fin d → ℝ) → ℂ}

/-- A scalar invariant is locally constant along any integral curve of a generator
whose infinitesimal action annihilates it at every separated configuration. -/
private lemma invariant_along_curve (hx : Function.Injective x)
    {v : (Fin n → Fin d → ℝ) → Fin n → Fin d → ℝ} {p : ℝ → Fin n → Fin d → ℝ}
    (hp : p 0 = x) (hd : ∀ᶠ t in 𝓝 0, HasDerivAt p (v (p t)) t)
    (hu : WardOnSeparated 0 U)
    (hz : ∀ y, WardAt 0 U y → action U y (v y) 0 = 0) :
    ∀ᶠ t in 𝓝 0, U (p t) = U x := by
  have ht : Tendsto p (𝓝 0) (𝓝 x) := hp ▸ hd.self_of_nhds.continuousAt.tendsto
  have he : ∀ᶠ t in 𝓝 0, HasDerivAt (U ∘ p) 0 t := by
    filter_upwards [hd, ht.eventually ((isOpen_separated n d).eventually_mem hx)] with t h₁ h₂
    have hw := hu _ h₂
    exact (hw.regular.hasFDerivAt.comp_hasDerivAt t h₁).congr_deriv
      (by simpa only [action, zero_mul, add_zero] using hz _ hw)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  have h (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) r) : HasDerivAt (U ∘ p) 0 t := hball ht
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  rw [← hp]
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) ht (Metric.mem_ball_self hr)

/-- A smooth generator admits a local integral curve. Along that curve the factor
depending on the invariants is constant, even if the outer function is irregular. -/
private lemma action_of_local_factor (hx : Function.Injective x)
    (hr : DifferentiableAt ℝ G x) (hp : DifferentiableAt ℝ P x)
    (hu : WardOnSeparated 0 U) (hv : WardOnSeparated 0 V)
    (F : ℂ × ℂ → ℂ) (hf : ∀ᶠ y in 𝓝 x, G y = P y * F (U y, V y))
    (v : (Fin n → Fin d → ℝ) → Fin n → Fin d → ℝ) (hs : ContDiffAt ℝ 1 v x)
    (hz : ∀ {W : (Fin n → Fin d → ℝ) → ℂ} y, WardAt 0 W y → action W y (v y) 0 = 0)
    {w : ℂ} (ha : action P x (v x) w = 0) : action G x (v x) w = 0 := by
  obtain ⟨p, h₀, ε, hε, h⟩ := hs.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt p (v (p t)) t :=
    Filter.Eventually.mono (Ioo_mem_nhds (sub_lt_self 0 hε) (lt_add_of_pos_right 0 hε)) h
  have ht : Tendsto p (𝓝 0) (𝓝 x) := h₀ ▸ hd.self_of_nhds.continuousAt.tendsto
  have he : G ∘ p =ᶠ[𝓝 0] fun t => P (p t) * F (U x, V x) := by
    filter_upwards [ht.eventually hf, invariant_along_curve hx h₀ hd hu hz,
      invariant_along_curve hx h₀ hd hv hz] with t h₁ h₂ h₃
    rw [Function.comp_apply, h₁, h₂, h₃]
  have hG := hr.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd.self_of_nhds h₀.symm
  have hP := hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd.self_of_nhds h₀.symm
  have hder := hG.unique ((hP.mul_const (F (U x, V x))).congr_of_eventuallyEq he)
  rw [h₀] at hder
  rw [action, hder, hf.self_of_nhds, ← mul_assoc, ← add_mul, ← action, ha, zero_mul]

/-- The Ward identities are preserved by a locally factorized expression in two
invariants whenever the resulting correlator is differentiable at the given point. -/
lemma WardAt.of_local_factor {Δ : Fin n → ℂ} (hp : WardAt Δ P x)
    (hx : Function.Injective x) (hr : DifferentiableAt ℝ G x)
    (hu : WardOnSeparated 0 U) (hv : WardOnSeparated 0 V)
    (F : ℂ × ℂ → ℂ) (hf : ∀ᶠ y in 𝓝 x, G y = P y * F (U y, V y)) :
    WardAt Δ G x := by
  have h := action_of_local_factor hx hr hp.regular hu hv F hf
  refine ⟨hr, fun b => ?_, fun i j hij => ?_, ?_, fun b => ?_⟩
  · exact h (fun _ _ => b) contDiffAt_const (fun _ hw => hw.translation b) (hp.translation b)
  · refine h (rotationVelocity i j) ?_ (fun _ hw => hw.rotation i j hij) (hp.rotation i j hij)
    refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun k => ?_
    unfold rotationVelocity
    split_ifs <;> fun_prop
  · refine h (fun y => -y) contDiffAt_id.neg ?_ hp.dilation
    intro W y hw
    simpa using hw.dilation
  · refine h (specialConformalVelocity b) ?_ ?_ (hp.specialConformal b)
    · unfold specialConformalVelocity dotProduct
      fun_prop
    · intro W y hw
      simpa [specialConformalWeight] using hw.specialConformal b

end

/-- A local factorization suffices even when the two invariants have dependent gradients. -/
lemma wardAt_of_local_factor {x : Fin 4 → Fin d → ℝ} (hx : Function.Injective x)
    (hr : DifferentiableAt ℝ G x) {U V : (Fin 4 → Fin d → ℝ) → ℂ}
    (hu : WardOnSeparated 0 U) (hv : WardOnSeparated 0 V)
    (F : ℂ × ℂ → ℂ) (hf : ∀ᶠ y in 𝓝 x, G y = fourPointPrefactor Δ y * F (U y, V y)) :
    WardAt Δ G x :=
  (fourPointPrefactor_ward Δ x hx).of_local_factor hx hr hu hv F hf

/-- In every dimension the cross-ratio formula solves the Ward identities whenever
the correlator is jointly real differentiable at separated configurations.
The outer function need not admit a differentiable extension. -/
lemma fourPoint_ward_of_factor
    (hr : ∀ x, Function.Injective x → DifferentiableAt ℝ G x)
    (F : ℂ × ℂ → ℂ) (hf : ∀ x, Function.Injective x →
      G x = fourPointPrefactor Δ x * F (crossU x, crossV x)) : WardOnSeparated Δ G := by
  intro x hx
  exact wardAt_of_local_factor hx (hr x hx) crossU_ward crossV_ward F
    (((isOpen_separated 4 d).eventually_mem hx).mono hf)

end ConformalFieldTheory.ScalarWard

end
