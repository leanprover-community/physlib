/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhyslibAlpha.QFT.ConformalFieldTheory.ScalarWard.Basic

/-!
# Scalar two-point functions

In dimension at least two, equal weights give a power law and unequal weights give zero.

## i. Overview

For distinct insertions with unequal complex scaling dimensions, the two-point function
vanishes in any dimension by `WardOnSeparated.twoPoint_eq_zero_of_ne`.

For two scalar primaries of the same complex scaling dimension `Δ`, the normalized two-point
function is the separation raised to the power `-2Δ`. We use the real logarithm of the
positive squared separation to specify this power unambiguously. We measure distances in
a fixed unit of length, so the logarithm acts on a dimensionless number. A change of unit
can be absorbed into the overall normalization.

We require only joint real differentiability at distinct points and the four Ward identities.
We assume neither radial dependence nor exchange symmetry.
Multiplying an equal-weight solution by the power law with dimension `-Δ` removes both weights.
Its derivative vanishes because translations, rotations and dilations span all motions
of a separated pair. In dimension at least two, the space of separated pairs is connected,
so one constant suffices. On a line, the two orderings can have independent normalizations.

## ii. Key results

- `twoPointPowerLaw_ward` verifies all four Ward identities in any dimension.
- `WardOnSeparated.twoPoint_classification` proves uniqueness up to a complex constant
  in dimension at least two.
- `WardOnSeparated.twoPoint_classification_all_weights` combines the equal-weight power law
  with vanishing for unequal weights.

## iii. Table of contents

- A. Squared separation
- B. The power law and its Ward identities
- C. Classification of scalar two-point functions

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Section 5.1, Eqs. (59)–(64)](https://arxiv.org/pdf/1602.07982#page=22).
  [ref: SimmonsDuffin:2016gjk]
-/

@[expose] public section

noncomputable section

namespace ConformalFieldTheory.ScalarWard

variable {d : ℕ}

/-!
## A. Squared separation
-/

/-- Squared Euclidean distance between two scalar insertions. -/
def squaredSeparation (x : Fin 2 → Fin d → ℝ) : ℝ :=
  dotProduct (x 0 - x 1) (x 0 - x 1)

lemma squaredSeparation_pos {x : Fin 2 → Fin d → ℝ} (hx : x 0 ≠ x 1) :
    0 < squaredSeparation x := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  simpa only [squaredSeparation, star_trivial] using
    (Matrix.dotProduct_self_star_pos_iff.mpr (sub_ne_zero.mpr hx))

lemma differentiableAt_squaredSeparation (x : Fin 2 → Fin d → ℝ) :
    DifferentiableAt ℝ squaredSeparation x := by
  have he : squaredSeparation (d := d) =
      fun y => ∑ i, (y 0 i - y 1 i) * (y 0 i - y 1 i) := rfl
  rw [he]
  fun_prop

/-- Only relative motion changes the squared separation. -/
lemma fderiv_squaredSeparation (x v : Fin 2 → Fin d → ℝ) :
    fderiv ℝ squaredSeparation x v = 2 * dotProduct (x 0 - x 1) (v 0 - v 1) := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin d → ℝ)
  let r (i : Fin d) : (Fin 2 → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp (pr 0 - pr 1)
  have he : squaredSeparation = fun y => ∑ i, r i y * r i y := rfl
  rw [he, fderiv_fun_sum (A := fun i y => r i y * r i y) (fun i _ => by fun_prop)]
  simp only [sum_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_mul (r i).differentiableAt (r i).differentiableAt, (r i).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, two_mul]
  rfl

/-- An infinitesimal rotation preserves the squared separation of two insertions. -/
lemma dotProduct_rotationVelocity_sub (x : Fin 2 → Fin d → ℝ) (i j : Fin d) :
    dotProduct (x 0 - x 1) (rotationVelocity i j x 0 - rotationVelocity i j x 1) = 0 := by
  have rot (a : Fin 2) :
      rotationVelocity i j x a = Pi.single j (x a i) - Pi.single i (x a j) := by
    funext l
    simp [rotationVelocity, Pi.single_apply]
  simp only [rot, dotProduct_sub, dotProduct_single, Pi.sub_apply]
  ring

/-- The fractional change of the distance under a special conformal motion is the
average of the local rescaling rates at the two insertions. -/
lemma dotProduct_specialConformalVelocity_sub (x : Fin 2 → Fin d → ℝ) (b : Fin d → ℝ) :
    dotProduct (x 0 - x 1) (specialConformalVelocity b x 0 - specialConformalVelocity b x 1) =
      (dotProduct b (x 0) + dotProduct b (x 1)) * dotProduct (x 0 - x 1) (x 0 - x 1) := by
  have vel (a : Fin 2) : specialConformalVelocity b x a =
      (2 * dotProduct b (x a)) • x a - dotProduct (x a) (x a) • b := rfl
  simp only [vel, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_dotProduct,
    dotProduct_comm (x 1) (x 0), dotProduct_comm (x 0) b, dotProduct_comm (x 1) b]
  ring

/-!
## B. The power law and its Ward identities
-/

/-- The scalar power law with common scaling dimension `Δ`, defined using the real
logarithm of squared separation. The definition gives one at coincidence because
`Real.log 0 = 0`. The Ward identities impose no condition there. -/
def twoPointPowerLaw (Δ : ℂ) (x : Fin 2 → Fin d → ℝ) : ℂ :=
  Complex.exp (-Δ * (Real.log (squaredSeparation x) : ℂ))

lemma twoPointPowerLaw_ne_zero (Δ : ℂ) (x : Fin 2 → Fin d → ℝ) :
    twoPointPowerLaw Δ x ≠ 0 :=
  Complex.exp_ne_zero _

/-- Rescaling the separation at rate `s` contributes twice that rate times the negative
scaling dimension to the logarithmic derivative of the two-point function. -/
lemma fderiv_twoPointPowerLaw (Δ : ℂ) {x : Fin 2 → Fin d → ℝ} (hx : x 0 ≠ x 1)
    (v : Fin 2 → Fin d → ℝ) (s : ℝ)
    (hv : dotProduct (x 0 - x 1) (v 0 - v 1) = s * squaredSeparation x) :
    fderiv ℝ (twoPointPowerLaw Δ) x v = -(2 * Δ * s) * twoPointPowerLaw Δ x := by
  have hn := (squaredSeparation_pos hx).ne'
  have hl := (differentiableAt_squaredSeparation x).hasFDerivAt.log hn
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp x hl).const_mul (-Δ)).cexp
  rw [show fderiv ℝ (twoPointPowerLaw Δ) x = _ from h.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    fderiv_squaredSeparation, hv, Function.comp_apply, twoPointPowerLaw]
  rw [← mul_assoc 2 s, mul_comm _ (squaredSeparation x), inv_mul_cancel_left₀ hn,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The normalized scalar power law satisfies all four Ward identities at distinct points
for any complex scaling dimension. -/
lemma twoPointPowerLaw_ward (Δ : ℂ) :
    WardOnSeparated (fun _ => Δ) (twoPointPowerLaw (d := d) Δ) := by
  intro x hx
  have h01 := hx.ne (show (0 : Fin 2) ≠ 1 by decide)
  have hl := (differentiableAt_squaredSeparation x).log (squaredSeparation_pos h01).ne'
  have aux (v : Fin 2 → Fin d → ℝ) (s : ℝ) (w : ℂ)
      (hv : dotProduct (x 0 - x 1) (v 0 - v 1) = s * squaredSeparation x)
      (hw : w = 2 * Δ * s) : action (twoPointPowerLaw Δ) x v w = 0 := by
    rw [action, fderiv_twoPointPowerLaw Δ h01 v s hv, hw, neg_mul, neg_add_cancel]
  refine ⟨((Complex.ofRealCLM.differentiableAt.comp x hl).const_mul (-Δ)).cexp, ?_, ?_, ?_, ?_⟩
  · intro b
    exact aux _ 0 _ (by simp) (by simp)
  · intro i j _
    exact aux _ 0 _ (by simpa using dotProduct_rotationVelocity_sub x i j) (by simp)
  · refine aux _ (-1) _ ?_ ?_
    · simp only [squaredSeparation, Pi.neg_apply, dotProduct_sub, neg_one_mul, neg_sub_neg, neg_sub]
    · simp [two_mul]
  · intro b
    refine aux _ _ _ (dotProduct_specialConformalVelocity_sub x b) ?_
    simp [specialConformalWeight, Fin.sum_univ_two, mul_add]

/-!
## C. Classification of scalar two-point functions
-/

/-- The derivative of a zero-weight scalar two-point solution vanishes at distinct insertions. -/
lemma WardAt.fderiv_eq_zero_of_twoPoint {G : (Fin 2 → Fin d → ℝ) → ℂ}
    {x : Fin 2 → Fin d → ℝ} (h : WardAt 0 G x) (hx : x 0 ≠ x 1) :
    fderiv ℝ G x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let r := x 0 - x 1
  let w := v 0 - v 1
  let c := dotProduct r r • v - dotProduct w r • x -
    (fun a => dotProduct r (x a) • w - dotProduct w (x a) • r)
  have hc : c = fun _ => c 0 := by
    apply funext
    rw [Fin.forall_fin_two]
    refine ⟨rfl, ?_⟩
    funext i
    simp only [c, r, w, dotProduct_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hd : fderiv ℝ G x x = 0 := by simpa [action] using h.dilation
  have ht : fderiv ℝ G x c = 0 := by
    rw [hc]
    simpa only [action, zero_mul, add_zero] using h.translation (c 0)
  have hr : dotProduct r r ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hx)
  simp only [c, map_sub, map_smul, hd, h.fderiv_rotation_eq_zero, smul_zero, sub_zero] at ht
  exact (smul_eq_zero.mp ht).resolve_left hr

/-- In dimension at least two, a zero-weight two-point solution is constant on distinct pairs. -/
lemma WardOnSeparated.twoPoint_constant {G : (Fin 2 → Fin d → ℝ) → ℂ}
    (hd : 1 < d) (h : WardOnSeparated 0 G) :
    ∃ c : ℂ, ∀ x : Fin 2 → Fin d → ℝ, Function.Injective x → G x = c := by
  let pr (i : Fin 2) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin d → ℝ) i
  let L := pr 0 - pr 1
  have hs : Function.Surjective L := fun v => ⟨![v, 0], by simp [L, pr]⟩
  have hc : IsConnected {x : Fin 2 → Fin d → ℝ | x 0 ≠ x 1} := by
    have he : {x : Fin 2 → Fin d → ℝ | x 0 ≠ x 1} = (L.ker : Set _)ᶜ := by
      ext x
      simp [L, pr, sub_eq_zero]
    rw [he]
    apply isConnected_compl_of_one_lt_codim
    rw [(L.quotKerEquivOfSurjective hs).rank_eq]
    exact Module.one_lt_rank_of_one_lt_finrank (by simpa using hd)
  have ho : IsOpen {x : Fin 2 → Fin d → ℝ | x 0 ≠ x 1} :=
    isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)
  have hw (x : Fin 2 → Fin d → ℝ) (hx : x 0 ≠ x 1) : WardAt 0 G x := by
    apply h
    simp [Function.Injective, Fin.forall_fin_two, hx, Ne.symm hx]
  obtain ⟨c, hconst⟩ := ho.exists_is_const_of_fderiv_eq_zero hc.isPreconnected
    (fun x hx => (hw x hx).regular.differentiableWithinAt)
    (fun x hx => (hw x hx).fderiv_eq_zero_of_twoPoint hx)
  exact ⟨c, fun x hx => hconst x (hx.ne (by decide))⟩

/-- In dimension at least two, every equal-weight scalar two-point solution on distinct
pairs is a unique constant multiple of the normalized power law. -/
lemma WardOnSeparated.twoPoint_classification (hd : 1 < d) {Δ : ℂ}
    {G : (Fin 2 → Fin d → ℝ) → ℂ} (h : WardOnSeparated (fun _ => Δ) G) :
    ∃! c : ℂ, ∀ x : Fin 2 → Fin d → ℝ, Function.Injective x → G x = c * twoPointPowerLaw Δ x := by
  have hz : WardOnSeparated 0 (G * twoPointPowerLaw (-Δ)) :=
    h.mul_neg (twoPointPowerLaw_ward (-Δ))
  obtain ⟨c, hc⟩ := hz.twoPoint_constant hd
  have he (x : Fin 2 → Fin d → ℝ) (hx : Function.Injective x) :
      G x = c * twoPointPowerLaw Δ x := by
    rw [← hc x hx, Pi.mul_apply, mul_assoc]
    simp [twoPointPowerLaw, ← Complex.exp_add]
  refine ⟨c, he, fun a ha => ?_⟩
  have hone : (1 : Fin d → ℝ) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 ⟨0, by omega⟩)
  have hx : Function.Injective (![1, 0] : Fin 2 → Fin d → ℝ) := by
    simp [Function.Injective, Fin.forall_fin_two, hone, Ne.symm hone]
  exact mul_right_cancel₀ (twoPointPowerLaw_ne_zero Δ _) ((ha _ hx).symm.trans (he _ hx))

/-- In dimension at least two, a scalar two-point function at distinct points is a unique
multiple of the power law for equal weights and vanishes for unequal weights. -/
lemma WardOnSeparated.twoPoint_classification_all_weights (hd : 1 < d) {δ : Fin 2 → ℂ}
    {G : (Fin 2 → Fin d → ℝ) → ℂ} (h : WardOnSeparated δ G) :
    if δ 0 = δ 1 then
      ∃! c : ℂ, ∀ x : Fin 2 → Fin d → ℝ, Function.Injective x →
        G x = c * twoPointPowerLaw (δ 0) x
    else
      ∀ x : Fin 2 → Fin d → ℝ, Function.Injective x → G x = 0 := by
  split
  next he =>
    have hδ : δ = fun _ => δ 0 := by
      apply funext
      rw [Fin.forall_fin_two]
      exact ⟨rfl, he.symm⟩
    rw [hδ] at h
    exact h.twoPoint_classification hd
  next hne => exact fun x hx => h.twoPoint_eq_zero_of_ne hx hne

end ConformalFieldTheory.ScalarWard

end
