/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhyslibAlpha.QFT.ConformalFieldTheory.ScalarWard.ThreePoint

/-!
# Finite motions of scalar insertions

The Ward identities imply invariance under translations and pairs of hyperplane reflections.

## i. Overview

At zero scaling weights a scalar correlation function is also invariant under positive
dilations. We express a proper rotation in a plane as a pair of reflections. Moving a
reflection normal continuously relates the two reflected configurations without
assuming invariance under a single reflection.

Two pairs of vectors with equal Gram matrices are related by at most two reflections.
In dimension at least three both reflections can be chosen genuine, even for collinear
vectors. This gives a proper rotation matching the pairs.

## ii. Key results

- `gram_match_even` matches two pairs using two reflections with nonzero normals.
- `WardOnSeparated.reflect_reflect_eq` proves invariance under their composition.
- `WardOnSeparated.translate_eq` and `WardOnSeparated.scale_eq` integrate the translation
  and zero-weight dilation identities.

## iii. Table of contents

- A. Reflections and Gram matrices
- B. Proper rotations
- C. Translations and positive dilations

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Eq. (54)](https://arxiv.org/pdf/1602.07982#page=21).
  [ref: SimmonsDuffin:2016gjk]
-/

@[expose] public section

noncomputable section

namespace ConformalFieldTheory.ScalarWard

variable {d n : ℕ}

/-!
## A. Reflections and Gram matrices
-/

lemma dot_self_pos {p : Fin d → ℝ} (h : p ≠ 0) : 0 < dotProduct p p := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr h

/-- Reflection across the hyperplane with normal `u`, interpreted as the identity for `u = 0`. -/
def reflectVec (u z : Fin d → ℝ) : Fin d → ℝ :=
  z - (2 * dotProduct u z / dotProduct u u) • u

lemma reflect_zero (u : Fin d → ℝ) : reflectVec u 0 = 0 := by simp [reflectVec]

lemma reflect_zero_normal (p : Fin d → ℝ) : reflectVec 0 p = p := by simp [reflectVec]

lemma reflect_sub (u p q : Fin d → ℝ) :
    reflectVec u p - reflectVec u q = reflectVec u (p - q) := by
  simp only [reflectVec, dotProduct_sub]
  module

lemma reflect_smul (u p : Fin d → ℝ) (t : ℝ) :
    reflectVec u (t • p) = t • reflectVec u p := by
  simp only [reflectVec, dotProduct_smul, smul_eq_mul]
  module

lemma reflect_dot (u p q : Fin d → ℝ) :
    dotProduct (reflectVec u p) (reflectVec u q) = dotProduct p q := by
  by_cases hu : u = 0
  · simp [hu, reflect_zero_normal]
  have h := (dot_self_pos hu).ne'
  simp only [reflectVec, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm p u]
  field_simp
  ring

lemma reflect_invol (u p : Fin d → ℝ) : reflectVec u (reflectVec u p) = p := by
  by_cases hu : u = 0
  · simp [hu, reflect_zero_normal]
  have h := (dot_self_pos hu).ne'
  funext i
  simp only [reflectVec, dotProduct_sub, dotProduct_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma reflect_fixed {u p : Fin d → ℝ} (h : dotProduct u p = 0) : reflectVec u p = p := by
  simp [reflectVec, h]

/-- Reflection normal to the difference of two equal-length vectors interchanges them. -/
lemma reflect_match {p r : Fin d → ℝ} (h : dotProduct p p = dotProduct r r) :
    reflectVec (p - r) p = r := by
  by_cases he : p = r
  · simp [he, reflect_zero_normal]
  have hn := (dot_self_pos (sub_ne_zero.mpr he)).ne'
  have hd : 2 * dotProduct (p - r) p = dotProduct (p - r) (p - r) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm r p, h]
    ring
  rw [reflectVec, hd, div_self hn, one_smul, sub_sub_cancel]

/-- Equal Gram matrices allow matching by at most two reflections, including collinear pairs. -/
lemma gram_match {p q r s : Fin d → ℝ}
    (h₁ : dotProduct p p = dotProduct r r) (h₂ : dotProduct q q = dotProduct s s)
    (h₃ : dotProduct p q = dotProduct r s) :
    ∃ u v : Fin d → ℝ, reflectVec u (reflectVec v p) = r ∧ reflectVec u (reflectVec v q) = s := by
  let v := p - r
  have hv : reflectVec v p = r := reflect_match h₁
  have hc := (reflect_dot v p q).trans h₃
  rw [hv] at hc
  refine ⟨reflectVec v q - s, v, ?_, reflect_match ((reflect_dot v q q).trans h₂)⟩
  rw [hv]
  exact reflect_fixed (by rw [dotProduct_comm, dotProduct_sub, hc, sub_self])

/-- In dimension at least three, any two vectors have a common nonzero normal. -/
private lemma exists_pair_normal (hd : 2 < d) (p q : Fin d → ℝ) :
    ∃ w : Fin d → ℝ, w ≠ 0 ∧ dotProduct w p = 0 ∧ dotProduct w q = 0 := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w => (dotProduct w p, dotProduct w q)
      map_add' := by intros; simp [add_dotProduct]
      map_smul' := by intros; simp [smul_dotProduct] }
  have hn : LinearMap.ker L ≠ ⊥ := by
    intro h
    have hl := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    exact (not_le_of_gt hd) (by simpa [Module.finrank_prod] using hl)
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hz := LinearMap.mem_ker.mp hw
  exact ⟨w, hne, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

private lemma nonzero_reflector (hd : 2 < d) (u p q : Fin d → ℝ) :
    ∃ w : Fin d → ℝ, w ≠ 0 ∧ reflectVec w p = reflectVec u p ∧ reflectVec w q = reflectVec u q := by
  by_cases hu : u = 0
  · obtain ⟨w, hw, hp, hq⟩ := exists_pair_normal hd p q
    exact ⟨w, hw, by rw [reflect_fixed hp, hu, reflect_zero_normal],
      by rw [reflect_fixed hq, hu, reflect_zero_normal]⟩
  · exact ⟨u, hu, rfl, rfl⟩

/-- In dimension at least three, pairs with the same Gram matrix are related by a proper
rotation expressed as two reflections with nonzero normals. -/
lemma gram_match_even (hd : 2 < d) {p q r s : Fin d → ℝ}
    (h₁ : dotProduct p p = dotProduct r r) (h₂ : dotProduct q q = dotProduct s s)
    (h₃ : dotProduct p q = dotProduct r s) :
    ∃ u v : Fin d → ℝ, u ≠ 0 ∧ v ≠ 0 ∧
      reflectVec u (reflectVec v p) = r ∧ reflectVec u (reflectVec v q) = s := by
  obtain ⟨u, v, hpr, hqs⟩ := gram_match h₁ h₂ h₃
  obtain ⟨v', hv, hp, hq⟩ := nonzero_reflector hd v p q
  obtain ⟨u', hu, hr, hs⟩ := nonzero_reflector hd u (reflectVec v p) (reflectVec v q)
  exact ⟨u', v', hu, hv, by rw [hp, hr, hpr], by rw [hq, hs, hqs]⟩

/-!
## B. Proper rotations
-/

variable {Δ : Fin n → ℂ} {H : (Fin n → Fin d → ℝ) → ℂ} {x : Fin n → Fin d → ℝ}

private lemma dot_deriv {w z : ℝ → Fin d → ℝ} {b c : Fin d → ℝ} {t : ℝ}
    (hw : HasDerivAt w b t) (hz : HasDerivAt z c t) :
    HasDerivAt (fun s => dotProduct (w s) (z s)) (dotProduct b (z t) + dotProduct (w t) c) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i s => w s i * z s i)
    (fun i _ => (hasDerivAt_pi.mp hw i).mul (hasDerivAt_pi.mp hz i))

private lemma reflected_deriv {w : ℝ → Fin d → ℝ} {b : Fin d → ℝ} {t : ℝ}
    (hw : HasDerivAt w b t) (hn : w t ≠ 0) (z : Fin d → ℝ) :
    HasDerivAt (fun s => reflectVec (w s) z)
      ((2 / dotProduct (w t) (w t)) • (dotProduct (w t) (reflectVec (w t) z) • b -
        dotProduct b (reflectVec (w t) z) • w t)) t := by
  have hz : HasDerivAt (fun s => dotProduct (w s) z) (dotProduct b z) t := by
    simpa using dot_deriv hw (hasDerivAt_const t z)
  have hs := (dot_self_pos hn).ne'
  have h := (((hz.const_mul 2).div (dot_deriv hw hw) hs).smul hw).const_sub z
  refine h.congr_deriv ?_
  funext i
  simp only [reflectVec, dotProduct_sub, dotProduct_smul, dotProduct_comm (w t) b, Pi.smul_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.div_apply, smul_eq_mul]
  field_simp
  ring

lemma reflect_injective (hx : Function.Injective x) (w : Fin d → ℝ) :
    Function.Injective (fun i => reflectVec w (x i)) :=
  (Function.LeftInverse.injective (reflect_invol w)).comp hx

private lemma path_eq (h : WardOnSeparated Δ H) (hx : Function.Injective x)
    {u v : Fin d → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (huv : 0 ≤ dotProduct u v) :
    H (fun i => reflectVec u (x i)) = H (fun i => reflectVec v (x i)) := by
  let w : ℝ → Fin d → ℝ := fun t => (1 - t) ^ 2 • u + t ^ 2 • v
  have hn (t : ℝ) : w t ≠ 0 := by
    by_cases ht : t = 1
    · simpa [w, ht] using hv
    have hpos : 0 < dotProduct (w t) u := by
      simp only [w, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm v u]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ht))) (dot_self_pos hu))
        (mul_nonneg (sq_nonneg t) huv)
    intro he
    simp [he] at hpos
  let y : ℝ → Fin n → Fin d → ℝ := fun t i => reflectVec (w t) (x i)
  have hz (t : ℝ) : HasDerivAt (H ∘ y) 0 t := by
    have ht := hasDerivAt_id' t
    have hw := (((ht.const_sub 1).pow 2).smul_const u).add ((ht.pow 2).smul_const v)
    obtain ⟨b, hb⟩ : ∃ b, HasDerivAt w b t := ⟨_, hw⟩
    have hy : HasDerivAt y ((2 / dotProduct (w t) (w t)) •
        (fun i => dotProduct (w t) (y t i) • b - dotProduct b (y t i) • w t)) t :=
      hasDerivAt_pi.mpr fun i => reflected_deriv hb (hn t) (x i)
    have hward := h (y t) (reflect_injective hx (w t))
    have hc := hward.regular.hasFDerivAt.comp_hasDerivAt t hy
    rw [map_smul, hward.fderiv_rotation_eq_zero, smul_zero] at hc
    exact hc
  have he := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) 0 1
  simpa [y, w] using he

private lemma neg_normal (u z : Fin d → ℝ) : reflectVec (-u) z = reflectVec u z := by
  simp [reflectVec, neg_dotProduct, dotProduct_neg, neg_div]

/-- The rotation Ward identity implies invariance under a pair of reflections. -/
lemma WardOnSeparated.reflect_reflect_eq (h : WardOnSeparated Δ H) (hx : Function.Injective x)
    {u v : Fin d → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    H (fun i => reflectVec u (reflectVec v (x i))) = H x := by
  have he : H (fun i => reflectVec u (reflectVec v (x i))) =
      H (fun i => reflectVec v (reflectVec v (x i))) := by
    rcases le_total 0 (dotProduct u v) with huv | huv
    · exact path_eq h (reflect_injective hx v) hu hv huv
    · have hd : 0 ≤ dotProduct (-u) v := by simpa [neg_dotProduct] using huv
      simpa only [neg_normal] using
        path_eq h (reflect_injective hx v) (neg_ne_zero.mpr hu) hv hd
  simpa only [reflect_invol] using he

/-!
## C. Translations and positive dilations
-/

/-- All simultaneous translations preserve a scalar solution with arbitrary weights. -/
lemma WardOnSeparated.translate_eq (h : WardOnSeparated Δ H) (hx : Function.Injective x)
    (b : Fin d → ℝ) : H (fun i => x i + b) = H x := by
  let y : ℝ → Fin n → Fin d → ℝ := fun s i => x i + s • b
  have hd (s : ℝ) : HasDerivAt (H ∘ y) 0 s := by
    have hs : Function.Injective (y s) := fun _ _ he => hx (add_right_cancel he)
    have hw := h _ hs
    have hp : HasDerivAt y (fun _ => b) s := hasDerivAt_pi.mpr fun i => by
      simpa only [y, one_smul] using ((hasDerivAt_id' s).smul_const b).const_add (x i)
    have hz : fderiv ℝ H (y s) (fun _ => b) = 0 := by simpa [action] using hw.translation b
    rw [← hz]
    exact hw.regular.hasFDerivAt.comp_hasDerivAt s hp
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 1 0
  simpa [y] using e

/-- Positive dilations preserve a scalar solution with zero weights. -/
lemma WardOnSeparated.scale_eq (h : WardOnSeparated 0 H) (hx : Function.Injective x)
    (t : ℝ) (ht : 0 < t) : H (t • x) = H x := by
  let y : ℝ → Fin n → Fin d → ℝ := fun s => Real.exp s • x
  have hd (s : ℝ) : HasDerivAt (H ∘ y) 0 s := by
    have hs : Function.Injective (y s) := (smul_right_injective _ (Real.exp_ne_zero s)).comp hx
    have hw := h _ hs
    have hp : HasDerivAt y (y s) s := (Real.hasDerivAt_exp s).smul_const x
    have hz : fderiv ℝ H (y s) (y s) = 0 := by simpa [action] using hw.dilation
    rw [← hz]
    exact hw.regular.hasFDerivAt.comp_hasDerivAt s hp
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) (Real.log t) 0
  simpa [y, Real.exp_log ht] using e

end ConformalFieldTheory.ScalarWard

end
