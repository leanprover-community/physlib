/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

public import PhyslibAlpha.QFT.ConformalFieldTheory.ScalarWard.FourPointFrame

/-!
# Four-point invariants in one and two dimensions

On the plane the complex cross ratio retains orientation, and on the line the labels have an order.

## i. Overview

On the plane a complex coordinate turns the infinitesimal conformal motions into
quadratic polynomials. This proves invariance of the complex cross ratio. Equality of
complex cross ratios allows the two inverted triangles to be matched by a proper similarity.
On the line, an ordering fixes the signs of all pairwise differences, so the translation
of the inverted points can be chosen to avoid the origin.

Explicit examples distinguish configurations with the same two squared-distance ratios
in each dimension. Both examples have weight zero and satisfy all four Ward identities.

## ii. Key results

- `planarCrossRatio_ward` gives the Ward identities for the complex cross ratio.
- `crossRatios_planar` and `crossRatios_line` express the ratios in one variable.
- `Frame.planar_match` and `Frame.line_match` give the corresponding frame comparisons.
- `planar_counterexample` and `line_counterexample` show why two real ratios can fail.

## iii. Table of contents

- A. The complex cross ratio on the plane
- B. Matching inversion frames on the plane
- C. Matching inversion frames on the line
- D. A planar solution that distinguishes reflected configurations
- E. An ordering obstruction on the line

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Section 5.1, Eqs. (66)–(67)](https://arxiv.org/pdf/1602.07982#page=23).
  [ref: SimmonsDuffin:2016gjk]
-/

@[expose] public section

noncomputable section

namespace ConformalFieldTheory.ScalarWard

/-!
## A. The complex cross ratio on the plane
-/

/-- Identify the oriented real plane with the complex line. -/
def planarCoord (p : Fin 2 → ℝ) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

lemma planarCoord_injective : Function.Injective planarCoord := by
  intro p q h
  funext i
  fin_cases i
  · simpa [planarCoord] using congrArg Complex.re h
  · simpa [planarCoord] using congrArg Complex.im h

/-- The complex cross ratio of the four labeled insertion points. -/
def planarCrossRatio (x : Fin 4 → Fin 2 → ℝ) : ℂ :=
  ((planarCoord (x 0) - planarCoord (x 1)) * (planarCoord (x 2) - planarCoord (x 3))) /
  ((planarCoord (x 0) - planarCoord (x 2)) * (planarCoord (x 1) - planarCoord (x 3)))

private lemma denominator_ne {x : Fin 4 → Fin 2 → ℝ} (hx : Function.Injective x) :
    (planarCoord (x 0) - planarCoord (x 2)) *
      (planarCoord (x 1) - planarCoord (x 3)) ≠ 0 := by
  have hi := planarCoord_injective.comp hx
  exact mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide : (0 : Fin 4) ≠ 2)))
    (sub_ne_zero.mpr (hi.ne (by decide : (1 : Fin 4) ≠ 3)))

/-- On the plane the two real cross ratios are the squared moduli of the complex
cross ratio and of its difference from one. -/
lemma crossRatios_planar (x : Fin 4 → Fin 2 → ℝ) (hx : Function.Injective x) :
    crossRatios x = (Complex.normSq (planarCrossRatio x),
      Complex.normSq (1 - planarCrossRatio x)) := by
  let z (i : Fin 4) := planarCoord (x i)
  have hsq (i j : Fin 4) : Complex.normSq (z i - z j) = squaredDistance x i j := by
    simp [Complex.normSq_apply, z, planarCoord, squaredDistance, dotProduct, Fin.sum_univ_two]
  have hn := denominator_ne hx
  have he : 1 - planarCrossRatio x = (z 0 - z 3) * (z 1 - z 2) /
      ((z 0 - z 2) * (z 1 - z 3)) := by
    rw [planarCrossRatio, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn]
    dsimp only [z]
    ring
  rw [he]
  have h : planarCrossRatio x = (z 0 - z 1) * (z 2 - z 3) / ((z 0 - z 2) * (z 1 - z 3)) := rfl
  simp only [h, map_div₀, map_mul, hsq, crossRatios]

private lemma planarCrossRatio_regular {x : Fin 4 → Fin 2 → ℝ} (hx : Function.Injective x) :
    DifferentiableAt ℝ planarCrossRatio x := by
  have hd (i : Fin 4) : DifferentiableAt ℝ (fun y : Fin 4 → Fin 2 → ℝ => planarCoord (y i)) x := by
    have h (j : Fin 2) : DifferentiableAt ℝ (fun y : Fin 4 → Fin 2 → ℝ => y i j) x := by fun_prop
    have h' (j : Fin 2) := Complex.ofRealCLM.differentiableAt.comp x (h j)
    exact (h' 0).add ((h' 1).mul_const Complex.I)
  unfold planarCrossRatio
  simp only [div_eq_mul_inv]
  exact (((hd 0).sub (hd 1)).mul ((hd 2).sub (hd 3))).mul
    ((((hd 0).sub (hd 2)).mul ((hd 1).sub (hd 3))).inv (denominator_ne hx))

/-- A quadratic infinitesimal motion δz = A + Bz + Cz² scales both products
of differences by the same factor. Their quotient has zero derivative. -/
private lemma planarCrossRatio_action {x : Fin 4 → Fin 2 → ℝ} (hx : Function.Injective x)
    (v : Fin 4 → Fin 2 → ℝ) (A B C : ℂ)
    (hv : ∀ i, planarCoord (v i) =
      A + B * planarCoord (x i) + C * planarCoord (x i) ^ 2) :
    action planarCrossRatio x v 0 = 0 := by
  let Z := fun (i : Fin 4) (t : ℝ) => planarCoord ((x + t • v) i)
  have hd (i : Fin 4) : HasDerivAt (Z i) (planarCoord (v i)) 0 := by
    have h (a : Fin 2) := (((hasDerivAt_id' (0 : ℝ)).mul_const (v i a)).const_add
      (x i a)).ofReal_comp
    simpa [Z, planarCoord, Pi.add_def] using (h 0).add ((h 1).mul_const Complex.I)
  have hprod (i j k l : Fin 4) :
      HasDerivAt (fun t => (Z i t - Z j t) * (Z k t - Z l t))
        ((2 * B + C * (Z i 0 + Z j 0 + Z k 0 + Z l 0)) *
          ((Z i 0 - Z j 0) * (Z k 0 - Z l 0))) 0 := by
    refine (((hd i).sub (hd j)).mul ((hd k).sub (hd l))).congr_deriv ?_
    simp only [hv, Pi.sub_apply, Z, zero_smul, add_zero]
    ring
  have hq := (hprod 0 1 2 3).div (hprod 0 2 1 3)
    (by simpa [Z] using denominator_ne hx)
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hc := (planarCrossRatio_regular hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  rw [action, hc.unique hq, zero_mul, add_zero]
  rw [show Z 0 0 + Z 2 0 + Z 1 0 + Z 3 0 = Z 0 0 + Z 1 0 + Z 2 0 + Z 3 0 by ring]
  have hzero (r n d : ℂ) : (r * n * d - n * (r * d)) / d ^ 2 = 0 := by
    rw [mul_comm r n, mul_assoc, sub_self, zero_div]
  exact hzero _ _ _

/-- In complex coordinates the special conformal velocity is conjugate(b) z². -/
private lemma planar_special (x : Fin 4 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (i : Fin 4) :
    planarCoord (specialConformalVelocity b x i) =
      ((b 0 : ℂ) - (b 1 : ℂ) * Complex.I) * planarCoord (x i) ^ 2 := by
  apply Complex.ext <;>
    simp [planarCoord, specialConformalVelocity, dotProduct, Fin.sum_univ_two, pow_two] <;> ring

/-- The complex cross ratio has zero weight under all four infinitesimal generators. -/
lemma planarCrossRatio_ward : WardOnSeparated 0 planarCrossRatio := by
  intro x hx
  refine ⟨planarCrossRatio_regular hx, ?_, ?_, ?_, ?_⟩
  · intro b
    exact planarCrossRatio_action hx _ (planarCoord b) 0 0 (by simp)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · refine planarCrossRatio_action hx _ 0 Complex.I 0 (fun a => ?_)
      apply Complex.ext <;> simp [planarCoord, rotationVelocity]
    · refine planarCrossRatio_action hx _ 0 (-Complex.I) 0 (fun a => ?_)
      apply Complex.ext <;> simp [planarCoord, rotationVelocity]
    · exact (hij rfl).elim
  · simp only [Pi.zero_apply, Finset.sum_const_zero, neg_zero]
    refine planarCrossRatio_action hx _ 0 (-1) 0 (fun a => ?_)
    simp [planarCoord]
    ring
  · intro b
    simp only [specialConformalWeight, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
    exact planarCrossRatio_action hx _ 0 0 ((b 0 : ℂ) - (b 1 : ℂ) * Complex.I)
      (fun i => by simpa using planar_special x b i)

/-!
## B. Matching inversion frames on the plane
-/

namespace Frame

open scoped ComplexConjugate

private lemma coord_sub (p q : Fin 2 → ℝ) :
    planarCoord (p - q) = planarCoord p - planarCoord q := by
  simp [planarCoord]
  ring

private lemma coord_smul (t : ℝ) (p : Fin 2 → ℝ) :
    planarCoord (t • p) = (t : ℂ) * planarCoord p := by
  simp [planarCoord]
  ring

private lemma coord_ne {p : Fin 2 → ℝ} (hp : p ≠ 0) : planarCoord p ≠ 0 := by
  have h := planarCoord_injective.ne hp
  simpa [planarCoord] using h

private lemma coord_inv {p : Fin 2 → ℝ} (hp : p ≠ 0) :
    conj (planarCoord (inversion p)) = (planarCoord p)⁻¹ := by
  have hmul : conj (planarCoord p) * planarCoord p = ((dotProduct p p : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [planarCoord, dotProduct, Fin.sum_univ_two]
    ring
  rw [inversion, coord_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_inv]
  apply mul_right_cancel₀ (coord_ne hp)
  rw [mul_assoc, hmul, inv_mul_cancel₀ (coord_ne hp),
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (dot_self_pos hp).ne')]

/-- The two sides based at vertex 2 satisfy a complex linear relation. -/
lemma planar_triangle {x : Fin 4 → Fin 2 → ℝ} (hx : Function.Injective x) :
    planarCoord (triangle x 1 - triangle x 2) =
      conj (1 - planarCrossRatio x) * planarCoord (triangle x 0 - triangle x 2) := by
  have hd (i : Fin 3) : conj (planarCoord (triangle x i)) =
      (planarCoord (x i.castSucc) - planarCoord (x 3))⁻¹ := by
    rw [triangle, coord_inv (sub_ne_zero.mpr (hx.ne (Fin.castSucc_ne_last i))), coord_sub]
    rfl
  have he : conj (planarCoord (triangle x 1 - triangle x 2)) =
      (1 - planarCrossRatio x) * conj (planarCoord (triangle x 0 - triangle x 2)) := by
    simp only [coord_sub, map_sub, hd, show (0 : Fin 3).castSucc = 0 by rfl,
      show (1 : Fin 3).castSucc = 1 by rfl, show (2 : Fin 3).castSucc = 2 by rfl,
      planarCrossRatio]
    have hn (i j : Fin 4) (h : i ≠ j) : planarCoord (x i) - planarCoord (x j) ≠ 0 :=
      sub_ne_zero.mpr (planarCoord_injective.ne (hx.ne h))
    have h₀ := hn 0 3 (by decide)
    have h₁ := hn 1 3 (by decide)
    have h₂ := hn 2 3 (by decide)
    have h₃ := hn 0 2 (by decide)
    field_simp
    ring
  simpa only [map_mul, starRingEnd_self_apply] using congrArg (starRingEnd ℂ) he

/-- Reflection across the line with normal u is complex antilinear. -/
private lemma coord_reflect {u : Fin 2 → ℝ} (hu : u ≠ 0) (p : Fin 2 → ℝ) :
    conj (planarCoord u) * planarCoord (reflectVec u p) =
      -planarCoord u * conj (planarCoord p) := by
  have hn : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    simpa only [sq, dotProduct, Fin.sum_univ_two] using (dot_self_pos hu).ne'
  apply Complex.ext <;>
    simp [planarCoord, reflectVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_div]
  · field_simp [hn]
    ring
  · ring

private lemma reflected_relation {u p q : Fin 2 → ℝ} {c : ℂ} (hu : u ≠ 0)
    (hc : planarCoord q = c * planarCoord p) :
    planarCoord (reflectVec u q) = conj c * planarCoord (reflectVec u p) := by
  apply mul_left_cancel₀ (show conj (planarCoord u) ≠ 0 by simpa using coord_ne hu)
  rw [coord_reflect hu, mul_left_comm (conj (planarCoord u)), coord_reflect hu, hc, map_mul]
  ring

/-- Match a nonzero vector using a positive dilation and two reflections. -/
private lemma planar_first {p r : Fin 2 → ℝ} (hp : p ≠ 0) (hr : r ≠ 0) :
    ∃ (t : ℝ) (u v : Fin 2 → ℝ), 0 < t ∧ u ≠ 0 ∧ v ≠ 0 ∧
      reflectVec u (reflectVec v (t • p)) = r := by
  let t := Real.sqrt (dotProduct r r / dotProduct p p)
  have hratio := div_pos (dot_self_pos hr) (dot_self_pos hp)
  have ht : 0 < t := Real.sqrt_pos.mpr hratio
  have he : dotProduct (t • p) (t • p) = dotProduct r r := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      Real.sq_sqrt hratio.le, div_mul_cancel₀ _ (dot_self_pos hp).ne']
  by_cases h : t • p = r
  · exact ⟨t, p, p, ht, hp, hp, (reflect_invol _ _).trans h⟩
  let u : Fin 2 → ℝ := ![-r 1, r 0]
  have hu : u ≠ 0 := by
    intro hz
    apply hr
    funext i
    fin_cases i
    · simpa [u] using congrFun hz 1
    · simpa [u] using congrFun hz 0
  have hfix : dotProduct u r = 0 := by
    simp [u, dotProduct, Fin.sum_univ_two]
    ring
  exact ⟨t, u, t • p - r, ht, hu, sub_ne_zero.mpr h, by rw [reflect_match he, reflect_fixed hfix]⟩

/-- The complex cross ratio matches both sides through an orientation-preserving
similarity in the inversion chart. No reflection symmetry of the fields is assumed. -/
lemma planar_match {x y : Fin 4 → Fin 2 → ℝ} (hx : Function.Injective x)
    (hy : Function.Injective y) (he : planarCrossRatio x = planarCrossRatio y) :
    ∃ (t : ℝ) (u v : Fin 2 → ℝ), 0 < t ∧ u ≠ 0 ∧ v ≠ 0 ∧
      reflectVec u (reflectVec v (t • (triangle x 0 - triangle x 2))) =
        triangle y 0 - triangle y 2 ∧
      reflectVec u (reflectVec v (t • (triangle x 1 - triangle x 2))) =
        triangle y 1 - triangle y 2 := by
  obtain ⟨t, u, v, ht, hu, hv, hfirst⟩ := planar_first
    (sub_ne_zero.mpr ((isAdmissible_triangle hx).1.ne (by decide : (0 : Fin 3) ≠ 2)))
    (sub_ne_zero.mpr ((isAdmissible_triangle hy).1.ne (by decide : (0 : Fin 3) ≠ 2)))
  refine ⟨t, u, v, ht, hu, hv, hfirst, planarCoord_injective ?_⟩
  have hscaled : planarCoord (t • (triangle x 1 - triangle x 2)) =
      conj (1 - planarCrossRatio x) * planarCoord (t • (triangle x 0 - triangle x 2)) := by
    rw [coord_smul, coord_smul, planar_triangle hx, mul_left_comm]
  rw [reflected_relation hu (reflected_relation hv hscaled),
    starRingEnd_self_apply, hfirst, he, planar_triangle hy]

/-!
## C. Matching inversion frames on the line
-/

private lemma diff_ne {x : Fin 4 → Fin 1 → ℝ} (hx : Function.Injective x)
    {i j : Fin 4} (h : i ≠ j) : x i 0 - x j 0 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  apply hx.ne h
  funext a
  rwa [Subsingleton.elim a (0 : Fin 1)]

private lemma line_inv {x : Fin 4 → Fin 1 → ℝ} (hx : Function.Injective x) (i : Fin 3) :
    triangle x i 0 = (x i.castSucc 0 - x (Fin.last 3) 0)⁻¹ := by
  have hn := diff_ne hx (Fin.castSucc_ne_last i)
  simp only [triangle, inversion, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply]
  field_simp

/-- Translate without crossing the origin by preserving the sign of every coordinate.
The admissible translations form an intersection of three open half-spaces. -/
private lemma line_domain (u : Fin 3 → Fin 1 → ℝ) (b : Fin 1 → ℝ)
    (hb : ∀ i, 0 < u i 0 * (u i + b) 0) :
    ∃ S : Set (Fin 1 → ℝ), IsOpen S ∧ IsPreconnected S ∧ (0 : Fin 1 → ℝ) ∈ S ∧ b ∈ S ∧
      ∀ c ∈ S, ∀ i, u i + c ≠ 0 := by
  let S := ⋂ i, {c : Fin 1 → ℝ | -(u i 0 * u i 0) < u i 0 * c 0}
  have mem (c : Fin 1 → ℝ) : c ∈ S ↔ ∀ i, 0 < u i 0 * (u i + c) 0 := by
    simp [S, mul_add, neg_lt_iff_pos_add, add_comm]
  have co : Convex ℝ S := by
    refine convex_iInter fun i => convex_halfSpace_gt (f := fun c : Fin 1 → ℝ => u i 0 * c 0) ?_ _
    constructor <;> intros <;> simp [mul_add, mul_left_comm]
  refine ⟨S, isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop)),
    co.isPreconnected, (mem 0).mpr ?_, (mem b).mpr hb, ?_⟩
  · intro i
    have hn : u i 0 ≠ 0 := left_ne_zero_of_mul (hb i).ne'
    simpa using mul_self_pos.mpr hn
  · intro c hc i he
    have hi := (mem c).mp hc i
    rw [he] at hi
    simp at hi

/-- For the same ordering, equal Gram matrices identify the frames by a translation
in the component of the identity, after applying the given positive scale. -/
lemma line_match {x y : Fin 4 → Fin 1 → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (horder : ∀ i j, x i 0 < x j 0 → y i 0 < y j 0) {t : ℝ} (ht : 0 < t)
    (hg : HasScaledGram (triangle x) (triangle y) t) :
    ∃ b : Fin 1 → ℝ, triangle y = (fun i => (t • triangle x) i + b) ∧
      ∃ S : Set (Fin 1 → ℝ), IsOpen S ∧ IsPreconnected S ∧ (0 : Fin 1 → ℝ) ∈ S ∧ b ∈ S ∧
        ∀ c ∈ S, ∀ i, (t • triangle x) i + c ≠ 0 := by
  have hd (i j : Fin 4) (h : i ≠ j) : 0 < (x i 0 - x j 0) * (y i 0 - y j 0) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (diff_ne hx h)) with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (horder i j hlt))
    · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (horder j i hgt))
  have hs (i : Fin 3) : 0 < (t • triangle x) i 0 * triangle y i 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, line_inv hx, line_inv hy, mul_assoc, ← mul_inv]
    exact mul_pos ht (inv_pos.mpr (hd _ _ (Fin.castSucc_ne_last i)))
  have align (i : Fin 3) (hi : i ≠ 2)
      (he : dotProduct (t • (triangle x i - triangle x 2)) (t • (triangle x i - triangle x 2)) =
        dotProduct (triangle y i - triangle y 2) (triangle y i - triangle y 2)) :
      t * (triangle x i 0 - triangle x 2 0) = triangle y i 0 - triangle y 2 0 := by
    have hp : 0 < (triangle x i 0 - triangle x 2 0) * (triangle y i 0 - triangle y 2 0) := by
      have hne (z : Fin 4 → Fin 1 → ℝ) (hz : Function.Injective z) (a : Fin 3) :=
        diff_ne hz (Fin.castSucc_ne_last a)
      rw [line_inv hx, line_inv hx, line_inv hy, line_inv hy, inv_sub_inv (hne x hx i) (hne x hx 2),
        inv_sub_inv (hne y hy i) (hne y hy 2), div_mul_div_comm, sub_sub_sub_cancel_right,
        sub_sub_sub_cancel_right, mul_mul_mul_comm]
      exact div_pos (hd _ _ ((Fin.castSucc_injective 3).ne hi.symm))
        (mul_pos (hd _ _ (Fin.castSucc_ne_last i)) (hd _ _ (Fin.castSucc_ne_last 2)))
    simp only [dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply] at he
    refine (mul_self_eq_mul_self_iff.mp he).resolve_right (fun hn => ?_)
    have h := mul_pos ht hp
    rw [← mul_assoc, hn, neg_mul] at h
    exact (not_lt.mpr (neg_nonpos.mpr (mul_self_nonneg _))) h
  let b := triangle y 2 - (t • triangle x) 2
  have he : triangle y = fun i => (t • triangle x) i + b := by
    funext i a
    rw [Subsingleton.elim a (0 : Fin 1)]
    have h₀ := align 0 (by decide) hg.1
    have h₁ := align 1 (by decide) hg.2.1
    fin_cases i <;> simp [b] <;> linarith
  refine ⟨b, he, line_domain _ _ (fun i => ?_)⟩
  simpa only [he] using hs i

lemma same_complex_ratio {H : (Fin 4 → Fin 2 → ℝ) → ℂ} (h : WardOnSeparated 0 H)
    {x y : Fin 4 → Fin 2 → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (he : planarCrossRatio x = planarCrossRatio y) : H x = H y := by
  obtain ⟨t, u, v, ht, hu, hv, ha, hb⟩ := planar_match hx hy he
  exact move (by decide) h hx hy ht (fun _ hz => h.reflect_reflect_eq hz hu hv) ha hb

lemma same_ratios_order {H : (Fin 4 → Fin 1 → ℝ) → ℂ} (h : WardOnSeparated 0 H)
    {x y : Fin 4 → Fin 1 → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (horder : ∀ i j, x i 0 < x j 0 → y i 0 < y j 0)
    (he : (crossU x, crossV x) = (crossU y, crossV y)) : H x = H y := by
  obtain ⟨t, ht, hg⟩ := gram_of_ratios hx hy he
  obtain ⟨b, hb, S, ho, hc, h₀, hmem, hs⟩ := line_match hx hy horder ht hg
  have heq : triangle y = shift (t • triangle x) b := hb
  have hv := shift_on h ((isAdmissible_triangle hx).scale ht) ho hc h₀ hmem hs
  rw [← heq, center h hy, scale_value h (isAdmissible_triangle hx) ht, center h hx] at hv
  exact hv.symm

end Frame

/-- The signed cross ratio of four labeled points on the real line. -/
def lineCrossRatio (x : Fin 4 → Fin 1 → ℝ) : ℝ :=
  (x 0 0 - x 1 0) * (x 2 0 - x 3 0) / ((x 0 0 - x 2 0) * (x 1 0 - x 3 0))

/-- On the line both squared-distance ratios are determined by a single real variable. -/
lemma crossRatios_line (x : Fin 4 → Fin 1 → ℝ) (hx : Function.Injective x) :
    crossRatios x = (lineCrossRatio x ^ 2, (1 - lineCrossRatio x) ^ 2) := by
  have hn := mul_ne_zero (Frame.diff_ne hx (by decide : (0 : Fin 4) ≠ 2))
    (Frame.diff_ne hx (by decide : (1 : Fin 4) ≠ 3))
  have he : 1 - lineCrossRatio x =
      (x 0 0 - x 3 0) * (x 1 0 - x 2 0) / ((x 0 0 - x 2 0) * (x 1 0 - x 3 0)) := by
    rw [lineCrossRatio, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn]
    ring
  rw [he]
  simp only [crossRatios, lineCrossRatio, squaredDistance, dotProduct, Fin.sum_univ_one,
    Pi.sub_apply, div_pow, mul_pow]
  simp only [sq]

/-!
## D. A planar solution that distinguishes reflected configurations
-/

/-- The ordered complex points 0, ti, 2, 1+ti. Reversing t reflects the plane. -/
def planarExample (t : ℝ) : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![0, t], ![2, 0], ![1, t]]

private lemma example_sep {t : ℝ} (ht : t ≠ 0) : Function.Injective (planarExample t) := by
  intro i j h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp [planarExample, ht, Ne.symm ht] at h₀ h₁ ⊢

/-- Both squared-distance ratios agree on reflected configurations. -/
lemma planarExample_equal_ratios :
    (crossU (planarExample 1), crossV (planarExample 1)) =
    (crossU (planarExample (-1)), crossV (planarExample (-1))) := by
  have href : planarExample (-1) = fun i => reflectVec ![0, 1] (planarExample 1 i) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reflectVec, dotProduct, Fin.sum_univ_two, planarExample]
  rw [href, Frame.crossU_reflect, Frame.crossV_reflect]

/-- Reflection changes the imaginary part of the complex ratio. -/
lemma planarExample_distinct :
    planarCrossRatio (planarExample 1) ≠ planarCrossRatio (planarExample (-1)) := by
  have den (t : ℝ) :
      (planarCoord (planarExample t 0) - planarCoord (planarExample t 2)) *
      (planarCoord (planarExample t 1) - planarCoord (planarExample t 3)) = 2 := by
    simp [planarCoord, planarExample]
  intro he
  rw [planarCrossRatio, planarCrossRatio, den, den] at he
  have hn := (div_left_inj₀ (show (2 : ℂ) ≠ 0 by norm_num)).mp he
  have hi := congrArg Complex.im hn
  simp [planarCoord, planarExample] at hi
  norm_num at hi

/-- The scalar Ward identities alone do not force a single function of the
two squared-distance ratios in the plane, even without requiring F to be smooth. -/
lemma planar_counterexample :
    ∃ G : (Fin 4 → Fin 2 → ℝ) → ℂ, WardOnSeparated 0 G ∧
      ¬ ∃ F : ℂ × ℂ → ℂ, ∀ x : Fin 4 → Fin 2 → ℝ, Function.Injective x →
        G x = fourPointPrefactor 0 x * F (crossU x, crossV x) := by
  refine ⟨planarCrossRatio, planarCrossRatio_ward, ?_⟩
  rintro ⟨F, hF⟩
  have hp := fourPointPrefactor_zero (d := 2)
  apply planarExample_distinct
  rw [hF _ (example_sep (by norm_num)), hF _ (example_sep (by norm_num)),
    hp, hp, planarExample_equal_ratios]

/-!
## E. An ordering obstruction on the line
-/

/-- The second insertion lies strictly between the first and third. -/
def betweenIndicator (x : Fin 4 → Fin 1 → ℝ) : ℂ :=
  if (x 1 0 - x 0 0) * (x 1 0 - x 2 0) < 0 then 1 else 0

/-- The indicator is locally constant wherever no two insertions coincide. -/
lemma betweenIndicator_ward : WardOnSeparated 0 betweenIndicator := by
  intro x hx
  let f := fun y : Fin 4 → Fin 1 → ℝ => (y 1 0 - y 0 0) * (y 1 0 - y 2 0)
  have hc : Continuous f := by
    unfold f
    fun_prop
  have hne : f x ≠ 0 :=
    mul_ne_zero (Frame.diff_ne hx (by decide)) (Frame.diff_ne hx (by decide))
  have hd : HasFDerivAt betweenIndicator (0 : (Fin 4 → Fin 1 → ℝ) →L[ℝ] ℂ) x := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
      exact ite_eq_left hy
    · refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
      exact ite_eq_right (not_lt_of_ge hy.le)
  refine ⟨hd.differentiableAt, ?_, ?_, ?_, ?_⟩ <;> simp [action, hd.fderiv, specialConformalWeight]

/-- The ordered tuples (0,1,2,3) and (1,0,3,2) have the same cross ratios,
but only the first has its second point between the first and third. -/
lemma betweenIndicator_not_factorized :
    ¬ ∃ F : ℂ × ℂ → ℂ, ∀ x : Fin 4 → Fin 1 → ℝ, Function.Injective x →
      betweenIndicator x = fourPointPrefactor 0 x * F (crossU x, crossV x) := by
  let x : Fin 4 → Fin 1 → ℝ := ![fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 3]
  let y : Fin 4 → Fin 1 → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 3, fun _ => 2]
  have hx : Function.Injective x := by
    intro i j h
    have h0 := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
  have hy : Function.Injective y := by
    intro i j h
    have h0 := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp [y] at h0 ⊢
  have he : (crossU x, crossV x) = (crossU y, crossV y) := by
    rw [(cross_ratios hx).1, (cross_ratios hx).2, (cross_ratios hy).1, (cross_ratios hy).2]
    norm_num [squaredDistance, dotProduct, Fin.sum_univ_one, x, y]
  have hp := fourPointPrefactor_zero (d := 1)
  rintro ⟨F, hF⟩
  have h₁ := hF x hx
  have h₂ := hF y hy
  rw [hp x, he] at h₁
  rw [hp y] at h₂
  have h := h₁.trans h₂.symm
  norm_num [betweenIndicator, x, y] at h

/-- The separated scalar Ward equations alone do not imply a single function of
the cross ratios across all orderings, even with zero weights. -/
lemma line_counterexample : ∃ G : (Fin 4 → Fin 1 → ℝ) → ℂ, WardOnSeparated 0 G ∧
    ¬ ∃ F : ℂ × ℂ → ℂ, ∀ x : Fin 4 → Fin 1 → ℝ, Function.Injective x →
      G x = fourPointPrefactor 0 x * F (crossU x, crossV x) :=
  ⟨betweenIndicator, betweenIndicator_ward, betweenIndicator_not_factorized⟩

end ConformalFieldTheory.ScalarWard

end
