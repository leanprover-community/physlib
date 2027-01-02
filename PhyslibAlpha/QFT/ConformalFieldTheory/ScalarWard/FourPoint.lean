/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

public import PhyslibAlpha.QFT.ConformalFieldTheory.ScalarWard.FourPointLowDim

/-!
# Classification of scalar four-point functions

In dimension at least three the Ward identities fix a prefactor times a function of two ratios.

## i. Overview

Let `sᵢⱼ` denote the squared distance between the labeled insertions `i` and `j`, numbered
from zero. We use the real cross ratios `u = s₀₁ s₂₃ / (s₀₂ s₁₃)` and `v = s₀₃ s₁₂ / (s₀₂ s₁₃)`.
For arbitrary complex weights `Δ`, multiplication by `fourPointPrefactor (-Δ)` gives a
zero-weight solution. The inversion frame shows that this solution is constant on each
fiber of the cross ratios in dimension at least three. Thus `G = fourPointPrefactor Δ * F(u,v)`.
Only the values of `F` on realized pairs are determined.

The sole regularity assumption in `WardAt` is joint real Fréchet differentiability of `G`
at every configuration of distinct points, including collinear and concyclic points.
The converse assumes the same regularity of the resulting correlator. It requires no
differentiability of the outer function on the ambient plane. Values at collisions are free.
We assume no permutation symmetry or covariance under inversion.

In two dimensions the complex cross ratio retains the orientation information lost by
the two real ratios. The real ratios suffice precisely for reflection-invariant solutions.
On the line each ordering of the four labels allows a function of one signed cross ratio.
There are no separated configurations in dimension zero.

The reference gives the usual cross ratios and the identical-scalar formula.
Here we also derive the dimension bound and give low-dimensional counterexamples
for the infinitesimal Ward identities.

## ii. Key results

- `WardOnSeparated.fourPoint_classification` gives the real cross-ratio formula for `3 ≤ d`.
- `fourPoint_iff` proves the converse under the same regularity assumption.
- `WardOnSeparated.fourPoint_iff_reflection` relates factorization to reflection symmetry.
- `fourPoint_planar_iff` and `fourPoint_line_iff` give the low-dimensional classifications.
- `fourPoint_factorization_iff_dimension` proves the dimension bound is sharp.

## iii. Table of contents

- A. The two real cross ratios
- B. Orientation and ordering
- C. Sharpness of the dimension bound

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Section 5.1, Eqs. (66)–(68) and Exercise 5.3](https://arxiv.org/pdf/1602.07982#page=23).
  [ref: SimmonsDuffin:2016gjk]
-/

@[expose] public section

noncomputable section

namespace ConformalFieldTheory.ScalarWard

open Filter Topology

variable {d : ℕ} {G : (Fin 4 → Fin d → ℝ) → ℂ} {Δ : Fin 4 → ℂ}

/-!
## A. The two real cross ratios
-/

/-- Passing to real arguments loses no information, even in the exceptional dimensions. -/
lemma fourPoint_factor_real_iff :
    (∃ F : ℝ × ℝ → ℂ, ∀ x : Fin 4 → Fin d → ℝ, Function.Injective x →
      G x = fourPointPrefactor Δ x * F (crossRatios x)) ↔
    (∃ F : ℂ × ℂ → ℂ, ∀ x : Fin 4 → Fin d → ℝ, Function.Injective x →
      G x = fourPointPrefactor Δ x * F (crossU x, crossV x)) := by
  constructor
  · rintro ⟨F, hf⟩
    refine ⟨fun z => F (z.1.re, z.2.re), fun x hx => ?_⟩
    have he := crossRatios_re hx
    simpa only [he] using hf x hx
  · rintro ⟨F, hf⟩
    refine ⟨fun z => F (z.1, z.2), fun x hx => ?_⟩
    rw [hf x hx, crossRatios_spec hx]

/-- In dimension at least three every solution at arbitrary complex weights is a conformal
prefactor times a function of the two real cross ratios, unique on the realized pairs. -/
lemma WardOnSeparated.fourPoint_classification (hd : 2 < d) (h : WardOnSeparated Δ G) :
    ∃ F : ℝ × ℝ → ℂ, ∀ x, Function.Injective x →
      G x = fourPointPrefactor Δ x * F (crossRatios x) := by
  apply fourPoint_factor_real_iff.mpr
  apply fourPoint_factor_of_fibers (fun x => (crossU x, crossV x)) Function.Injective
  exact fun _ _ hx hy he => Frame.same_ratios hd h.fourPoint_reduced hx hy he

/-- The real cross-ratio formula implies the Ward identities in every dimension if the
resulting correlator is jointly real differentiable at all separated configurations. -/
lemma fourPoint_ward_of_real_factor
    (hr : ∀ x, Function.Injective x → DifferentiableAt ℝ G x)
    (F : ℝ × ℝ → ℂ) (hf : ∀ x, Function.Injective x →
      G x = fourPointPrefactor Δ x * F (crossRatios x)) : WardOnSeparated Δ G := by
  obtain ⟨L, hl⟩ := (fourPoint_factor_real_iff (G := G) (Δ := Δ)).mp ⟨F, hf⟩
  exact fourPoint_ward_of_factor hr L hl

/-- In dimension at least three the Ward equations are equivalent to the cross-ratio formula
and joint real differentiability of the correlator at all separated configurations. -/
lemma fourPoint_iff (hd : 2 < d) :
    WardOnSeparated Δ G ↔
      (∀ x, Function.Injective x → DifferentiableAt ℝ G x) ∧
      ∃ F : ℝ × ℝ → ℂ, ∀ x, Function.Injective x →
        G x = fourPointPrefactor Δ x * F (crossRatios x) := by
  refine ⟨fun h => ⟨fun x hx => (h x hx).regular, h.fourPoint_classification hd⟩, ?_⟩
  rintro ⟨hr, F, hf⟩
  exact fourPoint_ward_of_real_factor hr F hf

/-- In the plane an additional reflection symmetry is necessary and sufficient for the
two real ratios to describe a solution. The equivalence also holds in higher dimension. -/
lemma WardOnSeparated.fourPoint_iff_reflection (hd : 1 < d) (h : WardOnSeparated Δ G) :
    (∃ F : ℝ × ℝ → ℂ, ∀ x, Function.Injective x →
      G x = fourPointPrefactor Δ x * F (crossRatios x)) ↔ ReflectionInvariant G := by
  rw [fourPoint_factor_real_iff]
  constructor
  · rintro ⟨F, hf⟩ x hx u
    rw [hf _ (reflect_injective hx u), hf x hx, Frame.fourPointPrefactor_reflect,
      Frame.crossU_reflect, Frame.crossV_reflect]
  · intro hr
    have hh : ReflectionInvariant (G * fourPointPrefactor (-Δ)) := by
      intro x hx u
      simp only [Pi.mul_apply, hr x hx u, Frame.fourPointPrefactor_reflect]
    apply fourPoint_factor_of_fibers (fun x => (crossU x, crossV x)) Function.Injective
    exact fun _ _ hx hy he => Frame.same_ratios_reflection hd h.fourPoint_reduced hh hx hy he

/-!
## B. Orientation and ordering
-/

/-- In the plane the oriented complex cross ratio captures all scalar solutions.
The free function of a complex argument need not be holomorphic. -/
lemma fourPoint_planar_iff {G : (Fin 4 → Fin 2 → ℝ) → ℂ} :
    WardOnSeparated Δ G ↔
      (∀ x : Fin 4 → Fin 2 → ℝ, Function.Injective x → DifferentiableAt ℝ G x) ∧
      ∃ F : ℂ → ℂ, ∀ x : Fin 4 → Fin 2 → ℝ, Function.Injective x →
        G x = fourPointPrefactor Δ x * F (planarCrossRatio x) := by
  constructor
  · intro h
    refine ⟨fun x hx => (h x hx).regular, ?_⟩
    exact fourPoint_factor_of_fibers planarCrossRatio Function.Injective
      (fun _ _ hx hy he => Frame.same_complex_ratio h.fourPoint_reduced hx hy he)
  · rintro ⟨hr, F, hf⟩ x hx
    exact wardAt_of_local_factor hx (hr x hx) planarCrossRatio_ward planarCrossRatio_ward
      (fun z => F z.1)
      (((isOpen_separated 4 2).eventually_mem hx).mono hf)

/-- The strict ordering of the four labels on the line. -/
def fourPointOrder (x : Fin 4 → Fin 1 → ℝ) (i j : Fin 4) : Prop := x i 0 < x j 0

private lemma fourPointOrder_near {x : Fin 4 → Fin 1 → ℝ} (hx : Function.Injective x) :
    ∀ᶠ y in 𝓝 x, fourPointOrder y = fourPointOrder x := by
  have hc (i : Fin 4) : Continuous (fun z : Fin 4 → Fin 1 → ℝ => z i 0) :=
    (continuous_apply 0).comp (continuous_apply i)
  have keep : ∀ᶠ y in 𝓝 x, ∀ i j, x i 0 < x j 0 → y i 0 < y j 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : x i 0 < x j 0
    · exact ((isOpen_lt (hc i) (hc j)).eventually_mem hij).mono fun _ hlt _ => hlt
    · exact Eventually.of_forall fun _ he => (hij he).elim
  filter_upwards [keep] with y hy
  funext i j
  apply propext
  refine ⟨fun hij => ?_, hy i j⟩
  rcases lt_trichotomy (x i 0) (x j 0) with h | h | h
  · exact h
  · have e : i = j := hx (by funext k; rwa [Subsingleton.elim k (0 : Fin 1)])
    subst j
    exact (lt_irrefl _ hij).elim
  · exact (not_lt_of_gt (hy j i h) hij).elim

/-- On the line each ordering of the labels can have its own function of the real
cross ratios. Only the resulting correlator needs to be differentiable. -/
lemma fourPoint_line_iff {G : (Fin 4 → Fin 1 → ℝ) → ℂ} :
    WardOnSeparated Δ G ↔
      (∀ x, Function.Injective x → DifferentiableAt ℝ G x) ∧
      ∃ F : (Fin 4 → Fin 4 → Prop) → ℝ × ℝ → ℂ, ∀ x, Function.Injective x →
        G x = fourPointPrefactor Δ x * F (fourPointOrder x) (crossRatios x) := by
  constructor
  · intro h
    have hl := fourPoint_factor_of_fibers (G := G) (Δ := Δ)
      (fun x => (fourPointOrder x, crossRatios x)) Function.Injective (by
        intro x y hx hy he
        obtain ⟨ho, hc⟩ := Prod.mk.inj he
        have ho' : ∀ i j, fourPointOrder x i j → fourPointOrder y i j := by rw [ho]; simp
        exact Frame.same_ratios_order h.fourPoint_reduced hx hy ho'
          (by rw [crossRatios_spec hx, crossRatios_spec hy, hc]))
    obtain ⟨F, hf⟩ := hl
    exact ⟨fun x hx => (h x hx).regular, fun o z => F (o, z), hf⟩
  · rintro ⟨hr, F, hf⟩ x hx
    apply wardAt_of_local_factor hx (hr x hx) crossU_ward crossV_ward
      (fun z => F (fourPointOrder x) (z.1.re, z.2.re))
    filter_upwards [(isOpen_separated 4 1).eventually_mem hx, fourPointOrder_near hx] with y hy ho
    have he := crossRatios_re hy
    rw [hf y hy, ho, he]

/-- In each ordering chamber the free function can be taken to have a single real argument. -/
lemma WardOnSeparated.fourPoint_on_line {Δ : Fin 4 → ℂ} {G : (Fin 4 → Fin 1 → ℝ) → ℂ}
    (h : WardOnSeparated Δ G) :
    ∃ F : (Fin 4 → Fin 4 → Prop) → ℝ → ℂ, ∀ x, Function.Injective x →
      G x = fourPointPrefactor Δ x * F (fourPointOrder x) (lineCrossRatio x) := by
  obtain ⟨F, hf⟩ := (fourPoint_line_iff.mp h).2
  refine ⟨fun o z => F o (z ^ 2, (1 - z) ^ 2), fun x hx => ?_⟩
  rw [hf x hx, crossRatios_line x hx]

/-!
## C. Sharpness of the dimension bound
-/

lemma no_separated_four_zero (x : Fin 4 → Fin 0 → ℝ) : ¬ Function.Injective x := by
  intro hx
  exact hx.ne (show (0 : Fin 4) ≠ 1 by decide) (Subsingleton.elim _ _)

private lemma lift_obstruction (Δ : Fin 4 → ℂ)
    (h : ∃ H : (Fin 4 → Fin d → ℝ) → ℂ, WardOnSeparated 0 H ∧
      ¬ ∃ F : ℂ × ℂ → ℂ, ∀ x, Function.Injective x →
        H x = fourPointPrefactor 0 x * F (crossU x, crossV x)) :
    ¬ (∀ G : (Fin 4 → Fin d → ℝ) → ℂ, WardOnSeparated Δ G →
      ∃ F : ℝ × ℝ → ℂ, ∀ x, Function.Injective x →
        G x = fourPointPrefactor Δ x * F (crossRatios x)) := by
  obtain ⟨H, hw, hn⟩ := h
  intro hall
  have hm : WardOnSeparated Δ (fourPointPrefactor Δ * H) := by
    intro x hx
    simpa only [add_zero] using (fourPointPrefactor_ward Δ x hx).mul (hw x hx)
  obtain ⟨F, hf⟩ := fourPoint_factor_real_iff.mp (hall _ hm)
  apply hn
  refine ⟨F, fun x hx => ?_⟩
  rw [fourPointPrefactor_zero, one_mul]
  exact mul_left_cancel₀ (fourPointPrefactor_ne_zero Δ x) (hf x hx)

/-- Sharp threshold at every fixed set of scaling dimensions. In dimension
zero the universal factorization is vacuous. In one and two dimensions there
are explicit obstructions even at weight zero, which lift to all weights. -/
lemma fourPoint_factorization_iff_dimension (d : ℕ) (Δ : Fin 4 → ℂ) :
    (∀ G : (Fin 4 → Fin d → ℝ) → ℂ, WardOnSeparated Δ G →
      ∃ F : ℝ × ℝ → ℂ, ∀ x, Function.Injective x →
        G x = fourPointPrefactor Δ x * F (crossRatios x)) ↔
    d = 0 ∨ 2 < d := by
  constructor
  · intro h
    by_contra hn
    have hd : d = 1 ∨ d = 2 := by omega
    rcases hd with rfl | rfl
    · exact lift_obstruction Δ line_counterexample h
    · exact lift_obstruction Δ planar_counterexample h
  · rintro (rfl | hd) G h
    · exact ⟨0, fun x hx => (no_separated_four_zero x hx).elim⟩
    · exact h.fourPoint_classification hd

end ConformalFieldTheory.ScalarWard

end
