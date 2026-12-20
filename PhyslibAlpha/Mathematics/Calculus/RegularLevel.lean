/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Parametrisation of a regular level

Coordinate derivatives can certify that a parametrisation covers a neighbourhood in a level.

## i. Overview

First vary one parameter at a time inside a box. The mean value estimate bounds
the displacement. Applying it again after subtracting the candidate linear map gives
strict differentiability. When the derivative spans the kernel of the constraints,
a right inverse supplies the transverse directions for the inverse function theorem.

## ii. Key results

- `hasStrictFDerivAt_of_continuousAt_partials` recovers the full derivative.
- `image_mem_nhds_level` proves local surjectivity within the level.

## iii. Table of contents

- A. Coordinate estimates
- B. Transverse directions

## iv. References

The local surjectivity argument uses `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv`.
-/

@[expose] public section
open Set Filter
open scoped Topology
namespace RegularLevel
variable {d : ℕ}

/-!

## A. Coordinate estimates

-/

section CoordinateEstimate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : (Fin d → ℝ) → E} {g : (Fin d → ℝ) → Fin d → E}

/-- Bounded coordinate derivatives give a Lipschitz estimate on a closed box. -/
lemma box_estimate
    (hd : ∀ z i t, HasDerivAt (fun u => f (Function.update z i u))
      (g (Function.update z i t) i) t)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) {a b z : Fin d → ℝ}
    (hg : ∀ w, ‖w - z‖ ≤ r → ∀ i, ‖g w i‖ ≤ C)
    (ha : ‖a - z‖ ≤ r) (hb : ‖b - z‖ ≤ r) :
    ‖f a - f b‖ ≤ d * C * ‖a - b‖ := by
  have h (s : Finset (Fin d)) :
      ‖f (s.piecewise a b) - f b‖ ≤ s.card * C * ‖a - b‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let w := s.piecewise a b
      have hwi : w i = b i := Finset.piecewise_eq_of_notMem _ _ _ hi
      have hw (t : ℝ) (ht : t ∈ Metric.closedBall (z i) r) :
          ‖Function.update w i t - z‖ ≤ r := by
        apply (pi_norm_le_iff_of_nonneg hr).mpr
        intro j
        by_cases hj : j = i
        · subst j
          simpa [dist_eq_norm] using ht
        · simp only [Pi.sub_apply, Function.update_of_ne hj, w]
          by_cases hjs : j ∈ s
          · rw [Finset.piecewise_eq_of_mem _ _ _ hjs]
            exact (norm_le_pi_norm (a - z) j).trans ha
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hjs]
            exact (norm_le_pi_norm (b - z) j).trans hb
      have hai : a i ∈ Metric.closedBall (z i) r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_pi_norm (a - z) i).trans ha
      have hbi : b i ∈ Metric.closedBall (z i) r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_pi_norm (b - z) i).trans hb
      have he := (convex_closedBall (z i) r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => f (Function.update w i u)) (f' := fun u => g (Function.update w i u) i)
        (fun t _ => (hd w i t).hasDerivWithinAt) (fun t ht => hg _ (hw t ht) i) hbi hai
      have hwb : Function.update w i (b i) = w := hwi ▸ Function.update_eq_self i w
      rw [hwb] at he
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      rw [← sub_add_sub_cancel _ (f w) (f b)]
      refine (norm_add_le _ _).trans ((add_le_add
        (he.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (a - b) i) hC)) ih).trans ?_)
      exact le_of_eq (by ring)
  simpa using h Finset.univ

end CoordinateEstimate

section Strict

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous coordinate derivatives determine the strict derivative. -/
lemma hasStrictFDerivAt_of_continuousAt_partials {f : (Fin d → ℝ) → E} {g : (Fin d → ℝ) → Fin d → E}
    {z : Fin d → ℝ} (hg : ContinuousAt g z)
    (hd : ∀ w i t, HasDerivAt (fun u => f (Function.update w i u))
      (g (Function.update w i t) i) t)
    (A : (Fin d → ℝ) →L[ℝ] E) (hA : ∀ i, A (Pi.single i 1) = g z i) :
    HasStrictFDerivAt f A z := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  let C := ε / (d + 1 : ℝ)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (show g ⁻¹' Metric.ball (g z) C ∈ 𝓝 z from hg (Metric.ball_mem_nhds _ hC))
  let F := fun w => f w - A w
  let G := fun w i => g w i - g z i
  have hG (w : Fin d → ℝ) (hw : ‖w - z‖ ≤ r / 2) (i : Fin d) : ‖G w i‖ ≤ C := by
    have hm : w ∈ Metric.ball z r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
    have he : dist (g w) (g z) < C := Metric.mem_ball.mp (hsub hm)
    rw [dist_eq_norm] at he
    exact (norm_le_pi_norm (g w - g z) i).trans he.le
  have hF (w : Fin d → ℝ) (i : Fin d) (t : ℝ) :
      HasDerivAt (fun u => F (Function.update w i u)) (G (Function.update w i t) i) t := by
    have hu : HasDerivAt (fun u => Function.update w i u) (Pi.single i 1 : Fin d → ℝ) t := by
      apply hasDerivAt_pi.mpr
      intro j
      by_cases h : j = i
      · subst j
        simpa using hasDerivAt_id' t
      · simpa [h] using hasDerivAt_const t (w j)
    have he := A.hasFDerivAt.comp_hasDerivAt t hu
    rw [hA] at he
    exact (hd w i t).sub he
  have hball := Metric.closedBall_mem_nhds z (half_pos hr)
  filter_upwards [prod_mem_nhds hball hball] with p hp
  have ha := Metric.mem_closedBall.mp hp.1
  have hb := Metric.mem_closedBall.mp hp.2
  rw [dist_eq_norm] at ha hb
  have h := box_estimate hF hC.le (half_pos hr).le hG ha hb
  rw [map_sub, sub_sub_sub_comm]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    (d : ℝ) * C ≤ (d + 1 : ℝ) * C := by gcongr; linarith
    _ = ε := mul_div_cancel₀ _ (by positivity)

end Strict

/-!

## B. Transverse directions

-/

section RegularOrbit

open ContinuousLinearMap
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {f : T → E} {F : E → T} {A : T →L[ℝ] E} {B : E →L[ℝ] T}

/-- A right inverse for the constraints completes the tangent directions to a
surjective linear map onto the ambient space. -/
private lemma transverse_surjective (hA : A.range = B.ker)
    {R : T →L[ℝ] E} (hR : ∀ u, B (R u) = u) :
    (A.comp (fst ℝ T T) + R.comp (snd ℝ T T)).range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro y
  have hy : y - R (B y) ∈ A.range := by
    rw [hA]
    exact LinearMap.mem_ker.mpr ((map_sub B _ _).trans (sub_eq_zero.mpr (hR _).symm))
  obtain ⟨t, ht⟩ := hy
  exact ⟨(t, B y), (congrArg (· + R (B y)) ht).trans (sub_add_cancel _ _)⟩

variable [FiniteDimensional ℝ T] [FiniteDimensional ℝ E]

/-- A parametrisation whose derivative fills the level kernel covers a relative
neighbourhood. The transverse coordinates detect any displacement off the level. -/
lemma image_mem_nhds_level (hf : HasStrictFDerivAt f A 0)
    (hF : HasStrictFDerivAt F B (f 0)) (hB : B.range = ⊤)
    (hA : A.range = B.ker) (hconst : ∀ t, F (f t) = F (f 0))
    {V : Set T} (hV : V ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (f 0), F y = F (f 0) → y ∈ f '' V := by
  obtain ⟨r, hr⟩ := B.toLinearMap.exists_rightInverse_of_surjective hB
  let R := r.toContinuousLinearMap
  have hR (u : T) : B (R u) = u := DFunLike.congr_fun hr u
  have hBA (t : T) : B (A t) = 0 := by
    exact LinearMap.mem_ker.mp (hA ▸ (show A t ∈ A.range from ⟨t, rfl⟩))
  let P := ContinuousLinearMap.fst ℝ T T
  let Q := ContinuousLinearMap.snd ℝ T T
  let g := fun p : T × T => f p.1 + R p.2
  let G := A.comp P + R.comp Q
  have hg : HasStrictFDerivAt g G 0 :=
    (hf.comp (f := Prod.fst) (0 : T × T) hasStrictFDerivAt_fst).add
      (R.hasStrictFDerivAt.comp (f := Prod.snd) (0 : T × T) hasStrictFDerivAt_snd)
  have hg0 (t : T) : g (t, 0) = f t := by simp [g]
  let q := fun p : T × T => (p.1, F (g p))
  have hFg : HasStrictFDerivAt F B (g 0) := by
    rw [show g 0 = f 0 from hg0 0]
    exact hF
  have hq : HasStrictFDerivAt q
      (ContinuousLinearEquiv.refl ℝ (T × T)).toContinuousLinearMap 0 := by
    have hid : P.prod (B.comp G) =
        (ContinuousLinearEquiv.refl ℝ (T × T)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro p
      simp only [ContinuousLinearMap.prod_apply, comp_apply, add_apply, P, G, Q,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
      rw [map_add, hBA, hR, zero_add]
    rw [← hid]
    exact hasStrictFDerivAt_fst.prodMk (hFg.comp _ hg)
  let e := hq.toOpenPartialHomeomorph q
  have he : e.source ∈ 𝓝 (0 : T × T) :=
    e.open_source.mem_nhds hq.mem_toOpenPartialHomeomorph_source
  have he' : {p : T × T | (p.1, (0 : T)) ∈ e.source} ∈ 𝓝 (0 : T × T) :=
    (continuousAt_fst.prodMk continuousAt_const) he
  have hmem : g '' (e.source ∩ {p : T × T | (p.1, (0 : T)) ∈ e.source} ∩
      {p : T × T | p.1 ∈ V}) ∈ 𝓝 (f 0) := by
    rw [← show g 0 = f 0 from hg0 0, ← hg.map_nhds_eq_of_surj (transverse_surjective hA hR)]
    exact image_mem_map (inter_mem (inter_mem he he') (continuousAt_fst hV))
  filter_upwards [hmem] with y hy
  obtain ⟨p, ⟨⟨hp, hp'⟩, hv⟩, rfl⟩ := hy
  intro h
  have heq : q p = q (p.1, 0) := by simp [q, hg0, h, hconst]
  have heq' := e.injOn hp hp' (by
    simpa only [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using heq)
  exact ⟨p.1, hv, (hg0 p.1).symm.trans (congrArg g heq'.symm)⟩

end RegularOrbit

end RegularLevel
