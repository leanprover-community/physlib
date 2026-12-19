/-
Copyright (c) 2026 Code-yD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Code-yD
-/
module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.LevelTube

/-!
# A generating function on the covering space of the tori

Integration of the canonical one-form gives the action of each cycle.

## i. Overview

The canonical one-form evaluates a displacement against momentum. Its exterior
derivative vanishes along each joint level, since the Hamiltonian velocities
span the tangent space. On the vector space of joint times the restricted
one-form therefore has a primitive, obtained by integrating on radial segments.

Differentiation in the base variables gives angle covectors. The increment of
the primitive along a period is an action, and its differential is exactly the
increment of the angle. On the central torus this differential is explicit.

## ii. Key results

- `TorusFamily.generating_deriv` identifies the derivative along a level.
- `TorusFamily.canonical` computes the symplectic form in lifted coordinates.
- `TorusFamily.angle_period` relates the changes in angle to the actions.
- `TorusFamily.action_deriv_centre` computes action derivatives at the original level.

## iii. Table of contents

- A. The canonical one-form
- B. Integration along the fibres
- C. Angle covectors and the symplectic form
- D. Periods and actions

## iv. References

The family of tori is constructed in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.LevelTube`.
The Poincaré lemma is from `Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare`.
-/
@[expose] public section
open Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))
local notation "Times" => (Fin d → ℝ)

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}
  {c : Fin d → ℝ} {hc : IsCompact (connectedComponentIn (LI.jointLevel c) x)}

/-!

## A. The canonical one-form

-/

/-- The canonical one-form in momentum-position order. -/
noncomputable def liouvilleForm : Phase(d) →L[ℝ] Phase(d) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ Phase(d) Coord(d) ℝ).flip
    (ContinuousLinearMap.snd ℝ _ _)).comp
      ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ _ _))

lemma form_velocity (hx : x ∈ U) (v : Phase(d)) (i : Fin d) :
    liouvilleForm v (LI.velocity x i) - liouvilleForm (LI.velocity x i) v =
      LI.integralDifferential x v i := by
  have hf := ((LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)).differentiableAt (by simp)
  change ⟪v.1, (LI.velocity x i).2⟫_ℝ - ⟪(LI.velocity x i).1, v.2⟫_ℝ =
    fderiv ℝ (Function.uncurry (LI.f i)) x v
  refine Eq.trans ?_ (fderiv_uncurry (LI.f i) x v hf).symm
  rw [real_inner_comm _ v.1]
  simp [velocity, ← inner_gradient_left]

lemma form_level (hx : x ∈ U) (v w : Phase(d))
    (hv : LI.integralDifferential x v = 0) (hw : LI.integralDifferential x w = 0) :
    liouvilleForm v w = liouvilleForm w v := by
  have h : w ∈ Submodule.span ℝ (range (LI.velocity x)) := by
    rw [LI.span_velocity_eq_levelKernel hx, ← LI.ker_integralDifferential]
    exact hw
  clear hw
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact sub_eq_zero.mp ((LI.form_velocity hx v i).trans (congrFun hv i))
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

section Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → Phase(d))

/-- Pull back the canonical one-form along a parametrisation. -/
noncomputable def pullForm (z : E) : E →L[ℝ] ℝ :=
  (liouvilleForm (f z)).comp (fderiv ℝ f z)

lemma smooth_pullForm {z : E} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (pullForm f) z :=
  (liouvilleForm.contDiff.contDiffAt.comp z hf).clm_comp (hf.fderiv_right (by simp))

lemma skew_pullForm {z : E} (hf : ContDiffAt ℝ ∞ f z) (v w : E) :
    fderiv ℝ (pullForm f) z v w - fderiv ℝ (pullForm f) z w v =
      liouvilleForm (fderiv ℝ f z v) (fderiv ℝ f z w) -
        liouvilleForm (fderiv ℝ f z w) (fderiv ℝ f z v) := by
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  have h := (liouvilleForm.hasFDerivAt.comp z
    (hf.differentiableAt (by simp)).hasFDerivAt).clm_comp
      (h₂.differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ (pullForm f) z = _ from h.fderiv]
  simp [hf.isSymmSndFDerivAt (by simp) v w]

end Pullback

/-!

## B. Integration along the fibres

-/

namespace TorusFamily

variable {LI : LiouvilleIntegrableOn U H} {c : Fin d → ℝ}
  {hc : IsCompact (connectedComponentIn (LI.jointLevel c) x)}
  {y : connectedComponentIn (LI.jointLevel c) x} (A : LI.TorusFamily hc y)
local notation "R" => ContinuousLinearMap.inr ℝ Times Times
local notation "L" => ContinuousLinearMap.inl ℝ Times Times

lemma dlevel {p : Times × Times} (hp : p.1 ∈ A.base) (v : Times × Times) :
    LI.integralDifferential (A.chart p) (fderiv ℝ A.chart p v) = v.1 := by
  have he : LI.integralMap ∘ A.chart =ᶠ[𝓝 p] Prod.fst :=
    (continuousAt_fst.eventually (A.isOpen.eventually_mem hp)).mono A.level
  exact DFunLike.congr_fun (((LI.hasStrictFDerivAt_integralMap
    (A.domain p hp)).hasFDerivAt.comp p
      ((A.smooth p hp).differentiableAt (by simp)).hasFDerivAt).unique
        (hasFDerivAt_fst.congr_of_eventuallyEq he)) v

/-- Restriction of the canonical one-form to the lifted joint level. -/
noncomputable def fibreForm (b t : Times) : Times →L[ℝ] ℝ :=
  (pullForm A.chart (b, t)).comp R

/-- Integral of the fibre form from zero to the specified joint time. -/
noncomputable def generating (p : Times × Times) :=
  ∫ᶜ t in .segment 0 p.2, A.fibreForm p.1 t

lemma generating_deriv {b : Times} (hb : b ∈ A.base) (t : Times) :
    HasFDerivAt (fun s => A.generating (b, s)) (A.fibreForm b t) t := by
  let D := fun s => fderiv ℝ (A.fibreForm b) s
  have hd (s : Times) := (((smooth_pullForm A.chart
    (A.smooth (b, s) hb)).differentiableAt (by simp)).hasFDerivAt.comp s
      ((hasFDerivAt_const (𝕜 := ℝ) b s).prodMk (hasFDerivAt_id s))).clm_comp
        (hasFDerivAt_const (𝕜 := ℝ) R s)
  have hs (s) : HasFDerivAt (A.fibreForm b) (D s) s := (hd s).differentiableAt.hasFDerivAt
  apply hasFDerivWithinAt_univ.mp
  have hconv : Convex ℝ (univ : Set Times) := convex_univ
  refine hconv.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (fun s _ => (hs s).hasFDerivWithinAt) ?_ (mem_univ 0) (mem_univ t)
  intro s _ v _ w _
  have h := skew_pullForm A.chart (A.smooth (b, s) hb) (R v) (R w)
  rw [LI.form_level (A.domain _ hb) _ _ (A.dlevel (p := (b, s)) hb (R v))
    (A.dlevel (p := (b, s)) hb (R w)), sub_self] at h
  rw [(hs s).unique (hd s)]
  simpa using sub_eq_zero.mp h

lemma smooth_generating {p : Times × Times} (hp : p.1 ∈ A.base) :
    ContDiffAt ℝ ∞ A.generating p := by
  let f := fun q : Times × Times => fun u : ℝ => A.fibreForm q.1 (u • q.2) q.2
  have he : A.generating = fun q => ∫ u in Ioc (0 : ℝ) 1, f q u := by
    ext q
    simp [generating, curveIntegral_segment, intervalIntegral.integral_of_le,
      AffineMap.lineMap_apply, f]
  rw [he]
  have ho := A.isOpen.prod (isOpen_univ : IsOpen (univ : Set Times))
  have hs : ContDiffOn ℝ ∞ (Function.uncurry f) ((A.base ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) := by
    intro q hq
    have ht : ContDiffAt ℝ ∞ (fun z : (Times × Times) × ℝ => (z.1.1, z.2 • z.1.2)) q := by
      fun_prop
    have h := smooth_pullForm A.chart (A.smooth (q.1.1, q.2 • q.1.2) hq.1.1)
    exact (((h.comp q ht).clm_comp contDiffAt_const).clm_apply
      contDiffAt_fst.snd).contDiffWithinAt
  exact (hs.parametric_integral ho isCompact_Icc Ioc_subset_Icc_self
    (measure_Ioc_lt_top (μ := volume)).ne).contDiffAt (ho.mem_nhds ⟨hp, mem_univ _⟩)

/-!

## C. Angle covectors and the symplectic form

-/

/-- The base component of the differential of the primitive minus the pulled-back form. -/
noncomputable def angle (p : Times × Times) : Times →L[ℝ] ℝ :=
  (fderiv ℝ A.generating p - pullForm A.chart p).comp L

lemma smooth_angle {p : Times × Times} (hp : p.1 ∈ A.base) :
    ContDiffAt ℝ ∞ A.angle p :=
  (((A.smooth_generating hp).fderiv_right (by simp)).sub
    (smooth_pullForm _ (A.smooth p hp))).clm_comp contDiffAt_const

lemma generating_identity {p : Times × Times} (hp : p.1 ∈ A.base) :
    fderiv ℝ A.generating p - pullForm A.chart p =
      (A.angle p).comp (ContinuousLinearMap.fst ℝ _ _) := by
  obtain ⟨b, t⟩ := p
  let p := (b, t)
  have h := ((A.smooth_generating hp).differentiableAt (by simp)).hasFDerivAt
  have he := (h.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk
    (hasFDerivAt_id p.2))).unique (A.generating_deriv hp p.2)
  apply ContinuousLinearMap.ext
  intro v
  have hzero : (fderiv ℝ A.generating p - pullForm A.chart p) (R v.2) = 0 :=
    sub_eq_zero.mpr (DFunLike.congr_fun he v.2)
  calc
    _ = (fderiv ℝ A.generating p - pullForm A.chart p) (L v.1 + R v.2) := by
      rw [show L v.1 + R v.2 = v by ext <;> simp]
    _ = _ := by rw [map_add, hzero, add_zero]; rfl

lemma canonical {p : Times × Times} (hp : p.1 ∈ A.base) (v w : Times × Times) :
    fderiv ℝ A.angle p w v.1 - fderiv ℝ A.angle p v w.1 =
      liouvilleForm (fderiv ℝ A.chart p v) (fderiv ℝ A.chart p w) -
        liouvilleForm (fderiv ℝ A.chart p w) (fderiv ℝ A.chart p v) := by
  have hs := A.smooth_generating hp
  have hd := (((hs.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.sub ((smooth_pullForm A.chart
      (A.smooth p hp)).differentiableAt (by simp)).hasFDerivAt)
  have ha := ((A.smooth_angle hp).differentiableAt (by simp)).hasFDerivAt.clm_comp
    (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.fst ℝ Times Times) p)
  have he := hd.unique (ha.congr_of_eventuallyEq
    ((continuousAt_fst.eventually (A.isOpen.eventually_mem hp)).mono
      fun q hq => A.generating_identity (p := q) hq))
  have h (a b : Times × Times) :
      fderiv ℝ (fderiv ℝ A.generating) p a b - fderiv ℝ (pullForm A.chart) p a b =
        fderiv ℝ A.angle p a b.1 := by
    simpa using DFunLike.congr_fun (DFunLike.congr_fun he a) b
  rw [← skew_pullForm A.chart (A.smooth p hp), ← h, ← h, hs.isSymmSndFDerivAt (by simp) w v]
  ring

/-!

## D. Periods and actions

-/

lemma pull_period {b : Times} (hb : b ∈ A.base) {l : Times} (hl : l ∈ LI.periods hc y)
    (t : Times) : pullForm A.chart (b, t + l) = pullForm A.chart (b, t) := by
  have he (q : Times × Times) (hq : q.1 ∈ A.base) :
      A.chart (q + (0, l)) = A.chart q := by
    rw [show q + (0, l) = (q.1, q.2+l) by ext <;> simp]
    exact (A.period _ hq _ _).mpr (by simpa)
  have hh : A.chart ∘ (fun q => q + (0, l)) =ᶠ[𝓝 (b, t)] A.chart :=
    (continuousAt_fst.eventually (A.isOpen.eventually_mem hb)).mono he
  have hd := (((A.smooth ((b, t) + (0, l)) (by simpa)).differentiableAt
    (by simp)).hasFDerivAt.comp (b, t) ((hasFDerivAt_id (𝕜 := ℝ) (b, t)).add_const
      (0, l))).congr_of_eventuallyEq hh.symm
  have h₁ : A.chart (b, t+l) = A.chart (b, t) := by simpa using he (b, t) hb
  have h₂ : fderiv ℝ A.chart (b, t) = fderiv ℝ A.chart (b, t+l) := by simpa using hd.fderiv
  unfold pullForm
  rw [h₁, h₂]

/-- The action of a cycle with period vector `l`. -/
noncomputable def action (l b : Times) : ℝ := A.generating (b, l) - A.generating (b, 0)

lemma generating_period {b : Times} (hb : b ∈ A.base) {l : Times} (hl : l ∈ LI.periods hc y)
    (t : Times) : A.generating (b, t+l) - A.generating (b, t) = A.action l b := by
  let f := fun t => A.generating (b, t+l) - A.generating (b, t)
  have hd (s) : HasFDerivAt f (0 : Times →L[ℝ] ℝ) s := by
    have h := ((A.generating_deriv hb (s+l)).comp s
      ((hasFDerivAt_id (𝕜 := ℝ) s).add_const l)).sub (A.generating_deriv hb s)
    simp only [ContinuousLinearMap.comp_id, fibreForm, A.pull_period hb hl, sub_self] at h
    exact h
  simpa [f, action] using is_const_of_fderiv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).fderiv) t 0

lemma angle_period {b : Times} (hb : b ∈ A.base) {l : Times} (hl : l ∈ LI.periods hc y)
    (t : Times) : A.angle (b, t+l) - A.angle (b, t) = fderiv ℝ (A.action l) b := by
  have h (s : Times) := ((A.smooth_generating (p := (b, s)) hb).differentiableAt
    (by simp)).hasFDerivAt.comp b ((hasFDerivAt_id (𝕜 := ℝ) b).prodMk
      (hasFDerivAt_const s b))
  have he := ((h (t+l)).sub (h t)).congr_of_eventuallyEq
    ((A.isOpen.eventually_mem hb).mono fun a ha => (A.generating_period ha hl t).symm)
  rw [he.fderiv]
  ext v
  simp [angle, A.pull_period hb hl]

lemma angle_speed (t v : Times) (i : Fin d) :
    fderiv ℝ A.angle (c, t) (R (Pi.single i 1)) v = v i := by
  have h := A.canonical (p := (c, t)) A.mem (L v) (R (Pi.single i 1))
  have he : A.chart ∘ (fun s => (c, s)) = (fun s => (LI.jointFlow hc s y).val) :=
    funext A.centre
  have hd := (((A.smooth (c, t) A.mem).differentiableAt (by simp)).hasFDerivAt.comp t
    ((hasFDerivAt_const (𝕜 := ℝ) c t).prodMk (hasFDerivAt_id t))).unique
      ((LI.hasStrictFDerivAt_orbit hc y t).hasFDerivAt.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq he))
  have ht : fderiv ℝ A.chart (c, t) (R (Pi.single i 1)) = LI.velocity (A.chart (c, t)) i := by
    rw [A.centre, ← LI.orbitDifferential_single]
    exact DFunLike.congr_fun hd _
  rw [ht, LI.form_velocity (A.domain (c, t) A.mem), A.dlevel (p := (c, t)) A.mem] at h
  simpa using h

lemma angle_speed_apply (t v w : Times) :
    fderiv ℝ A.angle (c, t) (R w) v = ∑ i, w i * v i := by
  have he : w = ∑ i, w i • (Pi.single i 1 : Times) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [he]
  simp only [map_sum, sum_apply, map_smul, smul_apply, A.angle_speed, smul_eq_mul]

lemma action_deriv_centre {l : Times} (hl : l ∈ LI.periods hc y) (v : Times) :
    fderiv ℝ (A.action l) c v = ∑ i, l i * v i := by
  let f := fun t : Times => A.angle (c, t) v
  let g : Times →L[ℝ] ℝ := ∑ i, v i • ContinuousLinearMap.proj i
  have hg (w : Times) : g w = ∑ i, w i * v i := by
    simp [g, sum_apply, mul_comm]
  have hd (t : Times) : HasFDerivAt f g t := by
    have h := (((A.smooth_angle (p := (c, t)) A.mem).differentiableAt
      (by simp)).hasFDerivAt.comp t ((hasFDerivAt_const (𝕜 := ℝ) c t).prodMk
        (hasFDerivAt_id t))).clm_apply (hasFDerivAt_const v t)
    convert h using 1
    · rfl
    ext w
    rw [hg, ← A.angle_speed_apply t v w]
    simp
  have hzero (t) := (hd t).sub (g.hasFDerivAt (x := t))
  have h := is_const_of_fderiv_eq_zero (fun t => (hzero t).differentiableAt)
    (fun t => by rw [(hzero t).fderiv, sub_self]) l 0
  rw [← A.angle_period A.mem hl 0, zero_add]
  simp [f, hg] at h
  simp only [sub_apply]
  linarith

end TorusFamily
end ClassicalMechanics.LiouvilleIntegrableOn
