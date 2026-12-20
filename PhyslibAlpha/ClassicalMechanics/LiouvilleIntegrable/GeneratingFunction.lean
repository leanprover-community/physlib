/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.TorusFamily

/-!
# A generating function on the covering space of the tori

Integration of the canonical one-form gives the action of each cycle.

## i. Overview

The canonical one-form evaluates a displacement against momentum. Its exterior
derivative vanishes along each joint level, since the Hamiltonian velocities
span the tangent space. On the vector space of joint times the restricted
one-form therefore has a primitive, obtained by integrating on radial segments.

Subtract the pulled-back canonical one-form from the differential of the generating
function. Its component along the base gives the angle covector. The increment of
the generating function along a period is an action, and its differential is the
increment of the angle. On the central torus this differential is explicit.

The sign convention agrees with `IsSymplecticGradient` in
`PhyslibAlpha.ClassicalMechanics.MomentMap.Basic`. For a first integral `F` with
velocity `X`, `form_velocity` gives `σ(v, X) = DF(v)`, hence `σ(X, v) = -DF(v)`.
Here the identity holds on the regular domain, while the predicate is global.

## ii. Key results

- `TorusFamily.generatingFunction_deriv` identifies the derivative along a level.
- `TorusFamily.canonical` computes the symplectic form in lifted coordinates.
- `TorusFamily.angle_period` relates the changes in angle to the actions.
- `TorusFamily.action_deriv_centre` computes action derivatives at the original level.

## iii. Table of contents

- A. The canonical one-form
- B. Integration along the fibres
- C. Angle covectors and the symplectic form
- D. Periods and actions

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10, §49.
  [ref: arnold_mechanics]

The family of tori is constructed in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.TorusFamily`.
The Poincaré lemma is from `Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare`.
-/
@[expose] public section
open CanonicalForm Set Filter MeasureTheory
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

/-- Contracting the symplectic form with a velocity recovers its first integral's
differential. -/
lemma form_velocity (hx : x ∈ U) (v : Phase(d)) (i : Fin d) :
    liouvilleForm v (LI.velocity x i) - liouvilleForm (LI.velocity x i) v =
      LI.integralDifferential x v i := by
  rw [LI.velocity_eq_symplecticSharp hx]
  exact (congrArg (· - _) (real_inner_comm _ v.1)).trans (symplecticSharp_pair _ v)

/-- The symplectic form vanishes on tangent vectors to a regular joint level. -/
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

/-!

## B. Integration along the fibres

-/

namespace TorusFamily

variable {LI : LiouvilleIntegrableOn U H} {c : Fin d → ℝ}
  {hc : IsCompact (connectedComponentIn (LI.jointLevel c) x)}
  {y : connectedComponentIn (LI.jointLevel c) x} (A : LI.TorusFamily hc y)
local notation "R" => ContinuousLinearMap.inr ℝ Times Times
local notation "L" => ContinuousLinearMap.inl ℝ Times Times

/-- Changing the joint times leaves all first integrals fixed to first order. -/
lemma integralDifferential_fderiv_chart {p : Times × Times} (hp : p.1 ∈ A.base)
    (v : Times × Times) :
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
noncomputable def generatingFunction (p : Times × Times) :=
  ∫ᶜ t in .segment 0 p.2, A.fibreForm p.1 t

/-- On each fibre the generating function is a primitive of the canonical one-form. -/
lemma generatingFunction_deriv {b : Times} (hb : b ∈ A.base) (t : Times) :
    HasFDerivAt (fun s => A.generatingFunction (b, s)) (A.fibreForm b t) t := by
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
  rw [LI.form_level (A.domain _ hb) _ _ (A.integralDifferential_fderiv_chart (p := (b, s)) hb (R v))
    (A.integralDifferential_fderiv_chart (p := (b, s)) hb (R w)), sub_self] at h
  rw [(hs s).unique (hd s)]
  simpa using sub_eq_zero.mp h

/-- The generating function varies smoothly with integral values and joint times. -/
lemma smooth_generatingFunction {p : Times × Times} (hp : p.1 ∈ A.base) :
    ContDiffAt ℝ ∞ A.generatingFunction p := by
  let f := fun q : Times × Times => fun u : ℝ => A.fibreForm q.1 (u • q.2) q.2
  have he : A.generatingFunction = fun q => ∫ u in Ioc (0 : ℝ) 1, f q u := by
    ext q
    simp [generatingFunction, curveIntegral_segment, intervalIntegral.integral_of_le,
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
  (fderiv ℝ A.generatingFunction p - pullForm A.chart p).comp L

/-- The angle covector depends smoothly on the point of the lifted family. -/
lemma smooth_angle {p : Times × Times} (hp : p.1 ∈ A.base) :
    ContDiffAt ℝ ∞ A.angle p :=
  (((A.smooth_generatingFunction hp).fderiv_right (by simp)).sub
    (smooth_pullForm _ (A.smooth p hp))).clm_comp contDiffAt_const

/-- The generating function separates the canonical one-form and the angle term. -/
lemma generatingFunction_identity {p : Times × Times} (hp : p.1 ∈ A.base) :
    fderiv ℝ A.generatingFunction p - pullForm A.chart p =
      (A.angle p).comp (ContinuousLinearMap.fst ℝ _ _) := by
  obtain ⟨b, t⟩ := p
  let p := (b, t)
  have h := ((A.smooth_generatingFunction hp).differentiableAt (by simp)).hasFDerivAt
  have he := (h.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk
    (hasFDerivAt_id p.2))).unique (A.generatingFunction_deriv hp p.2)
  apply ContinuousLinearMap.ext
  intro v
  have hzero : (fderiv ℝ A.generatingFunction p - pullForm A.chart p) (R v.2) = 0 :=
    sub_eq_zero.mpr (DFunLike.congr_fun he v.2)
  calc
    _ = (fderiv ℝ A.generatingFunction p - pullForm A.chart p) (L v.1 + R v.2) := by
      rw [show L v.1 + R v.2 = v by ext <;> simp]
    _ = _ := by rw [map_add, hzero, add_zero]; rfl

/-- The angle covectors and integral values reproduce the symplectic form. -/
lemma canonical {p : Times × Times} (hp : p.1 ∈ A.base) (v w : Times × Times) :
    fderiv ℝ A.angle p w v.1 - fderiv ℝ A.angle p v w.1 =
      liouvilleForm (fderiv ℝ A.chart p v) (fderiv ℝ A.chart p w) -
        liouvilleForm (fderiv ℝ A.chart p w) (fderiv ℝ A.chart p v) := by
  have hs := A.smooth_generatingFunction hp
  have hd := (((hs.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.sub ((smooth_pullForm A.chart
      (A.smooth p hp)).differentiableAt (by simp)).hasFDerivAt)
  have ha := ((A.smooth_angle hp).differentiableAt (by simp)).hasFDerivAt.clm_comp
    (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.fst ℝ Times Times) p)
  have he := hd.unique (ha.congr_of_eventuallyEq
    ((continuousAt_fst.eventually (A.isOpen.eventually_mem hp)).mono
      fun q hq => A.generatingFunction_identity (p := q) hq))
  have h (a b : Times × Times) :
      fderiv ℝ (fderiv ℝ A.generatingFunction) p a b - fderiv ℝ (pullForm A.chart) p a b =
        fderiv ℝ A.angle p a b.1 := by
    simpa using DFunLike.congr_fun (DFunLike.congr_fun he a) b
  rw [← skew_pullForm A.chart (A.smooth p hp), ← h, ← h, hs.isSymmSndFDerivAt (by simp) w v]
  ring

/-!

## D. Periods and actions

-/

/-- Returning along a period preserves the pulled-back canonical one-form. -/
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
noncomputable def action (l b : Times) : ℝ :=
  A.generatingFunction (b, l) - A.generatingFunction (b, 0)

/-- Each period increases the generating function by its cycle integral. -/
lemma generatingFunction_period {b : Times} (hb : b ∈ A.base) {l : Times} (hl : l ∈ LI.periods hc y)
    (t : Times) : A.generatingFunction (b, t+l) - A.generatingFunction (b, t) = A.action l b := by
  let f := fun t => A.generatingFunction (b, t+l) - A.generatingFunction (b, t)
  have hd (s) : HasFDerivAt f (0 : Times →L[ℝ] ℝ) s := by
    have h := ((A.generatingFunction_deriv hb (s+l)).comp s
      ((hasFDerivAt_id (𝕜 := ℝ) s).add_const l)).sub (A.generatingFunction_deriv hb s)
    simp only [ContinuousLinearMap.comp_id, fibreForm, A.pull_period hb hl, sub_self] at h
    exact h
  simpa [f, action] using is_const_of_fderiv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).fderiv) t 0

/-- Appending a closed cycle adds its action to the accumulated integral. -/
lemma action_add_of_period {b : Times} (hb : b ∈ A.base) {l : Times}
    (hl : l ∈ LI.periods hc y) (t : Times) :
    A.action (t + l) b = A.action t b + A.action l b := by
  rw [← A.generatingFunction_period hb hl t, action, action]
  ring

/-- The increment of the angle covector is the differential of the cycle integral. -/
lemma angle_period {b : Times} (hb : b ∈ A.base) {l : Times} (hl : l ∈ LI.periods hc y)
    (t : Times) : A.angle (b, t+l) - A.angle (b, t) = fderiv ℝ (A.action l) b := by
  have h (s : Times) := ((A.smooth_generatingFunction (p := (b, s)) hb).differentiableAt
    (by simp)).hasFDerivAt.comp b ((hasFDerivAt_id (𝕜 := ℝ) b).prodMk
      (hasFDerivAt_const s b))
  have he := ((h (t+l)).sub (h t)).congr_of_eventuallyEq
    ((A.isOpen.eventually_mem hb).mono fun a ha => (A.generatingFunction_period ha hl t).symm)
  rw [he.fderiv]
  ext v
  simp [angle, A.pull_period hb hl]

/-- Each central clock advances the corresponding angle covector component at unit speed. -/
lemma angle_speed (t v : Times) (i : Fin d) :
    fderiv ℝ A.angle (c, t) (R (Pi.single i 1)) v = v i := by
  have h := A.canonical (p := (c, t)) A.mem (L v) (R (Pi.single i 1))
  have he : A.chart ∘ (fun s => (c, s)) = (fun s => (LI.jointFlow hc s y).val) :=
    funext A.centre
  have hd := (((A.smooth (c, t) A.mem).differentiableAt (by simp)).hasFDerivAt.comp t
    ((hasFDerivAt_const (𝕜 := ℝ) c t).prodMk (hasFDerivAt_id t))).unique
      ((LI.hasStrictFDerivAt_jointFlow hc y t).hasFDerivAt.congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq he))
  have ht : fderiv ℝ A.chart (c, t) (R (Pi.single i 1)) = LI.velocity (A.chart (c, t)) i := by
    rw [A.centre, ← LI.orbitDifferential_single]
    exact DFunLike.congr_fun hd _
  rw [ht, LI.form_velocity (A.domain (c, t) A.mem),
    A.integralDifferential_fderiv_chart (p := (c, t)) A.mem] at h
  simpa using h

/-- On the central torus the angle covector advances by the joint time displacement. -/
lemma angle_speed_apply (t v w : Times) :
    fderiv ℝ A.angle (c, t) (R w) v = ∑ i, w i * v i := by
  have he : w = ∑ i, w i • (Pi.single i 1 : Times) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [he]
  simp only [map_sum, sum_apply, map_smul, smul_apply, A.angle_speed, smul_eq_mul]

/-- On the central torus the angle increment pairs each joint time with the base displacement. -/
lemma angle_sub_zero (l v : Times) :
    (A.angle (c, l) - A.angle (c, 0)) v = pairing l v := by
  let f := fun t : Times => A.angle (c, t) v
  let g := pairing v
  have hg (w : Times) : g w = ∑ i, w i * v i := by
    rw [show g = pairing v from rfl, pairing_comm, pairing_apply]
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
  simp [f, hg] at h
  rw [sub_apply, pairing_apply]
  linarith

/-- At the central level the differential of a cycle integral is its period vector. -/
lemma action_deriv_centre {l : Times} (hl : l ∈ LI.periods hc y) (v : Times) :
    fderiv ℝ (A.action l) c v = ∑ i, l i * v i := by
  rw [← A.angle_period A.mem hl 0, zero_add, A.angle_sub_zero, pairing_apply]

end TorusFamily
end ClassicalMechanics.LiouvilleIntegrableOn
