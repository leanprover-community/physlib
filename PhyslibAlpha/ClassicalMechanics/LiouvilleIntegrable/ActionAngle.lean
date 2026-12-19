/-
Copyright (c) 2026 Code-yD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Code-yD
-/
module
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Normalisation

/-!
# The Liouville–Arnold theorem

A compact connected component of a regular joint level admits action-angle coordinates.

## i. Overview

Use the original period group as the lattice for the angle variables. The chart
is written on the covering space, so its derivative and the canonical form can
be expressed using ordinary Fréchet derivatives. Two parameters give the same
phase point precisely when their actions agree and their angles differ by a period.

The action and angle maps together are a smooth change of coordinates on an open
set of integral values times the whole space of joint times. Composing its inverse
with the family of tori produces the chart. The canonical identity then determines
the Hamiltonian velocity at every point of its image.

## ii. Key results

- `liouville_arnold` constructs an `ActionAngleChart` around the given component.
- `ActionAngleChart.open_range` and `ActionAngleChart.neighbourhood` describe the image.
- `ActionAngleChart.eq_iff` gives the exact identifications on the covering space.
- `ActionAngleChart.hamiltonian` expresses the Hamiltonian as a function of the actions.
- `ActionAngleChart.hamilton_eq` proves Hamilton's equations for linear motion.
- `ActionAngleChart.local_coordinates` gives smooth local inverses.

## iii. Table of contents

- A. Inversion and the change of coordinates
- B. The action-angle chart and the Liouville–Arnold theorem
- C. The image and the period lattice
- D. Hamiltonian motion in action-angle coordinates

## iv. References

See `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Normalisation` for the
action integrals and `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.InvariantTorus`
for the compact torus of joint times modulo periods.
-/
@[expose] public section
open Set Filter Module
open scoped ContDiff Topology
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))
local notation "Times" => (Fin d → ℝ)
local notation "Cylinder" => (Times × Times)

/-!

## A. Inversion and the change of coordinates

-/

private lemma open_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (he : finrank ℝ E = finrank ℝ F)
    {S : Set E} (ho : IsOpen S) (f : E → F)
    (hs : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hi : ∀ x ∈ S, Function.Injective (fderiv ℝ f x)) : IsOpen (f '' S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (show Function.Injective (fderiv ℝ f x).toLinearMap from hi x hx)
  rw [← ((hs x hx).hasStrictFDerivAt_fderiv (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr h)]
  exact image_mem_map (ho.mem_nhds hx)

private lemma smooth_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (ho : IsOpen S)
    {f : E → E} (hi : InjOn f S) {p : E} (hp : p ∈ S)
    (hs : ContDiffAt ℝ ∞ f p) (hd : Function.Injective (fderiv ℝ f p)) :
    ContDiffAt ℝ ∞ (Function.invFunOn f S) (f p) := by
  have h := LinearMap.injective_iff_surjective.mp
    (show Function.Injective (fderiv ℝ f p).toLinearMap from hd)
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ f p)
    (LinearMap.ker_eq_bot.mpr hd) (LinearMap.range_eq_top.mpr h)
  have de : HasFDerivAt f (e : E →L[ℝ] E) p := (hs.differentiableAt (by simp)).hasFDerivAt
  exact (hs.to_localInverse de (by simp)).congr_of_eventuallyEq
    ((hs.hasStrictFDerivAt de (by simp)).localInverse_unique
      ((ho.eventually_mem hp).mono fun _ hq => hi.leftInvOn_invFunOn hq))

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  {LI : LiouvilleIntegrableOn U H} {x : Phase(d)} {c : Fin d → ℝ}
  {hc : IsCompact (connectedComponentIn (LI.jointLevel c) x)}
  {y : connectedComponentIn (LI.jointLevel c) x}

namespace TorusFamily
variable (A : LI.TorusFamily hc y) (B : Basis (Fin d) ℝ (Fin d → ℝ))

/-- The simultaneous change from integral values and joint times to actions and angles. -/
noncomputable def changeCoords (p : Cylinder) : Cylinder := (A.actions B p.1, A.angles B p)

/-- Regularity of the action and angle maps over a given integral value. -/
def Good (b : Times) : Prop :=
  b ∈ A.base ∧ (fderiv ℝ (A.actions B) b).IsInvertible ∧
  Function.Bijective (fun t => A.angles B (b, t)) ∧
  ∀ t, (fderiv ℝ (fun s => A.angles B (b, s)) t).IsInvertible

lemma good_near (hB : Submodule.span ℤ (range B) = (LI.periods hc y).toIntSubmodule) :
    ∃ V ∈ 𝓝 c, IsOpen V ∧ InjOn (A.actions B) V ∧ ∀ b ∈ V, A.Good B b := by
  have hs := A.smooth_actions B A.mem
  have hi : (fderiv ℝ (A.actions B) c).IsInvertible := by
    rw [A.actions_deriv B hB]
    exact ⟨ContinuousLinearEquiv.refl ℝ Times, rfl⟩
  have he := (A.isOpen.eventually_mem A.mem).and
    ((hs.fderiv_right (m := ∞) (by simp)).continuousAt.eventually hi.eventually_nhds)
  have ha := periodic_bijective (LI.periods hc y) (LI.compact_quotient_periods hc y)
    c (A.angles B) (he.mono fun b hb t => ⟨A.smooth_angles B (p := (b, t)) hb.1 hb.2,
      fun _ hl => A.angles_period B hB hb.1 hb.2 hl t⟩) (A.angles_centre B hB)
  obtain ⟨e, heq⟩ := hi
  have hd := hs.hasStrictFDerivAt_fderiv (by simp)
  rw [← heq] at hd
  let g := hd.toOpenPartialHomeomorph (A.actions B)
  obtain ⟨V, hV, ho, hv⟩ := mem_nhds_iff.mp
    (inter_mem (he.and ha) (g.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source))
  exact ⟨V, ho.mem_nhds hv, ho, g.injOn.mono (fun _ h => (hV h).2),
    fun _ h => ⟨(hV h).1.1.1, (hV h).1.1.2, (hV h).1.2⟩⟩

lemma change_regular (p : Cylinder) (hp : A.Good B p.1) :
    ContDiffAt ℝ ∞ (A.changeCoords B) p ∧ Function.Injective (fderiv ℝ (A.changeCoords B) p) := by
  have h := A.smooth_actions B hp.1
  have k := A.smooth_angles B (p := p) hp.1 hp.2.1
  have hd := ((h.differentiableAt (by simp)).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
    (k.differentiableAt (by simp)).hasFDerivAt
  refine ⟨(h.comp p contDiffAt_fst).prodMk k, ?_⟩
  rw [show fderiv ℝ (A.changeCoords B) p = _ from hd.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a, b⟩ hab
  have ha : a = 0 := hp.2.1.injective ((congrArg Prod.fst hab).trans (map_zero _).symm)
  subst a
  have ht := (k.differentiableAt (by simp)).hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  refine Prod.ext rfl ?_
  apply (hp.2.2.2 p.2).injective
  exact (DFunLike.congr_fun ht.fderiv b).trans
    ((congrArg Prod.snd hab).trans (map_zero _).symm)

lemma change_canonical (p : Cylinder) (hp : A.Good B p.1) (v w : Cylinder) :
    pairing (fderiv ℝ (A.changeCoords B) p w).2 (fderiv ℝ (A.changeCoords B) p v).1 -
      pairing (fderiv ℝ (A.changeCoords B) p v).2 (fderiv ℝ (A.changeCoords B) p w).1 =
      liouvilleForm (fderiv ℝ A.chart p v) (fderiv ℝ A.chart p w) -
        liouvilleForm (fderiv ℝ A.chart p w) (fderiv ℝ A.chart p v) := by
  have h := A.smooth_actions B hp.1
  have k := A.smooth_angles B (p := p) hp.1 hp.2.1
  have hd := ((h.differentiableAt (by simp)).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
    (k.differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ (A.changeCoords B) p = _ from hd.fderiv]
  exact A.angles_canonical B hp.1 hp.2.1 v w

end TorusFamily

/-!

## B. The action-angle chart and the Liouville–Arnold theorem

-/

/-- Action-angle coordinates lifted from the quotient by the original time periods. -/
structure ActionAngleChart (LI : LiouvilleIntegrableOn U H)
    (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))
    (y : connectedComponentIn (LI.jointLevel c) x) where
  /-- Open domain of the actions. -/
  base : Set (Fin d → ℝ)
  isOpen : IsOpen base
  /-- Actions of the initial component. -/
  centre : Fin d → ℝ
  mem : centre ∈ base
  /-- Phase point with given actions and lifted angles. -/
  chart : Cylinder → Phase(d)
  /-- Joint integral values as functions of the actions. -/
  values : Times → Times
  smooth (p : Cylinder) : p.1 ∈ base → ContDiffAt ℝ ∞ chart p
  regular (p : Cylinder) : p.1 ∈ base → Function.Injective (fderiv ℝ chart p)
  domain (p : Cylinder) : p.1 ∈ base → chart p ∈ U
  level (p : Cylinder) : p.1 ∈ base → LI.integralMap (chart p) = values p.1
  smooth_values (a : Times) : a ∈ base → ContDiffAt ℝ ∞ values a
  inj_values : InjOn values base
  central : range (fun t => chart (centre, t)) = connectedComponentIn (LI.jointLevel c) x
  period (a : Times) : a ∈ base → ∀ t s, chart (a, t) = chart (a, s) ↔ t-s ∈ LI.periods hc y
  canonical (p : Cylinder) : p.1 ∈ base → ∀ v w : Cylinder,
    liouvilleForm (fderiv ℝ chart p v) (fderiv ℝ chart p w) -
      liouvilleForm (fderiv ℝ chart p w) (fderiv ℝ chart p v) =
        pairing w.2 v.1 - pairing v.2 w.1

namespace TorusFamily

variable (A : LI.TorusFamily hc y) (B : Basis (Fin d) ℝ (Fin d → ℝ))

include A in
lemma chart_exists (hB : Submodule.span ℤ (range B) = (LI.periods hc y).toIntSubmodule) :
    Nonempty (LI.ActionAngleChart hc y) := by
  obtain ⟨V, hv, ho, hi, hg⟩ := A.good_near B hB
  let S : Set Cylinder := V ×ˢ univ
  let G := A.changeCoords B
  let J := A.actions B
  let W := J '' V
  let r := Function.invFunOn G S
  let f := A.chart ∘ r
  have hS : IsOpen S := ho.prod isOpen_univ
  have hW : IsOpen W := open_image rfl ho J
    (fun _ ha => A.smooth_actions B (hg _ ha).1) (fun _ ha => (hg _ ha).2.1.injective)
  have hG : InjOn G S := by
    rintro ⟨a, t⟩ ha ⟨b, s⟩ hb he
    have hab : a = b := hi ha.1 hb.1 (congrArg Prod.fst he)
    subst b
    exact Prod.ext rfl ((hg a ha.1).2.2.1.1 (congrArg Prod.snd he))
  have hpre (q : Cylinder) (hq : q.1 ∈ W) : ∃ p ∈ S, G p = q := by
    obtain ⟨b, hb, he⟩ := hq
    obtain ⟨t, ht⟩ := (hg b hb).2.2.1.2 q.2
    exact ⟨(b, t), ⟨hb, mem_univ _⟩, Prod.ext he ht⟩
  have hr (p : Cylinder) (hp : p ∈ S) : r (G p) = p := hG.leftInvOn_invFunOn hp
  have hf (p : Cylinder) (hp : p ∈ S) : f (G p) = A.chart p := congrArg A.chart (hr p hp)
  have hs (p : Cylinder) (hp : p ∈ S) : ContDiffAt ℝ ∞ f (G p) := by
    obtain ⟨hu, hd⟩ := A.change_regular B p (hg _ hp.1)
    have ht : ContDiffAt ℝ ∞ A.chart (r (G p)) := by
      rw [hr p hp]
      exact A.smooth p (hg _ hp.1).1
    exact ht.comp _ (smooth_inv hS hG hp hu hd)
  have hd (p : Cylinder) (hp : p ∈ S) :
      (fderiv ℝ f (G p)).comp (fderiv ℝ G p) = fderiv ℝ A.chart p := by
    have hu := (A.change_regular B p (hg _ hp.1)).1
    exact (((hs p hp).differentiableAt (by simp)).hasFDerivAt.comp p
      (hu.differentiableAt (by simp)).hasFDerivAt).unique
        (((A.smooth p (hg _ hp.1).1).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
          ((hS.eventually_mem hp).mono hf))
  have hsur (p : Cylinder) (hp : p ∈ S) : Function.Surjective (fderiv ℝ G p) :=
    LinearMap.injective_iff_surjective.mp
      (show Function.Injective (fderiv ℝ G p).toLinearMap from
        (A.change_regular B p (hg _ hp.1)).2)
  have hcV := mem_of_mem_nhds hv
  refine ⟨⟨W, hW, J c, mem_image_of_mem J hcV, f, Function.invFunOn J V,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hpre q hq
    exact hs p hp
  · intro q hq a b hab
    obtain ⟨p, hp, rfl⟩ := hpre q hq
    obtain ⟨u, rfl⟩ := hsur p hp a
    obtain ⟨v, rfl⟩ := hsur p hp b
    have he : u = v := A.regular p (hg _ hp.1).1 (by
      rw [← hd p hp]
      exact hab)
    rw [he]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hpre q hq
    rw [hf p hp]
    exact A.domain p (hg _ hp.1).1
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hpre q hq
    rw [hf p hp, A.level p (hg _ hp.1).1]
    exact (hi.leftInvOn_invFunOn hp.1).symm
  · rintro _ ⟨b, hb, rfl⟩
    exact smooth_inv ho hi hb (A.smooth_actions B (hg b hb).1) (hg b hb).2.1.injective
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
    rw [hi.leftInvOn_invFunOn ha, hi.leftInvOn_invFunOn hb] at he
    rw [he]
  · ext z
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨t, rfl⟩ := (hg c hcV).2.2.1.2 s
      dsimp only
      rw [show (J c, A.angles B (c, t)) = G (c, t) from rfl,
        hf (c, t) ⟨hcV, mem_univ _⟩, A.centre]
      exact (LI.jointFlow hc t y).property
    · intro hz
      obtain ⟨t, ht⟩ := LI.jointFlow_transitive hc y ⟨z, hz⟩
      refine ⟨A.angles B (c, t), ?_⟩
      exact (hf (c, t) ⟨hcV, mem_univ _⟩).trans ((A.centre t).trans (congrArg Subtype.val ht))
  · rintro _ ⟨b, hb, rfl⟩ u v
    have h := hg b hb
    obtain ⟨t, rfl⟩ := h.2.2.1.2 u
    obtain ⟨s, rfl⟩ := h.2.2.1.2 v
    change f (G (b, t)) = f (G (b, s)) ↔ _
    dsimp only
    rw [hf (b, t) ⟨hb, mem_univ _⟩, hf (b, s) ⟨hb, mem_univ _⟩, A.period b h.1]
    constructor
    · intro hl
      have he := A.angles_period B hB h.1 h.2.1 hl s
      rw [add_sub_cancel] at he
      rwa [he, add_sub_cancel_left]
    · intro hl
      have he := A.angles_period B hB h.1 h.2.1 hl s
      rw [add_sub_cancel] at he
      have ht := h.2.2.1.1 he
      have heq := (eq_sub_iff_add_eq'.mpr ht)
      exact heq ▸ hl
  · intro q hq a b
    obtain ⟨p, hp, rfl⟩ := hpre q hq
    obtain ⟨u, rfl⟩ := hsur p hp a
    obtain ⟨v, rfl⟩ := hsur p hp b
    have he (w : Cylinder) : fderiv ℝ f (G p) (fderiv ℝ G p w) = fderiv ℝ A.chart p w :=
      DFunLike.congr_fun (hd p hp) w
    rw [he u, he v]
    exact (A.change_canonical B p (hg _ hp.1) u v).symm

end TorusFamily

/-- The Liouville–Arnold theorem for a nonempty compact component of a regular joint level. -/
lemma liouville_arnold (LI : LiouvilleIntegrableOn U H)
    (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))
    (y : connectedComponentIn (LI.jointLevel c) x) :
    Nonempty (LI.ActionAngleChart hc y) := by
  obtain ⟨A⟩ := LI.exists_torusFamily hc y
  obtain ⟨B, hB⟩ := period_basis (LI.periods hc y) (LI.discrete_periods hc y)
    (LI.compact_quotient_periods hc y)
  exact A.chart_exists B hB

/-!

## C. The image and the period lattice

-/

namespace ActionAngleChart
variable (C : LI.ActionAngleChart hc y)

private lemma dim_eq : finrank ℝ Cylinder = finrank ℝ Phase(d) := by
  simp [Module.finrank_prod, finrank_euclideanSpace]

lemma open_range : IsOpen (C.chart '' (C.base ×ˢ univ)) :=
  open_image dim_eq (C.isOpen.prod isOpen_univ) C.chart
    (fun p hp => C.smooth p hp.1) (fun p hp => C.regular p hp.1)

lemma neighbourhood : connectedComponentIn (LI.jointLevel c) x ⊆ C.chart '' (C.base ×ˢ univ) := by
  rw [← C.central]
  rintro _ ⟨t, rfl⟩
  exact ⟨(C.centre, t), ⟨C.mem, mem_univ _⟩, rfl⟩

lemma eq_iff {p q : Cylinder} (hp : p.1 ∈ C.base) (hq : q.1 ∈ C.base) :
    C.chart p = C.chart q ↔ p.1 = q.1 ∧ p.2-q.2 ∈ LI.periods hc y := by
  obtain ⟨a, t⟩ := p
  obtain ⟨b, s⟩ := q
  change C.chart (a, t) = C.chart (b, s) ↔ a = b ∧ t-s ∈ LI.periods hc y
  constructor
  · intro he
    have hab : a = b := C.inj_values hp hq
      ((C.level _ hp).symm.trans ((congrArg LI.integralMap he).trans (C.level _ hq)))
    subst b
    exact ⟨rfl, (C.period a hp t s).mp he⟩
  · rintro ⟨rfl, h⟩
    exact (C.period a hp t s).mpr h

/-!

## D. Hamiltonian motion in action-angle coordinates

-/

/-- The Hamiltonian depends only on the actions. -/
lemma hamiltonian :
    ∃ K : Times → ℝ, ContDiffOn ℝ ∞ K C.base ∧
      ∀ p : Cylinder, p.1 ∈ C.base → H (C.chart p).1 (C.chart p).2 = K p.1 := by
  obtain ⟨i, hi⟩ := LI.exists_hamiltonian
  refine ⟨fun a => C.values a i, fun a ha =>
    (contDiffAt_pi.mp (C.smooth_values a ha) i).contDiffWithinAt, fun p hp => ?_⟩
  refine (congrArg (fun F => F (C.chart p).1 (C.chart p).2) hi.symm).trans ?_
  exact congrFun (C.level p hp) i

/-- Angular frequencies of the flow of the selected first integral. -/
noncomputable def frequency (a : Times) (i : Fin d) : Times :=
  fun j => fderiv ℝ C.values a (Pi.single j 1) i

lemma velocity_eq {p : Cylinder} (hp : p.1 ∈ C.base) (i : Fin d) :
    fderiv ℝ C.chart p (0, C.frequency p.1 i) = LI.velocity (C.chart p) i := by
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim_eq).mp
    (show Function.Injective (fderiv ℝ C.chart p).toLinearMap from C.regular p hp)
  obtain ⟨v, hv⟩ := hsur (LI.velocity (C.chart p) i)
  change fderiv ℝ C.chart p v = _ at hv
  have hD := (LI.hasStrictFDerivAt_integralMap (C.domain p hp)).hasFDerivAt.comp p
    ((C.smooth p hp).differentiableAt (by simp)).hasFDerivAt
  have hE := (((C.smooth_values _ hp).differentiableAt (by simp)).hasFDerivAt.comp p
    hasFDerivAt_fst).congr_of_eventuallyEq
      (show LI.integralMap ∘ C.chart =ᶠ[𝓝 p] C.values ∘ Prod.fst from
        (continuousAt_fst.eventually (C.isOpen.eventually_mem hp)).mono C.level)
  have h (w : Cylinder) :
      pairing v.2 w.1 - pairing w.2 v.1 = fderiv ℝ C.values p.1 w.1 i := by
    rw [← C.canonical p hp w v, hv, LI.form_velocity (C.domain p hp)]
    exact congrFun (DFunLike.congr_fun (hD.unique hE) w) i
  have he : v = (0, C.frequency p.1 i) := by
    apply Prod.ext
    · ext j
      simpa [pairing_single] using h (0, Pi.single j 1)
    · ext j
      simpa [pairing_comm _ (Pi.single j 1), pairing_single, frequency] using
        h (Pi.single j 1, 0)
  rwa [← he]

/-- At fixed actions, constant angular speed gives the Hamiltonian vector field. -/
lemma linear_motion {a : Times} (ha : a ∈ C.base) (i : Fin d) (θ : Times) (s : ℝ) :
    HasDerivAt (fun t : ℝ => C.chart (a, θ + t • C.frequency a i))
      (LI.velocity (C.chart (a, θ + s • C.frequency a i)) i) s := by
  have h := (hasDerivAt_const s a).prodMk
    (((hasDerivAt_id' s).smul_const (C.frequency a i)).const_add θ)
  have hs := ((C.smooth (a, θ + s • C.frequency a i) ha).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt s h
  simpa [C.velocity_eq (p := (a, θ + s • C.frequency a i)) ha i, Function.comp_def] using hs

open Time

/-- Straight-line motion at the Hamiltonian frequency solves Hamilton's equations. -/
lemma hamilton_eq :
    ∃ i, LI.f i = H ∧ ∀ a ∈ C.base, ∀ θ : Times,
      let γ := fun t : Time => C.chart (a, θ + toRealCLE t • C.frequency a i)
      hamiltonEqOp (fun _ => H) (fun t => (γ t).1) (fun t => (γ t).2) = 0 := by
  obtain ⟨i, hi⟩ := LI.exists_hamiltonian
  refine ⟨i, hi, fun a ha θ => ?_⟩
  simp only [hamiltonEqOp_eq_zero_iff_hamiltons_equations]
  constructor
  · intro t
    have h := (C.linear_motion ha i θ (toRealCLE t)).snd
    simp only [velocity, hi] at h
    exact deriv_comp_toRealCLE_of_hasDerivAt _ t _ h
  · intro t
    have h := (C.linear_motion ha i θ (toRealCLE t)).fst
    simp only [velocity, hi] at h
    exact deriv_comp_toRealCLE_of_hasDerivAt _ t _ h

/-- Local branches of the inverse recover actions and a lift of the angles. -/
lemma local_coordinates {p : Cylinder} (hp : p.1 ∈ C.base) :
    ∃ g : Phase(d) → Cylinder, ContDiffAt ℝ ∞ g (C.chart p) ∧
      (∀ᶠ q in 𝓝 p, g (C.chart q) = q) ∧ (∀ᶠ z in 𝓝 (C.chart p), C.chart (g z) = z) := by
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim_eq).mp
    (show Function.Injective (fderiv ℝ C.chart p).toLinearMap from C.regular p hp)
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ C.chart p)
    (LinearMap.ker_eq_bot.mpr (C.regular p hp)) (LinearMap.range_eq_top.mpr h)
  have hs := C.smooth p hp
  have hd : HasFDerivAt C.chart (e : Cylinder →L[ℝ] Phase(d)) p :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have ht := hs.hasStrictFDerivAt hd (by simp)
  exact ⟨_, hs.to_localInverse hd (by simp), ht.eventually_left_inverse,
    ht.eventually_right_inverse⟩

end ActionAngleChart
end ClassicalMechanics.LiouvilleIntegrableOn
