/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.ActionAngleChart

/-!
# The quotient action-angle chart

The action-angle chart descends to the quotient and describes every differentiable solution.

## i. Overview

By `standard_torus` in `InvariantTorus`, the central component is a product of
circles. Across neighbouring levels, the lifted chart and the projection onto the
quotient identify exactly the same points.
Both are quotient maps, giving a homeomorphism onto an open neighbourhood of the
component. Smoothness and preservation of the symplectic form are expressed on
local lifts of this homeomorphism.

Write `θ` for a lifted angle and `I` for the actions. A basis `B` of the real time
space generates the period group over the integers. The angle in direction `i`
is `B.equivFun θ i` modulo one, represented by `UnitAddCircle`. Its conjugate action
is `pairing (B i) I`, the integral of momentum against displacement along that cycle
by `TorusFamily.pairing_action`. These coordinates measure a full turn as one.

To compare solutions, the set of times at which they agree is closed by continuity
and open by local ODE uniqueness. Only the explicit solution needs to be known
in advance to stay in the regular domain.

## ii. Key results

- `ActionAngleChart.symplectic_quotient` descends the canonical chart to the torus.
- `ActionAngleChart.unique_linear_motion` identifies any differentiable trajectory
  through a chart point with its unique straight-line evolution.
- `compact_component_full_level` removes the restriction to the regular domain.

## iii. Table of contents

- A. Descent of the action-angle chart
- B. Uniqueness of Hamiltonian motion
- C. Components of the full joint level

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10, §49.
  [ref: arnold_mechanics]

The lifted coordinates are constructed in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.ActionAngleChart`.
The cycle integrals and their normalisation are described in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.NormalisedAngles`.
-/

@[expose] public section
open CanonicalForm Set Filter Module Topology
open scoped ContDiff
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))
local notation "Times" => (Fin d → ℝ)
local notation "Cylinder" => (Times × Times)

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)} {c : Fin d → ℝ}
  (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

/-!

## A. Descent of the action-angle chart

-/

namespace ActionAngleChart
variable {LI hc} {y : connectedComponentIn (LI.jointLevel c) x} (C : LI.ActionAngleChart hc y)

/-- The image of the chart is a neighbourhood of the entire original component. -/
lemma mem_nhdsSet : C.chart '' (C.base ×ˢ univ) ∈ 𝓝ˢ (connectedComponentIn (LI.jointLevel c) x) :=
  C.open_range.mem_nhdsSet.mpr C.neighbourhood

private lemma open_lift : IsOpenMap (fun p : C.base × Times => C.chart (p.1, p.2)) := by
  intro V hV
  let j : C.base × Times → Cylinder := Prod.map Subtype.val id
  have ho : IsOpen (j '' V) :=
    (C.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.prodMap IsOpenMap.id) V hV
  rw [show (fun p : C.base × Times => C.chart (p.1, p.2)) = C.chart ∘ j from rfl, image_comp]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨g, hg, hl, hr⟩ := C.local_coordinates (p := j p) p.1.property
  have ht : Tendsto g (𝓝 (C.chart (j p))) (𝓝 (j p)) := by
    simpa only [hl.self_of_nhds] using hg.continuousAt.tendsto
  filter_upwards [ht.eventually (ho.eventually_mem (mem_image_of_mem j hp)), hr] with z hz he
  exact ⟨g z, hz, he⟩

/-- The lifted chart descends to a homeomorphism on the product with the time torus. -/
lemma quotient_chart :
    ∃ e : (C.base × (Times ⧸ LI.periods hc y)) ≃ₜ (C.chart '' (C.base ×ˢ univ)),
      ∀ (a : C.base) (t : Times), (e (a, QuotientAddGroup.mk t)).val = C.chart (a, t) := by
  let q : Times → Times ⧸ LI.periods hc y := QuotientAddGroup.mk
  have hq : IsQuotientMap (Prod.map (id : C.base → C.base) q) := by
    apply (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).isQuotientMap
    · exact continuous_id.prodMap (QuotientAddGroup.isQuotientMap_mk _).continuous
    · rintro ⟨a, z⟩
      obtain ⟨t, rfl⟩ := (show Function.Surjective q from QuotientAddGroup.mk_surjective) z
      exact ⟨(a, t), rfl⟩
  let f : C.base × Times → (C.chart '' (C.base ×ˢ univ)) :=
    fun p => ⟨C.chart (p.1, p.2), (p.1, p.2), ⟨p.1.property, mem_univ _⟩, rfl⟩
  have hf : IsQuotientMap f := by
    apply (C.open_lift.codRestrict (fun p => (f p).property)).isQuotientMap
    · apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro p
      have ht : Continuous (fun z : C.base × Times => ((z.1 : Times), z.2)) := by fun_prop
      exact (C.smooth (p.1, p.2) p.1.property).continuousAt.comp
        (f := fun z : C.base × Times => ((z.1 : Times), z.2)) (ht.continuousAt (x := p))
    · rintro ⟨_, ⟨⟨a, t⟩, ha, rfl⟩⟩
      exact ⟨(⟨a, ha.1⟩, t), rfl⟩
  have he (p r : C.base × Times) : Prod.map id q p = Prod.map id q r ↔ f p = f r := by
    rw [Prod.ext_iff, Subtype.ext_iff (a1 := f p) (a2 := f r)]
    simp only [Prod.map_fst, Prod.map_snd, id_eq, f]
    rw [C.eq_iff p.1.property r.1.property, Subtype.ext_iff, QuotientAddGroup.eq_iff_sub_mem]
  obtain ⟨e, he'⟩ := PeriodLattice.homeomorph_of_same_fibres hq hf he
  exact ⟨e, fun a t => congrArg Subtype.val (he' (a, t))⟩

/-- Lift a quotient chart to real angles. The value outside the action domain is arbitrary. -/
noncomputable def liftAngles
    (e : (C.base × (Times ⧸ LI.periods hc y)) ≃ₜ (C.chart '' (C.base ×ˢ univ)))
    (p : Cylinder) : Phase(d) := by
  classical
  exact if h : p.1 ∈ C.base then (e (⟨p.1, h⟩, QuotientAddGroup.mk p.2)).val else 0

/-- The quotient chart is a homeomorphism onto an open neighbourhood of the component.
Its lift is locally smoothly invertible and pulls the symplectic form back to dI ∧ dθ. -/
lemma symplectic_quotient :
    ∃ e : (C.base × (Times ⧸ LI.periods hc y)) ≃ₜ (C.chart '' (C.base ×ˢ univ)),
      IsOpen (C.chart '' (C.base ×ˢ univ)) ∧
      C.chart '' (C.base ×ˢ univ) ∈ 𝓝ˢ (connectedComponentIn (LI.jointLevel c) x) ∧
      ∀ p : Cylinder, p.1 ∈ C.base →
        C.liftAngles e p = C.chart p ∧ ContDiffAt ℝ ∞ (C.liftAngles e) p ∧
        (∃ g : Phase(d) → Cylinder, ContDiffAt ℝ ∞ g (C.liftAngles e p) ∧
          (∀ᶠ q in 𝓝 p, g (C.liftAngles e q) = q) ∧
          (∀ᶠ z in 𝓝 (C.liftAngles e p), C.liftAngles e (g z) = z)) ∧
        ∀ v w : Cylinder,
          liouvilleForm (fderiv ℝ (C.liftAngles e) p v) (fderiv ℝ (C.liftAngles e) p w) -
          liouvilleForm (fderiv ℝ (C.liftAngles e) p w) (fderiv ℝ (C.liftAngles e) p v) =
            pairing w.2 v.1 - pairing v.2 w.1 := by
  obtain ⟨e, he⟩ := C.quotient_chart
  refine ⟨e, C.open_range, C.mem_nhdsSet, fun p hp => ?_⟩
  have hl : C.liftAngles e =ᶠ[𝓝 p] C.chart := by
    filter_upwards [continuousAt_fst.eventually (C.isOpen.eventually_mem hp)] with q hq
    rw [liftAngles, dite_eq_left hq]
    exact he ⟨q.1, hq⟩ q.2
  refine ⟨hl.self_of_nhds, (C.smooth p hp).congr_of_eventuallyEq hl, ?_, ?_⟩
  · obtain ⟨g, hg, h₁, h₂⟩ := C.local_coordinates hp
    rw [hl.self_of_nhds]
    refine ⟨g, hg, ?_, ?_⟩
    · filter_upwards [hl, h₁] with q hq heq
      rwa [hq]
    · have ht : Tendsto g (𝓝 (C.chart p)) (𝓝 p) := by
        simpa only [h₁.self_of_nhds] using hg.continuousAt.tendsto
      filter_upwards [ht.eventually hl, h₂] with z hz hez
      exact hz.trans hez
  · rw [hl.fderiv_eq]
    exact C.canonical p hp

/-!

## B. Uniqueness of Hamiltonian motion

-/

open Time

private lemma solution_unique {i : Fin d} {f g : ℝ → Phase(d)} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (LI.velocity (f t) i) t)
    (hg : ∀ t, HasDerivAt g (LI.velocity (g t) i) t)
    (hu : ∀ t, g t ∈ U) (he : f s = g s) : f = g := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have ho : IsOpen {t | f t = g t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t (ht : f t = g t)
    obtain ⟨L, V, hV, hL⟩ :=
      ((LI.contDiffAt_velocity (hu t) i).of_le (by simp)).exists_lipschitzOnWith
    have hV' : V ∈ 𝓝 (f t) := by rw [ht]; exact hV
    exact ODE_solution_unique_of_eventually (v := fun _ z => LI.velocity z i) (s := fun _ => V)
      (Eventually.of_forall fun _ => hL)
      ((Eventually.of_forall hf).and (cf.continuousAt.eventually hV'))
      ((Eventually.of_forall hg).and (cg.continuousAt.eventually hV)) ht
  have hcl : IsClopen {t | f t = g t} := ⟨isClosed_eq cf cg, ho⟩
  exact funext fun t => (show t ∈ {t | f t = g t} by rw [hcl.eq_univ ⟨s, he⟩]; trivial)

/-- Every differentiable solution through a chart point has fixed actions and linear
angles for all time. The initial instant and the lift of the initial angle are arbitrary. -/
lemma unique_linear_motion {i : Fin d} (hi : LI.f i = H)
    {a : Times} (ha : a ∈ C.base) {θ : Times} {p q : Time → Coord(d)}
    (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (heq : hamiltonEqOp (fun _ => H) p q = 0)
    {s : Time} (hs : (p s, q s) = C.chart (a, θ)) (t : Time) :
    (p t, q t) = C.chart (a, θ + (toRealCLE t - toRealCLE s) • C.frequency a i) := by
  let f := fun u : ℝ => (p (toRealCLE.symm u), q (toRealCLE.symm u))
  let g := fun u : ℝ => C.chart (a, θ + (u - toRealCLE s) • C.frequency a i)
  have hf (u) : HasDerivAt f (LI.velocity (f u) i) u := by
    obtain ⟨h₁, h₂⟩ := (hamiltonEqOp_eq_zero_iff_hamiltons_equations _ _ _).mp heq
    have h := (hasDerivAt_comp_toRealCLE_symm p u (hp _)).prodMk
      (hasDerivAt_comp_toRealCLE_symm q u (hq _))
    rw [h₁, h₂] at h
    simpa only [f, velocity, hi] using h
  have hg (u) : HasDerivAt g (LI.velocity (g u) i) u :=
    (C.linear_motion ha i θ (u - toRealCLE s)).comp_sub_const u (toRealCLE s)
  have hinit : f (toRealCLE s) = g (toRealCLE s) := by simp [f, g, hs]
  have h := solution_unique hf hg (fun u => C.domain (a, _) ha) hinit
  simpa [f, g] using congrFun h (toRealCLE t)

/-!

## C. Components of the full joint level

-/

/-- A compact set of period representatives covers the entire fibre. -/
lemma compact_fibre {a : Times} (ha : a ∈ C.base) :
    IsCompact (range (fun t => C.chart (a, t))) := by
  obtain ⟨K, hK, hr⟩ := PeriodLattice.exists_compact_representatives (LI.periods hc y)
    (LI.compact_quotient_periods hc y)
  have ht : Continuous (fun t => C.chart (a, t)) :=
    continuous_iff_continuousAt.mpr fun t => (C.smooth (a, t) ha).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have he : range (fun t => C.chart (a, t)) = (fun t => C.chart (a, t)) '' K := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, hl⟩ := hr t
    exact ⟨s, hs, ((C.period a ha t s).mpr hl).symm⟩
  rw [he]
  exact hK.image ht

/-- Each torus is a whole component, both for the level inside the regular domain
and for the unrestricted level. Any intermediate set gives the same component. -/
lemma fibre_component {a : Times} (ha : a ∈ C.base) (θ : Times)
    {S : Set Phase(d)} (hl : LI.jointLevel (C.values a) ⊆ S)
    (hu : S ⊆ {z | LI.integralMap z = C.values a}) :
    range (fun t => C.chart (a, t)) = connectedComponentIn S (C.chart (a, θ)) := by
  let T := range (fun t => C.chart (a, t))
  let W := C.chart '' (C.base ×ˢ univ)
  let K := connectedComponentIn S (C.chart (a, θ))
  have hTW : T ⊆ W := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(a, t), ⟨ha, mem_univ _⟩, rfl⟩
  have hTS : T ⊆ S := by
    rintro _ ⟨t, rfl⟩
    exact hl ⟨C.domain (a, t) ha, congrFun (C.level (a, t) ha)⟩
  have hKW : K ∩ W ⊆ T := by
    rintro _ ⟨hk, ⟨⟨b, t⟩, hb, rfl⟩⟩
    have he : C.values b = C.values a :=
      (C.level (b, t) hb.1).symm.trans (hu (connectedComponentIn_subset _ _ hk))
    obtain rfl : b = a := C.inj_values hb.1 ha he
    exact ⟨t, rfl⟩
  have hθ : C.chart (a, θ) ∈ T := ⟨θ, rfl⟩
  have hconn : IsPreconnected K := isPreconnected_connectedComponentIn
  apply Subset.antisymm
  · have ht : Continuous (fun t => C.chart (a, t)) :=
      continuous_iff_continuousAt.mpr fun t => (C.smooth (a, t) ha).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
    exact (isPreconnected_range ht).subset_connectedComponentIn hθ hTS
  · intro z hz
    by_contra hn
    have hcover : K ⊆ W ∪ Tᶜ := fun u _ => or_iff_not_imp_left.mpr fun h h' => h (hTW h')
    obtain ⟨v, hv, hw, hnot⟩ := hconn W Tᶜ C.open_range
      (C.compact_fibre ha).isClosed.isOpen_compl hcover
      ⟨_, mem_connectedComponentIn (hTS hθ), hTW hθ⟩ ⟨z, hz, hn⟩
    exact hnot (hKW ⟨hv, hw⟩)

end ActionAngleChart

/-- Use the given point as the base point for the period group. The initial angle may vary. -/
lemma liouville_arnold_at (hx : x ∈ LI.jointLevel c) :
    Nonempty (LI.ActionAngleChart hc ⟨x, mem_connectedComponentIn hx⟩) :=
  LI.liouville_arnold hc _

include hc in
/-- A compact regular component remains a component of the unrestricted joint level. -/
lemma compact_component_full_level (hx : x ∈ LI.jointLevel c) :
    connectedComponentIn (LI.jointLevel c) x =
      connectedComponentIn {z | LI.integralMap z = c} x := by
  obtain ⟨C⟩ := LI.liouville_arnold_at hc hx
  obtain ⟨θ, hθ⟩ := (show x ∈ range (fun t => C.chart (C.centre, t)) by
    rw [C.central]
    exact mem_connectedComponentIn hx)
  dsimp only at hθ
  have hval : c = C.values C.centre := (funext hx.2 : LI.integralMap x = c).symm.trans
    ((congrArg LI.integralMap hθ.symm).trans (C.level (C.centre, θ) C.mem))
  have h := C.fibre_component C.mem θ (S := {z | LI.integralMap z = c})
    (fun z hz => (funext hz.2 : LI.integralMap z = C.values C.centre).trans hval.symm)
    (fun z hz => (show LI.integralMap z = c from hz).trans hval)
  rwa [C.central, hθ] at h

end ClassicalMechanics.LiouvilleIntegrableOn
