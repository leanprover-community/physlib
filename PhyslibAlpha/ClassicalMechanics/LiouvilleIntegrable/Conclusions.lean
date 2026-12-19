/-
Copyright (c) 2026 Code-yD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Code-yD
-/
module
public import Mathlib.Topology.Instances.AddCircle.Real
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.ActionAngle

/-!
# Liouville–Arnold on the torus

The action-angle chart descends to the quotient and describes every differentiable solution.

## i. Overview

Choose a basis of the period lattice. Taking its coordinates modulo one identifies
the compact component with a product of circles. Across neighbouring levels, the
lifted chart and the projection onto the quotient identify exactly the same points.
Both are quotient maps, giving a homeomorphism onto an open neighbourhood of the
component. Smoothness and preservation of the symplectic form are expressed on
local lifts of this homeomorphism.

The angle variables in the construction have periods in the original lattice P.
With B the matrix of a lattice basis, the usual angles of period 2π are
θ′ = 2π B⁻¹θ and the corresponding actions are I′ = BᵀI / (2π).
Indeed, `TorusFamily.pairing_action` identifies the j-th entry of BᵀI with
the integral of p dq around the cycle Bⱼ. The reciprocal factors preserve
the pairing of action and angle displacements.

To compare solutions, the set of times at which they agree is closed by continuity
and open by local ODE uniqueness. Only the explicit solution needs to be known
in advance to stay in the regular domain.

## ii. Key results

- `standard_torus` identifies the original component with a product of unit circles.
- `ActionAngleChart.symplectic_quotient` descends the canonical chart to the torus.
- `ActionAngleChart.unique_linear_motion` identifies any differentiable trajectory
  through a chart point with its unique straight-line evolution.
- `compact_component_full_level` removes the restriction to the regular domain.

## iii. Table of contents

- A. The standard torus
- B. Descent of the action-angle chart
- C. Uniqueness of Hamiltonian motion
- D. Components of the full joint level

## iv. References

The lifted coordinates are constructed in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.ActionAngle`.
The cycle integrals and their normalisation are described in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Normalisation`.
-/

@[expose] public section
open Set Filter Module Topology
open scoped ContDiff
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))
local notation "Times" => (Fin d → ℝ)
local notation "Cylinder" => (Times × Times)

/-!

## A. The standard torus

-/

private lemma common_quotient {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (he : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  let k := g ∘ Function.surjInv hf.surjective
  have h (x) : k (f x) = g x := (he _ _).mp (Function.surjInv_eq hf.surjective _)
  have hk : IsQuotientMap k := by
    have heq : k ∘ f = g := funext h
    exact IsQuotientMap.of_comp hf.continuous
      (hf.continuous_iff.mpr (heq.symm ▸ hg.continuous)) (heq.symm ▸ hg)
  have hi : Function.Injective k := by
    intro a b
    obtain ⟨x, rfl⟩ := hf.surjective a
    obtain ⟨y, rfl⟩ := hf.surjective b
    rw [h, h]
    exact (he x y).mpr
  have hh := isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hk, hi⟩
  exact ⟨hh.homeomorph k, h⟩

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)} {c : Fin d → ℝ}
  (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

/-- Transitivity and commutativity make the period group independent of the base point. -/
lemma periods_eq (y z : connectedComponentIn (LI.jointLevel c) x) :
    LI.periods hc y = LI.periods hc z := by
  suffices h : ∀ a b : connectedComponentIn (LI.jointLevel c) x,
      LI.periods hc a ≤ LI.periods hc b from le_antisymm (h y z) (h z y)
  intro a b s hs
  obtain ⟨t, rfl⟩ := LI.jointFlow_transitive hc a b
  change LI.jointFlow hc s (LI.jointFlow hc t a) = _
  rw [← LI.jointFlow_add, add_comm, LI.jointFlow_add, show LI.jointFlow hc s a = a from hs]

/-- The compact regular component is a product of circles. In a period basis,
the orbit of a joint time is obtained by reducing each coordinate modulo one. -/
lemma standard_torus (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ (B : Basis (Fin d) ℝ Times)
      (e : (Fin d → UnitAddCircle) ≃ₜ connectedComponentIn (LI.jointLevel c) x),
      ∀ t : Times, e (fun i => (B.equivFun t i : UnitAddCircle)) = LI.jointFlow hc t y := by
  obtain ⟨B, hB⟩ := period_basis (LI.periods hc y) (LI.discrete_periods hc y)
    (LI.compact_quotient_periods hc y)
  let m := fun _ : Fin d => fun u : ℝ => (u : UnitAddCircle)
  let f := Pi.map m ∘ B.equivFun
  have hm (i) : Function.Surjective (m i) := QuotientAddGroup.mk_surjective
  have hf : IsQuotientMap f := by
    have ho : IsOpenMap (Pi.map m) := IsOpenMap.piMap
      (fun i => QuotientAddGroup.isOpenMap_coe) (Eventually.of_forall hm)
    have ht : Continuous (Pi.map m) := continuous_pi fun i =>
      (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)
    have hs : Function.Surjective (Pi.map m) := by
      intro p
      exact ⟨fun i => Function.surjInv (hm i) (p i),
        funext fun i => Function.surjInv_eq (hm i) (p i)⟩
    exact (ho.isQuotientMap ht hs).comp
      B.equivFun.toContinuousLinearEquiv.toHomeomorph.isQuotientMap
  have he (t s : Times) : f t = f s ↔ t - s ∈ LI.periods hc y := by
    change f t = f s ↔ t - s ∈ (LI.periods hc y).toIntSubmodule
    rw [← hB, B.mem_span_iff_repr_mem ℤ, funext_iff]
    apply forall_congr'
    intro i
    change (B.equivFun t i : UnitAddCircle) = (B.equivFun s i : UnitAddCircle) ↔ _
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [Basis.equivFun_apply, mem_range]
  obtain ⟨e, he'⟩ := common_quotient hf (QuotientAddGroup.isQuotientMap_mk (LI.periods hc y))
    (fun a b => (he a b).trans QuotientAddGroup.eq_iff_sub_mem.symm)
  obtain ⟨g, hg⟩ := LI.exists_torus_equiv hc y
  exact ⟨B, e.trans g, fun t => (congrArg g (he' t)).trans (hg t)⟩

/-!

## B. Descent of the action-angle chart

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
  change IsOpen ((C.chart ∘ j) '' V)
  rw [image_comp]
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
    change p.1 = r.1 ∧ q p.2 = q r.2 ↔ C.chart (p.1, p.2) = C.chart (r.1, r.2)
    rw [C.eq_iff p.1.property r.1.property, Subtype.ext_iff, QuotientAddGroup.eq_iff_sub_mem]
  obtain ⟨e, he'⟩ := common_quotient hq hf he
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

## C. Uniqueness of Hamiltonian motion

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

## D. Components of the full joint level

-/

/-- A compact set of period representatives covers the entire fibre. -/
lemma compact_fibre {a : Times} (ha : a ∈ C.base) :
    IsCompact (range (fun t => C.chart (a, t))) := by
  obtain ⟨K, hK, hr⟩ := compact_reps (LI.periods hc y) (LI.compact_quotient_periods hc y)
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

/-- Use the given point itself as the origin of the initial torus. -/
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
  change C.chart (C.centre, θ) = x at hθ
  have hval : c = C.values C.centre := (funext hx.2 : LI.integralMap x = c).symm.trans
    ((congrArg LI.integralMap hθ.symm).trans (C.level (C.centre, θ) C.mem))
  have h := C.fibre_component C.mem θ (S := {z | LI.integralMap z = c})
    (fun z hz => (funext hz.2 : LI.integralMap z = C.values C.centre).trans hval.symm)
    (fun z hz => (show LI.integralMap z = c from hz).trans hval)
  rwa [C.central, hθ] at h

end ClassicalMechanics.LiouvilleIntegrableOn
