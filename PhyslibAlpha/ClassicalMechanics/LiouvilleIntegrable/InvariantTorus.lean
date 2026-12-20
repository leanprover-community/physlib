/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.JointFlow
public import PhyslibAlpha.Mathematics.Geometry.PeriodLattice

/-!
# Invariant tori of a Liouville integrable system

A compact connected component of a regular joint level is a torus of joint times
modulo periods. Hamiltonian evolution on it is linear.

## i. Overview

A period is a vector of elapsed times that returns a state to itself. Local injectivity
isolates the zero period, and compactness makes the period group cocompact. Taking the
joint time coordinates in a lattice basis modulo one identifies the component with
a product of circles. Each Hamiltonian flow acts by translation on this torus.

## ii. Key results

- `standard_torus` identifies the component with a product of unit circles.
- `discrete_periods` and `compact_quotient_periods` : the period subgroup is a lattice.
- `exists_linear_evolution` : the individual flows are translations on the quotient.
- `torus_hamilton_eq` : the distinguished translation solves Hamilton's equations.

## iii. Table of contents

- A. The period group and the invariant torus
- B. Hamilton's equations in torus coordinates

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10, §49.
  [ref: arnold_mechanics]
-/

@[expose] public section
open Set Filter Module Topology
open scoped ContDiff NNReal
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}
  {c : Fin d → ℝ} (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

/-!

## A. The period group and the invariant torus

-/

/-- The period subgroup of the joint flow at a point of the compact component. -/
def periods (y : connectedComponentIn (LI.jointLevel c) x) : AddSubgroup (Fin d → ℝ) where
  carrier := {t | LI.jointFlow hc t y = y}
  zero_mem' := LI.jointFlow_zero hc y
  add_mem' := by
    intro t s ht hs
    exact (LI.jointFlow_add hc t s y).trans
      ((congrArg (LI.jointFlow hc t) (show LI.jointFlow hc s y = y from hs)).trans ht)
  neg_mem' := by
    intro t ht
    have he := congrArg (LI.jointFlow hc (-t)) (show LI.jointFlow hc t y = y from ht)
    rw [← LI.jointFlow_add, neg_add_cancel, LI.jointFlow_zero] at he
    exact he.symm

/-- A period is a joint time that returns the phase point to itself. -/
lemma mem_periods (y : connectedComponentIn (LI.jointLevel c) x) (t : Fin d → ℝ) :
    t ∈ LI.periods hc y ↔ LI.jointFlow hc t y = y := Iff.rfl

/-- Transitivity and commutativity make the period group independent of the base point. -/
lemma periods_eq (y z : connectedComponentIn (LI.jointLevel c) x) :
    LI.periods hc y = LI.periods hc z := by
  suffices h : ∀ a b : connectedComponentIn (LI.jointLevel c) x,
      LI.periods hc a ≤ LI.periods hc b from le_antisymm (h y z) (h z y)
  intro a b s hs
  obtain ⟨t, rfl⟩ := LI.jointFlow_transitive hc a b
  rw [LI.mem_periods] at hs ⊢
  rw [← LI.jointFlow_add, add_comm, LI.jointFlow_add, hs]

/-- Two joint times reach the same point exactly when they differ by a period. -/
lemma jointFlow_eq_iff (y : connectedComponentIn (LI.jointLevel c) x)
    (a b : Fin d → ℝ) :
    LI.jointFlow hc a y = LI.jointFlow hc b y ↔ a - b ∈ LI.periods hc y := by
  rw [LI.mem_periods]
  constructor
  · intro h
    rw [sub_eq_neg_add, LI.jointFlow_add, h, ← LI.jointFlow_add, neg_add_cancel,
      LI.jointFlow_zero]
  · intro h
    rw [← sub_add_cancel a b, add_comm, LI.jointFlow_add, h]

/-- Open sets of joint times sweep out open subsets of the component. -/
lemma isOpenMap_jointFlow (y : connectedComponentIn (LI.jointLevel c) x) :
    IsOpenMap (fun t => LI.jointFlow hc t y) := by
  intro V hv
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t, ht, rfl⟩
  have h : {s | s + t ∈ V} ∈ 𝓝 (0 : Fin d → ℝ) :=
    (continuousAt_id.add continuousAt_const) (hv.mem_nhds (by simpa using ht))
  refine Filter.mem_of_superset (LI.jointFlow_image_mem_nhds hc (LI.jointFlow hc t y) h) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s + t, hs, LI.jointFlow_add hc s t y⟩

/-- Independent velocities make the differential of the orbit map injective. -/
lemma ker_orbitDifferential (hz : x ∈ U) : (LI.orbitDifferential x).ker = ⊥ := by
  have h := (LI.orbitDifferential x).toLinearMap.finrank_range_add_finrank_ker
  rw [LI.range_orbitDifferential hz, LI.finrank_ker_integralDifferential hz, Module.finrank_pi,
    Fintype.card_fin] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Small joint times are uniquely determined by the resulting phase point. -/
lemma injOn_jointFlow (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ V ∈ 𝓝 (0 : Fin d → ℝ), InjOn (fun t => LI.jointFlow hc t y) V := by
  have hd := LI.hasStrictFDerivAt_jointFlow hc y 0
  rw [LI.jointFlow_zero] at hd
  have hy : y.val ∈ U := (connectedComponentIn_subset _ _ y.property).1
  obtain ⟨r, hr⟩ := (LI.orbitDifferential y.val).toLinearMap.exists_leftInverse_of_injective
    (LI.ker_orbitDifferential hy)
  let R := r.toContinuousLinearMap
  let f := fun t => R (LI.jointFlow hc t y).val
  have hf : HasStrictFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).toContinuousLinearMap 0 := by
    have he : R.comp (LI.orbitDifferential y.val) =
        (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).toContinuousLinearMap :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hr v
    rw [← he]
    exact R.hasStrictFDerivAt.comp _ hd
  let e := hf.toOpenPartialHomeomorph f
  refine ⟨e.source, e.open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro a ha b hb he
  apply e.injOn ha hb
  simpa only [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, f] using
    congrArg (fun z => R (z : connectedComponentIn (LI.jointLevel c) x).val) he

/-- No arbitrarily short nonzero period exists on the regular component. -/
lemma discrete_periods (y : connectedComponentIn (LI.jointLevel c) x) :
    DiscreteTopology (LI.periods hc y) := by
  obtain ⟨V, hv, hinj⟩ := LI.injOn_jointFlow hc y
  rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_iff_mem_nhds]
  rintro t (rfl : t = 0)
  filter_upwards [Topology.IsEmbedding.subtypeVal.continuous.continuousAt.preimage_mem_nhds hv]
    with u hu
  exact Subtype.ext (hinj hu (mem_of_mem_nhds hv)
    (u.property.trans (LI.jointFlow_zero hc y).symm))

/-- The compact component is the torus of joint times modulo the periods. The orbit map
identifies translation on this torus with Hamiltonian evolution. -/
lemma exists_torus_equiv (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ e : ((Fin d → ℝ) ⧸ LI.periods hc y) ≃ₜ connectedComponentIn (LI.jointLevel c) x,
      ∀ t : Fin d → ℝ, e (QuotientAddGroup.mk t) = LI.jointFlow hc t y := by
  have ho := LI.isOpenMap_jointFlow hc y
  have hq := ho.isQuotientMap ((LI.continuous_jointFlow hc y).subtype_mk _)
    (LI.jointFlow_transitive hc y)
  exact PeriodLattice.homeomorph_of_same_fibres
    (QuotientAddGroup.isQuotientMap_mk (LI.periods hc y)) hq fun s t =>
      QuotientAddGroup.eq_iff_sub_mem.trans (LI.jointFlow_eq_iff hc y s t).symm

/-- The period subgroup is cocompact. Together with discreteness this makes it a full
lattice in the space of joint times. -/
lemma compact_quotient_periods (y : connectedComponentIn (LI.jointLevel c) x) :
    CompactSpace ((Fin d → ℝ) ⧸ LI.periods hc y) := by
  obtain ⟨e, _⟩ := LI.exists_torus_equiv hc y
  have : CompactSpace (connectedComponentIn (LI.jointLevel c) x) := isCompact_iff_compactSpace.mp hc
  exact e.symm.compactSpace

local notation "Times" => (Fin d → ℝ)

/-- The compact regular component is a product of circles. In a period basis,
the orbit of a joint time is obtained by reducing each coordinate modulo one. -/
lemma standard_torus (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ (B : Basis (Fin d) ℝ Times)
      (e : (Fin d → UnitAddCircle) ≃ₜ connectedComponentIn (LI.jointLevel c) x),
      ∀ t : Times, e (fun i => (B.equivFun t i : UnitAddCircle)) = LI.jointFlow hc t y := by
  obtain ⟨B, hB⟩ := PeriodLattice.exists_basis (LI.periods hc y) (LI.discrete_periods hc y)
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
    have hm : t - s ∈ LI.periods hc y ↔ t - s ∈ (LI.periods hc y).toIntSubmodule := Iff.rfl
    rw [hm, ← hB, B.mem_span_iff_repr_mem ℤ, funext_iff]
    apply forall_congr'
    intro i
    simp only [f, Function.comp_apply, Pi.map_apply, m]
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [Basis.equivFun_apply, mem_range]
  obtain ⟨e, he'⟩ := PeriodLattice.homeomorph_of_same_fibres hf
    (QuotientAddGroup.isQuotientMap_mk (LI.periods hc y))
    (fun a b => (he a b).trans QuotientAddGroup.eq_iff_sub_mem.symm)
  obtain ⟨g, hg⟩ := LI.exists_torus_equiv hc y
  exact ⟨B, e.trans g, fun t => (congrArg g (he' t)).trans (hg t)⟩

/-- In time coordinates on the torus, each first integral generates uniform translation
along its own coordinate axis. -/
lemma exists_linear_evolution (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ e : ((Fin d → ℝ) ⧸ LI.periods hc y) ≃ₜ connectedComponentIn (LI.jointLevel c) x,
      e 0 = y ∧ ∀ i s z, e (QuotientAddGroup.mk (Pi.single i s : Fin d → ℝ) + z) =
        LI.evolution hc i s (e z) := by
  obtain ⟨e, he⟩ := LI.exists_torus_equiv hc y
  refine ⟨e, (he 0).trans (LI.jointFlow_zero hc y), ?_⟩
  intro i s z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_add, he, he, LI.jointFlow_add, LI.jointFlow_single]

/-!

## B. Hamilton's equations in torus coordinates

-/

open Time

/-- A curve following the Hamiltonian velocity in real time solves Hamilton's equations. -/
lemma hamiltonEqOp_eq_zero_of_velocity {i : Fin d} (hi : LI.f i = H)
    {γ : ℝ → Phase(d)} (hγ : ∀ s, HasDerivAt γ (LI.velocity (γ s) i) s) :
    hamiltonEqOp (fun _ => H) (fun t => (γ (toRealCLE t)).1)
      (fun t => (γ (toRealCLE t)).2) = 0 := by
  simp only [hamiltonEqOp_eq_zero_iff_hamiltons_equations]
  constructor
  · intro t
    have h := (hγ (toRealCLE t)).snd
    simp only [velocity, hi] at h
    exact deriv_comp_toRealCLE_of_hasDerivAt _ t _ h
  · intro t
    have h := (hγ (toRealCLE t)).fst
    simp only [velocity, hi] at h
    exact deriv_comp_toRealCLE_of_hasDerivAt _ t _ h

/-- The torus translation for the distinguished integral solves Hamilton's equations
in the original momentum-position coordinates. -/
lemma torus_hamilton_eq (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ (i : Fin d) (e : ((Fin d → ℝ) ⧸ LI.periods hc y) ≃ₜ
      connectedComponentIn (LI.jointLevel c) x), LI.f i = H ∧ e 0 = y ∧
      ∀ z, let γ := fun t : Time =>
        (e (QuotientAddGroup.mk (Pi.single i (toRealCLE t) : Fin d → ℝ) + z)).val
      hamiltonEqOp (fun _ => H) (fun t => (γ t).1) (fun t => (γ t).2) = 0 := by
  obtain ⟨i, hi⟩ := LI.exists_hamiltonian
  obtain ⟨e, he, hflow⟩ := LI.exists_linear_evolution hc y
  refine ⟨i, e, hi, he, fun z => ?_⟩
  simp only [hflow]
  exact LI.hamiltonEqOp_eq_zero_of_velocity hi (LI.evolution_deriv hc i (e z))

end ClassicalMechanics.LiouvilleIntegrableOn
