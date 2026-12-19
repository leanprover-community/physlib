/-
Copyright (c) 2026 Code-yD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Code-yD
-/
module
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Shift
/-!
# Hamiltonian flows on compact regular levels

The commuting Hamiltonian vector fields of a Liouville integrable system are complete
on compact components of their regular joint levels.

## i. Overview

In momentum-position order, the inverse symplectic pairing sends the differential of
each integral to its Hamiltonian velocity. Differentiating the vanishing Poisson bracket
and using symmetry of the second derivatives gives a zero Lie bracket.

On a compact regular component, local solutions exist for a uniform positive time.
Conservation traps them in the component. Uniqueness allows overlapping solutions to
be joined, so the set of reachable times is both open and closed in the real line.

## ii. Key results

- `lieBracket_velocity` : the Hamiltonian vector fields have zero Lie bracket.
- `invariant_component` : local solutions stay in their compact regular component.
- `exists_global_solution` : solutions there exist for all real times.
- `evolution_add` : successive evolutions under the same integral add their times.

## iii. Table of contents

- A. The symplectic pairing and the Hamiltonian vector fields
- B. Local existence and conservation
- C. Continuation by uniqueness
- D. Complete Hamiltonian flows

## iv. References

See the integrability hypotheses in `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Basic`.
-/

@[expose] public section
open InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

/-!

## A. The symplectic pairing and the Hamiltonian vector fields

-/

/-- The inverse symplectic pairing sends a covector to its Hamiltonian velocity. -/
noncomputable def sharp (d : ℕ) :
    (Phase(d) →L[ℝ] ℝ) →L[ℝ]
      Phase(d) :=
  let A := EuclideanSpace ℝ (Fin d)
  let R : (A →L[ℝ] ℝ) →L[ℝ] A :=
    (toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := fun i => R.comp ((compL ℝ A (A × A) ℝ).flip i)
  (-(L (inr ℝ A A))).prod (L (inl ℝ A A))

lemma sharp_pair (a : Phase(d) →L[ℝ] ℝ) (v : Phase(d)) :
    ⟪(sharp d a).2, v.1⟫_ℝ - ⟪(sharp d a).1, v.2⟫_ℝ = a v := by
  change ⟪(toDual ℝ Coord(d)).symm (a.comp (inl ℝ Coord(d) Coord(d))), v.1⟫_ℝ -
    ⟪-((toDual ℝ Coord(d)).symm (a.comp (inr ℝ Coord(d) Coord(d)))), v.2⟫_ℝ = _
  rw [inner_neg_left, sub_neg_eq_add, toDual_symm_apply, toDual_symm_apply,
    comp_apply, comp_apply, ← map_add]
  simp

lemma sharp_skew (a b : Phase(d) →L[ℝ] ℝ) : a (sharp d b) = -b (sharp d a) := by
  rw [← sharp_pair a, ← sharp_pair b, neg_sub, real_inner_comm (sharp d a).2,
    real_inner_comm (sharp d a).1]

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}

lemma velocity_eq_sharp (hx : x ∈ U) (i : Fin d) :
    LI.velocity x i = sharp d (fderiv ℝ (Function.uncurry (LI.f i)) x) := by
  have hf := ((LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h (v : Phase(d)) := (sharp_pair (fderiv ℝ (Function.uncurry (LI.f i)) x) v).trans
    (fderiv_uncurry (LI.f i) x v hf)
  apply Prod.ext
  · refine ext_inner_right ℝ fun u => ?_
    simpa [velocity, inner_gradient_left] using congrArg Neg.neg (h (0, u)).symm
  · refine ext_inner_right ℝ fun u => ?_
    simpa [velocity, inner_gradient_left] using (h (u, 0)).symm

lemma contDiffAt_velocity (hx : x ∈ U) (i : Fin d) :
    ContDiffAt ℝ ∞ (fun z => LI.velocity z i) x := by
  have hf := (LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry (LI.f i))) x :=
    hf.fderiv_right (by simp)
  refine ((sharp d).contDiff.contDiffAt.comp x hd).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (LI.isOpen.mem_nhds hx) fun _ hz => LI.velocity_eq_sharp hz i

lemma hasFDerivAt_velocity (hx : x ∈ U) (i : Fin d) :
    HasFDerivAt (fun z => LI.velocity z i)
      ((sharp d).comp (fderiv ℝ (fderiv ℝ (Function.uncurry (LI.f i))) x)) x := by
  have hf := (LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry (LI.f i))) x :=
    hf.fderiv_right (by simp)
  refine ((sharp d).hasFDerivAt.comp x
    (hd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (LI.isOpen.mem_nhds hx) fun _ hz => LI.velocity_eq_sharp hz i

/-- The Hamiltonian vector fields of two first integrals commute on the regular domain. -/
lemma lieBracket_velocity (hx : x ∈ U) (i j : Fin d) :
    VectorField.lieBracket ℝ (fun z => LI.velocity z i) (fun z => LI.velocity z j) x = 0 := by
  let D := fun k => fderiv ℝ (Function.uncurry (LI.f k))
  have hd : DifferentiableAt ℝ (D i) x :=
    (((LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
  have hzero : (fun z => D i z (LI.velocity z j)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [LI.isOpen.mem_nhds hx] with z hz
    exact (Submodule.mem_iInf _).mp (LI.velocity_mem_levelKernel hz j) i
  have heq := (hd.hasFDerivAt.clm_apply (LI.hasFDerivAt_velocity hx j)).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hzero)
  rw [VectorField.lieBracket, (LI.hasFDerivAt_velocity hx j).fderiv,
    (LI.hasFDerivAt_velocity hx i).fderiv, sub_eq_zero, comp_apply, comp_apply]
  apply congrArg (sharp d)
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : Phase(d) →L[ℝ] ℝ => L v) heq
  change D i x (sharp d (fderiv ℝ (D j) x v)) + fderiv ℝ (D i) x v (LI.velocity x j) = 0 at hv
  rw [sharp_skew, ← LI.velocity_eq_sharp hx i] at hv
  have hsym (k : Fin d) :=
    ((LI.contDiffOn k).contDiffAt (LI.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  rw [hsym j, hsym i]
  exact neg_add_eq_zero.mp hv

/-!

## B. Local existence and conservation

-/

open Set

/-- Local integral curves of each first integral exist for a uniform time on a compact set
of regular points. -/
lemma uniform_existence {K : Set Phase(d)} (hc : IsCompact K) (hK : K ⊆ U) (i : Fin d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ∃ γ : ℝ → Phase(d), γ 0 = y ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt γ (LI.velocity (γ t) i) t := by
  let P := fun (s : ℝ) (y : Phase(d)) => ∃ γ : ℝ → Phase(d), γ 0 = y ∧
    ∀ t ∈ Ioo (-s) s, HasDerivAt γ (LI.velocity (γ t) i) t
  suffices h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ K, P s y by
    obtain ⟨s, hs, hP⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨s, hs, hP⟩
  refine hc.eventually_forall_of_forall_eventually (P := P) fun y hy => ?_
  have hd := (LI.contDiffAt_velocity (hK hy) i).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  obtain ⟨r, hr, ε, hε, h⟩ :=
    hd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  filter_upwards [prod_mem_nhds (gt_mem_nhds hε) (Metric.closedBall_mem_nhds y hr)] with z hz
  obtain ⟨hz, hz'⟩ := hz
  obtain ⟨γ, hγ, hder⟩ := h z.2 hz'
  refine ⟨γ, hγ, fun t ht => hder t ?_⟩
  simp only [zero_sub, zero_add, mem_Ioo]
  exact ⟨lt_trans (neg_lt_neg hz) ht.1, ht.2.trans hz⟩

/-- A local solution generated by any first integral remains in a compact regular
component as long as the solution is defined. -/
lemma invariant_component {c : Fin d → ℝ} {x : Phase(d)}
    (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))
    (i : Fin d) {γ : ℝ → Phase(d)} {S : Set ℝ}
    (ho : IsOpen S) (hs : IsPreconnected S)
    (hγ : ∀ t ∈ S, HasDerivAt γ (LI.velocity (γ t) i) t)
    {s : ℝ} (hs₀ : s ∈ S) (hx : γ s ∈ connectedComponentIn (LI.jointLevel c) x) :
    MapsTo γ S (connectedComponentIn (LI.jointLevel c) x) := by
  let K := connectedComponentIn (LI.jointLevel c) x
  have hcont : ContinuousOn γ S := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hop (W : Set Phase(d)) (hw : IsOpen W) : IsOpen (S ∩ γ ⁻¹' W) :=
    hcont.isOpen_inter_preimage ho hw
  have hopen : IsOpen (S ∩ γ ⁻¹' K) := by
    refine isOpen_iff_forall_mem_open.mpr fun t ht => ?_
    have htK : γ t ∈ connectedComponentIn (LI.jointLevel c) x := ht.2
    have htL : γ t ∈ LI.jointLevel c := connectedComponentIn_subset _ _ htK
    let V := connectedComponentIn (S ∩ γ ⁻¹' U) t
    have htV : t ∈ V := mem_connectedComponentIn ⟨ht.1, htL.1⟩
    have hV : IsOpen V := (hop U LI.isOpen).connectedComponentIn
    have hsub : V ⊆ S ∩ γ ⁻¹' U := connectedComponentIn_subset _ _
    have hconn : IsPreconnected V := isPreconnected_connectedComponentIn
    refine ⟨V, ?_, hV, htV⟩
    have him : γ '' V ⊆ LI.jointLevel c := by
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨(hsub hr).2, fun j => ?_⟩
      let F := Function.uncurry (LI.f j)
      have hder (u : ℝ) (hu : u ∈ V) : HasDerivAt (F ∘ γ) 0 u := by
        have huU : γ u ∈ U := (hsub hu).2
        have hf := ((LI.contDiffOn j).contDiffAt
          (LI.isOpen.mem_nhds huU)).differentiableAt (by simp)
        have hzero : fderiv ℝ F (γ u) (LI.velocity (γ u) i) = 0 :=
          (Submodule.mem_iInf _).mp (LI.velocity_mem_levelKernel huU i) j
        rw [← hzero]
        exact hf.hasFDerivAt.comp_hasDerivAt u (hγ u (hsub hu).1)
      exact (hV.is_const_of_deriv_eq_zero hconn
        (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (hder u hu).deriv) hr htV).trans (htL.2 j)
    intro r hr
    refine ⟨(hsub hr).1, ?_⟩
    change γ r ∈ connectedComponentIn (LI.jointLevel c) x
    rw [connectedComponentIn_eq htK]
    exact (hconn.image γ (hcont.mono (hsub.trans inter_subset_left))).subset_connectedComponentIn
      (mem_image_of_mem γ htV) him (mem_image_of_mem γ hr)
  have hsub : S ⊆ S ∩ γ ⁻¹' K := hs.subset_left_of_subset_union hopen
    (hop Kᶜ hc.isClosed.isOpen_compl) (by grind) (by grind) ⟨s, hs₀, hs₀, hx⟩
  exact fun _ ht => (hsub ht).2

/-!

## C. Continuation by uniqueness

-/

open scoped NNReal

section Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {F : E → E} {L : ℝ≥0} {α β : ℝ → E} {a b u v : ℝ}

/-- A solution segment taking its values in the invariant set. -/
private def Segment (K : Set E) (F : E → E) (α : ℝ → E) (S : Set ℝ) :=
  ∀ t ∈ S, HasDerivAt α (F (α t)) t ∧ α t ∈ K

private lemma agree (hL : LipschitzOnWith L F K)
    (hα : Segment K F α (Ioo a b)) (hβ : Segment K F β (Ioo u v))
    {s : ℝ} (hs : s ∈ Ioo a b ∩ Ioo u v) (heq : α s = β s) :
    EqOn α β (Ioo a b ∩ Ioo u v) := by
  rw [Ioo_inter_Ioo] at hs ⊢
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => K)
    (fun _ _ => hL) hs
    (fun t ht => hα t ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩)
    (fun t ht => hβ t ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩) heq

private lemma join (hL : LipschitzOnWith L F K)
    (hα : Segment K F α (Ioo a b)) (hβ : Segment K F β (Ioo u v))
    {s : ℝ} (hs : s ∈ Ioo a b ∩ Ioo u v) (heq : α s = β s) :
    Segment K F ((Ioo a b).piecewise α β) (Ioo (min a u) (max b v)) := by
  have h := agree hL hα hβ hs heq
  intro t ht
  by_cases ht' : t ∈ Ioo a b
  · have he : (Ioo a b).piecewise α β =ᶠ[𝓝 t] α := by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with r hr
      exact piecewise_eq_of_mem _ _ _ hr
    rw [he.eq_of_nhds]
    exact ⟨(hα _ ht').1.congr_of_eventuallyEq he, (hα _ ht').2⟩
  · have htv : t ∈ Ioo u v := by
      simp only [mem_inter_iff, mem_Ioo] at *
      grind
    have he : (Ioo a b).piecewise α β =ᶠ[𝓝 t] β := by
      filter_upwards [isOpen_Ioo.mem_nhds htv] with r hr
      by_cases ha : r ∈ Ioo a b
      · exact (piecewise_eq_of_mem _ _ _ ha).trans (h ⟨ha, hr⟩)
      · exact piecewise_eq_of_notMem _ _ _ ha
    rw [he.eq_of_nhds]
    exact ⟨(hβ _ htv).1.congr_of_eventuallyEq he, (hβ _ htv).2⟩

/-- Uniform local existence and uniqueness on an invariant set give a global solution. -/
private lemma complete_of_uniform (hL : LipschitzOnWith L F K)
    {ε : ℝ} (hε : 0 < ε) (hloc : ∀ y ∈ K, ∃ γ : ℝ → E, γ 0 = y ∧
      Segment K F γ (Ioo (-ε) ε)) {y : E} (hy : y ∈ K) :
    ∃ γ : ℝ → E, γ 0 = y ∧ ∀ t, HasDerivAt γ (F (γ t)) t ∧ γ t ∈ K := by
  -- A time is reachable if a single solution interval contains it and zero.
  let R : Set ℝ := {s | ∃ (a b : ℝ) (γ : ℝ → E), 0 ∈ Ioo a b ∧ s ∈ Ioo a b ∧
    γ 0 = y ∧ Segment K F γ (Ioo a b)}
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hR : 0 ∈ R := by
    obtain ⟨γ, hγ, h⟩ := hloc y hy
    exact ⟨_, _, γ, hz, hz, hγ, h⟩
  have step (s : ℝ) (hs : s ∈ R) : Ioo (s - ε) (s + ε) ⊆ R := by
    obtain ⟨a, b, γ, h0, ht, hγ, h⟩ := hs
    obtain ⟨β, hb, hh⟩ := hloc _ (h s ht).2
    let shifted := fun t => β (t - s)
    have hd : Segment K F shifted (Ioo (s - ε) (s + ε)) := by
      intro t hu
      obtain ⟨hl, hr⟩ := hu
      have hh' := hh (t - s) ⟨by linarith, by linarith⟩
      exact ⟨hh'.1.comp_sub_const t s, hh'.2⟩
    have he : γ s = shifted s := by simp [shifted, hb]
    have hj := join hL h hd (s := s) ⟨ht, sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩ he
    intro r hr
    exact ⟨_, _, _, ⟨(min_le_left _ _).trans_lt h0.1, h0.2.trans_le (le_max_left _ _)⟩,
      ⟨(min_le_right _ _).trans_lt hr.1, hr.2.trans_le (le_max_right _ _)⟩,
      (piecewise_eq_of_mem _ _ _ h0).trans hγ, hj⟩
  -- The same step size works in both directions at every reachable time.
  have hcl : IsClopen R := by
    have hn (s : ℝ) : Ioo (s - ε) (s + ε) ∈ 𝓝 s :=
      Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs => ?_),
      isOpen_iff_mem_nhds.mpr fun s hs => Filter.mem_of_superset (hn s) (step s hs)⟩
    refine Filter.mem_of_superset (hn s) fun t ht htR => hs (step t htR ?_)
    obtain ⟨hl, hr⟩ := ht
    exact ⟨by linarith, by linarith⟩
  have hall : ∀ t, t ∈ R := fun t => (hcl.eq_univ ⟨0, hR⟩).symm ▸ mem_univ t
  unfold R at hall
  simp only [mem_ofPred_eq] at hall
  -- The chosen solutions agree on overlaps by uniqueness.
  choose a b γ h0 ht hγ h using hall
  refine ⟨fun t => γ t t, hγ 0, fun t => ⟨?_, (h t t (ht t)).2⟩⟩
  apply (h t t (ht t)).1.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (ht t)] with u hu
  exact agree hL (h u) (h t) (s := 0) ⟨h0 u, h0 t⟩
    ((hγ u).trans (hγ t).symm) ⟨ht u, hu⟩

end Continuation

/-!

## D. Complete Hamiltonian flows

-/

lemma lipschitz_velocity {K : Set Phase(d)} (hc : IsCompact K) (hK : K ⊆ U) (i : Fin d) :
    ∃ L, LipschitzOnWith L (fun z => LI.velocity z i) K := by
  have hlocal : LocallyLipschitzOn K (fun z => LI.velocity z i) := by
    intro z hz
    obtain ⟨L, V, hv, hL⟩ :=
      ((LI.contDiffAt_velocity (hK hz) i).of_le (by simp)).exists_lipschitzOnWith
    exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hv, hL⟩
  exact hlocal.exists_lipschitzOnWith_of_compact hc

/-- Each Hamiltonian vector field of the commuting family is complete on every compact
regular component. The solution exists for all positive and negative times. -/
lemma exists_global_solution {c : Fin d → ℝ}
    (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))
    (i : Fin d) {y : Phase(d)} (hy : y ∈ connectedComponentIn (LI.jointLevel c) x) :
    ∃ γ : ℝ → Phase(d), γ 0 = y ∧ ∀ t, HasDerivAt γ (LI.velocity (γ t) i) t ∧
      γ t ∈ connectedComponentIn (LI.jointLevel c) x := by
  let K := connectedComponentIn (LI.jointLevel c) x
  have hK : K ⊆ U := fun _ hz => (connectedComponentIn_subset _ _ hz).1
  obtain ⟨L, hL⟩ := LI.lipschitz_velocity hc hK i
  obtain ⟨ε, hε, hl⟩ := LI.uniform_existence hc hK i
  refine complete_of_uniform hL hε (fun z hz => ?_) hy
  obtain ⟨γ, hγ, h⟩ := hl z hz
  have hm := LI.invariant_component hc i isOpen_Ioo isPreconnected_Ioo h
    (s := 0) ⟨neg_lt_zero.mpr hε, hε⟩ (hγ.symm ▸ hz)
  exact ⟨γ, hγ, fun t ht => ⟨h t ht, hm ht⟩⟩

/-- The integral curve on a compact regular component is unique. -/
lemma global_solution_unique {c : Fin d → ℝ}
    (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))
    (i : Fin d) {α β : ℝ → Phase(d)}
    (ha : ∀ t, HasDerivAt α (LI.velocity (α t) i) t ∧
      α t ∈ connectedComponentIn (LI.jointLevel c) x)
    (hb : ∀ t, HasDerivAt β (LI.velocity (β t) i) t ∧
      β t ∈ connectedComponentIn (LI.jointLevel c) x)
    (h : α 0 = β 0) : α = β := by
  let K := connectedComponentIn (LI.jointLevel c) x
  have hK : K ⊆ U := fun _ hz => (connectedComponentIn_subset _ _ hz).1
  obtain ⟨L, hL⟩ := LI.lipschitz_velocity hc hK i
  exact ODE_solution_unique_univ (v := fun _ z => LI.velocity z i) (s := fun _ => K)
    (fun _ => hL) ha hb h

variable {c : Fin d → ℝ} (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

/-- Time evolution under one first integral, restricted to the compact regular component. -/
noncomputable def evolution (i : Fin d) (t : ℝ) (y : connectedComponentIn (LI.jointLevel c) x) :
    connectedComponentIn (LI.jointLevel c) x :=
  ⟨(LI.exists_global_solution hc i y.property).choose t,
    ((LI.exists_global_solution hc i y.property).choose_spec.2 t).2⟩

@[simp]
lemma evolution_zero (i : Fin d) (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolution hc i 0 y = y :=
  Subtype.ext (LI.exists_global_solution hc i y.property).choose_spec.1

lemma evolution_deriv (i : Fin d) (y : connectedComponentIn (LI.jointLevel c) x) (t : ℝ) :
    HasDerivAt (fun s => (LI.evolution hc i s y).val)
      (LI.velocity (LI.evolution hc i t y).val i) t :=
  ((LI.exists_global_solution hc i y.property).choose_spec.2 t).1

/-- Successive times along the same Hamiltonian velocity add. -/
lemma evolution_add (i : Fin d) (t s : ℝ) (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolution hc i (t + s) y = LI.evolution hc i t (LI.evolution hc i s y) := by
  have heq := LI.global_solution_unique hc i
    (α := fun u => (LI.evolution hc i (u + s) y).val)
    (β := fun u => (LI.evolution hc i u (LI.evolution hc i s y)).val)
    (fun u => ⟨(LI.evolution_deriv hc i y (u + s)).comp_add_const u s, Subtype.property _⟩)
    (fun u => ⟨LI.evolution_deriv hc i _ u, Subtype.property _⟩) (by simp)
  exact Subtype.ext (congrFun heq t)

end ClassicalMechanics.LiouvilleIntegrableOn
