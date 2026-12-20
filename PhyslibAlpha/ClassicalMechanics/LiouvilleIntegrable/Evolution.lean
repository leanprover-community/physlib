/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.JointLevel
public import PhyslibAlpha.Mathematics.Analysis.InvariantFlow
public import PhyslibAlpha.Mathematics.Geometry.CanonicalForm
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
- C. Complete Hamiltonian flows

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10, §49.
  [ref: arnold_mechanics]

See the regular levels in `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.JointLevel`.
-/

@[expose] public section
open CanonicalForm InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

/-!

## A. The symplectic pairing and the Hamiltonian vector fields

-/

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}

/-- The differential of an integral generates its Hamiltonian velocity. -/
lemma velocity_eq_symplecticSharp (hx : x ∈ U) (i : Fin d) :
    LI.velocity x i = symplecticSharp d (fderiv ℝ (Function.uncurry (LI.f i)) x) := by
  have hf := ((LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h (v : Phase(d)) := (symplecticSharp_pair (fderiv ℝ (Function.uncurry (LI.f i)) x) v).trans
    (fderiv_uncurry (LI.f i) x v hf)
  apply Prod.ext
  · refine ext_inner_right ℝ fun u => ?_
    simpa [velocity, inner_gradient_left] using congrArg Neg.neg (h (0, u)).symm
  · refine ext_inner_right ℝ fun u => ?_
    simpa [velocity, inner_gradient_left] using (h (u, 0)).symm

/-- Smooth first integrals give smooth Hamiltonian vector fields. -/
lemma contDiffAt_velocity (hx : x ∈ U) (i : Fin d) :
    ContDiffAt ℝ ∞ (fun z => LI.velocity z i) x := by
  have hf := (LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry (LI.f i))) x :=
    hf.fderiv_right (by simp)
  refine ((symplecticSharp d).contDiff.contDiffAt.comp x hd).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (LI.isOpen.mem_nhds hx) fun _ hz =>
    LI.velocity_eq_symplecticSharp hz i

/-- The second differential determines the variation of Hamiltonian velocity. -/
lemma hasFDerivAt_velocity (hx : x ∈ U) (i : Fin d) :
    HasFDerivAt (fun z => LI.velocity z i)
      ((symplecticSharp d).comp (fderiv ℝ (fderiv ℝ (Function.uncurry (LI.f i))) x)) x := by
  have hf := (LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry (LI.f i))) x :=
    hf.fderiv_right (by simp)
  refine ((symplecticSharp d).hasFDerivAt.comp x
    (hd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (LI.isOpen.mem_nhds hx) fun _ hz =>
    LI.velocity_eq_symplecticSharp hz i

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
  apply congrArg (symplecticSharp d)
  apply ContinuousLinearMap.ext
  intro v
  have hv : D i x (symplecticSharp d (fderiv ℝ (D j) x v)) +
      fderiv ℝ (D i) x v (LI.velocity x j) = 0 := DFunLike.congr_fun heq v
  rw [symplecticSharp_skew, ← LI.velocity_eq_symplecticSharp hx i] at hv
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

/-- Along the flow of any first integral, all the others are conserved on the regular domain. -/
lemma mapsTo_jointLevel_of_velocity {c : Fin d → ℝ} (i : Fin d)
    {γ : ℝ → Phase(d)} {V : Set ℝ} (hV : IsOpen V) (hconn : IsPreconnected V)
    (hγ : ∀ u ∈ V, HasDerivAt γ (LI.velocity (γ u) i) u) (hU : MapsTo γ V U)
    {t : ℝ} (htV : t ∈ V) (htL : γ t ∈ LI.jointLevel c) : MapsTo γ V (LI.jointLevel c) := by
  intro r hr
  refine ⟨hU hr, fun j => ?_⟩
  let F := Function.uncurry (LI.f j)
  have hder (u : ℝ) (hu : u ∈ V) : HasDerivAt (F ∘ γ) 0 u := by
    have huU : γ u ∈ U := hU hu
    have hf := ((LI.contDiffOn j).contDiffAt
      (LI.isOpen.mem_nhds huU)).differentiableAt (by simp)
    have hzero : fderiv ℝ F (γ u) (LI.velocity (γ u) i) = 0 :=
      (Submodule.mem_iInf _).mp (LI.velocity_mem_levelKernel huU i) j
    rw [← hzero]
    exact hf.hasFDerivAt.comp_hasDerivAt u (hγ u hu)
  exact (hV.is_const_of_deriv_eq_zero hconn
    (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hder u hu).deriv) hr htV).trans (htL.2 j)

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
      exact (LI.mapsTo_jointLevel_of_velocity i hV hconn
        (fun u hu => hγ u (hsub hu).1) (fun _ hu => (hsub hu).2) htV htL).image_subset
    intro r hr
    refine ⟨(hsub hr).1, ?_⟩
    rw [mem_preimage]
    dsimp only [K]
    rw [connectedComponentIn_eq htK]
    exact (hconn.image γ (hcont.mono (hsub.trans inter_subset_left))).subset_connectedComponentIn
      (mem_image_of_mem γ htV) him (mem_image_of_mem γ hr)
  have hsub : S ⊆ S ∩ γ ⁻¹' K := hs.subset_left_of_subset_union hopen
    (hop Kᶜ hc.isClosed.isOpen_compl) (by grind) (by grind) ⟨s, hs₀, hs₀, hx⟩
  exact fun _ ht => (hsub ht).2

/-!

## C. Complete Hamiltonian flows

-/

/-- On a compact regular set, velocities satisfy a uniform Lipschitz bound. -/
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
  refine InvariantFlow.complete_of_uniform hL hε (fun z hz => ?_) hy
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

/-- Zero elapsed time leaves the phase point unchanged. -/
@[simp]
lemma evolution_zero (i : Fin d) (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.evolution hc i 0 y = y :=
  Subtype.ext (LI.exists_global_solution hc i y.property).choose_spec.1

/-- Evolution follows the vector field of the chosen first integral. -/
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
