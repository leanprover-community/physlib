/-
Copyright (c) 2026 Cody Dumka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka
-/
module
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.InvariantTorus
public import PhyslibAlpha.Mathematics.Calculus.SmoothInverse
/-!
# A smooth family of nearby joint levels

A compact regular component extends to a smooth family of embedded tori.

## i. Overview

Use the gradients of the first integrals as a frame transverse to the compact
component. Write a displacement along this frame as a shift from a base point.
Two maps record complementary data about the shift. One keeps the base point
and the new integral values, the other keeps the shifted point and the original
integral values. Both maps are invertible near the zero section by compactness.

## ii. Key results

- `exists_level_tube` gives a family of embeddings with a common smooth left inverse.
- `exists_torusFamily` extends the orbit coordinates with a fixed period group.

## iii. Table of contents

- A. Torus families and transverse shifts
- B. Smooth parametrisation of nearby levels
- C. Periodic coordinates

## iv. References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Chapter 10, §49.
  [ref: arnold_mechanics]

See `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.InvariantTorus` for the
parametrisation of the original component by joint times.
-/

@[expose] public section
open SmoothInverse Set Filter
open scoped ContDiff Topology
namespace ClassicalMechanics.LiouvilleIntegrableOn

/-!

## A. Torus families and transverse shifts

-/
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}
  {c : Fin d → ℝ} (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

local notation "Times" => (Fin d → ℝ)

/-- A smooth family of tori with a fixed period group, parametrised by integral values. -/
structure TorusFamily (y : connectedComponentIn (LI.jointLevel c) x) where
  /-- Integral values covered by this family. -/
  base : Set Times
  /-- The base varies in an open set. -/
  isOpen : IsOpen base
  /-- The base contains the original torus. -/
  mem : c ∈ base
  /-- The lifted parametrisation, in the order integral values, joint times. -/
  chart : Times × Times → Phase(d)
  /-- On the original level the lifted parameters are the joint flow times. -/
  centre (t : Times) : chart (c, t) = (LI.jointFlow hc t y).val
  /-- The lifted parametrisation is smooth in both variables. -/
  smooth (p : Times × Times) : p.1 ∈ base → ContDiffAt ℝ ∞ chart p
  /-- Independent parameter variations give independent phase-space displacements. -/
  regular (p : Times × Times) : p.1 ∈ base → Function.Injective (fderiv ℝ chart p)
  /-- The whole family stays in the regular domain. -/
  domain (p : Times × Times) : p.1 ∈ base → chart p ∈ U
  /-- The first parameter gives the joint integral values. -/
  level (p : Times × Times) : p.1 ∈ base → LI.integralMap (chart p) = p.1
  /-- A phase point is unchanged exactly by shifts in the original period group. -/
  period (b : Times) : b ∈ base → ∀ t s, chart (b, t) = chart (b, s) ↔
    t - s ∈ LI.periods hc y

private noncomputable def normals (z : Phase(d)) : (Fin d → ℝ) →L[ℝ] Phase(d) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight
    ((LI.velocity z i).2, -(LI.velocity z i).1)

private lemma smooth_normals (hx : x ∈ U) : ContDiffAt ℝ ∞ LI.normals x := by
  unfold normals
  apply ContDiffAt.sum
  intro i _
  have h := LI.contDiffAt_velocity hx i
  exact contDiffAt_const.smulRight (h.snd.prodMk h.fst.neg)

private lemma normals_regular (hx : x ∈ U) (v : Fin d → ℝ)
    (hv : LI.integralDifferential x (LI.normals x v) = 0) : v = 0 := by
  have hker : LI.normals x v ∈ LI.levelKernel x := by
    rw [← LI.ker_integralDifferential]
    exact hv
  have hz := Submodule.disjoint_def.mp (LI.gradients_disjoint_levelKernel hx)
    (x := LI.normals x v) (by
      rw [normals, sum_apply]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨i, by simp [velocity]⟩) hker
  have he : LI.orbitDifferential x v = 0 := by
    have h := congrArg (fun p : Phase(d) => (-p.2, p.1)) hz
    simpa [normals, orbitDifferential, sum_apply, Prod.fst_sum,
      Prod.snd_sum, ← Finset.sum_neg_distrib, Prod.ext_iff] using h
  exact LinearMap.ker_eq_bot.mp (LI.ker_orbitDifferential hx) (he.trans (map_zero _).symm)

local notation "Ext" => Phase(d) × (Fin d → ℝ)

private noncomputable def shift (p : Ext) : Phase(d) := p.1 + LI.normals p.1 p.2

private lemma smooth_shift {p : Ext} (hp : p.1 ∈ U) : ContDiffAt ℝ ∞ LI.shift p :=
  contDiffAt_fst.add (((LI.smooth_normals hp).comp p contDiffAt_fst).clm_apply contDiffAt_snd)

@[simp] private lemma shift_zero (z : Phase(d)) : LI.shift (z, 0) = z := by simp [shift]

private lemma shift_deriv (hx : x ∈ U) (p : Ext) :
    fderiv ℝ LI.shift (x, 0) p = p.1 + LI.normals x p.2 := by
  have h := ((LI.smooth_normals hx).comp (x, (0 : Fin d → ℝ)) contDiffAt_fst).differentiableAt
    (by simp)
  rw [show fderiv ℝ LI.shift (x, 0) = _ from
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : Fin d → ℝ)))).add
      (h.hasFDerivAt.clm_apply hasFDerivAt_snd)).fderiv]
  simp

/-- For `false`, keep the original point and record the shifted values to find the nearby
fibre. For `true`, keep the shifted point and record the original values to project back. -/
private noncomputable def transverseShift (a : Bool) (p : Ext) : Ext :=
  if a then (LI.shift p, LI.integralMap p.1) else (p.1, LI.integralMap (LI.shift p))

private lemma transverseShift_regular (hx : x ∈ U) (a : Bool) :
    ContDiffAt ℝ ∞ (LI.transverseShift a) (x, 0) ∧
      Function.Injective (fderiv ℝ (LI.transverseShift a) (x, 0)) := by
  have hs := LI.smooth_shift (p := (x, 0)) hx
  have hf := LI.contDiffAt_integralMap hx
  have hf' := LI.contDiffAt_integralMap (show LI.shift (x, 0) ∈ U by simpa)
  have ds := (hs.differentiableAt (by simp)).hasFDerivAt
  have df := (LI.hasStrictFDerivAt_integralMap hx).hasFDerivAt
  have df' := (LI.hasStrictFDerivAt_integralMap (show LI.shift (x, 0) ∈ U by simpa)).hasFDerivAt
  have dp := hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : Fin d → ℝ)))
  cases a
  · refine ⟨contDiffAt_fst.prodMk (hf'.comp _ hs), ?_⟩
    rw [show fderiv ℝ (LI.transverseShift false) (x, 0) = _ from (dp.prodMk (df'.comp _ ds)).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w, v⟩ h
    simp [LI.shift_deriv hx, Prod.ext_iff] at h
    have hw : w = 0 := Prod.ext h.1.1 h.1.2
    subst w
    exact Prod.ext rfl (LI.normals_regular hx v (by simpa using h.2))
  · refine ⟨hs.prodMk (hf.comp (x, (0 : Fin d → ℝ)) contDiffAt_fst), ?_⟩
    rw [show fderiv ℝ (LI.transverseShift true) (x, 0) = _ from (ds.prodMk (df.comp _ dp)).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w, v⟩ h
    simp [LI.shift_deriv hx, Prod.ext_iff] at h
    have hv := LI.normals_regular hx v (by
      have he := congrArg (LI.integralDifferential x)
        (show w + LI.normals x v = 0 from Prod.ext h.1.1 h.1.2)
      simpa [h.2] using he)
    exact Prod.ext (by simpa [hv, Prod.ext_iff] using h.1) hv

/-!

## B. Smooth parametrisation of nearby levels

-/
include hc in
private lemma transverseShift_inverse (a : Bool) :
    ∃ g : Ext → Ext, ∀ z ∈ connectedComponentIn (LI.jointLevel c) x,
      g (z, c) = (z, 0) ∧ (∀ᶠ p in 𝓝 (z, c), ContDiffAt ℝ ∞ g p ∧ LI.transverseShift a (g p) = p) ∧
        ∀ᶠ p in 𝓝 (z, (0 : Fin d → ℝ)), g (LI.transverseShift a p) = p := by
  let K := connectedComponentIn (LI.jointLevel c) x
  have hz (z) (h : z ∈ K) : LI.transverseShift a (z, 0) = (z, c) := by
    have he : LI.integralMap z = c := funext (connectedComponentIn_subset _ _ h).2
    cases a <;> simp [transverseShift, he]
  have hs (p) (h : p ∈ K ×ˢ {(0 : Fin d → ℝ)}) :
      ContDiffAt ℝ ∞ (LI.transverseShift a) p ∧
        Function.Injective (fderiv ℝ (LI.transverseShift a) p) := by
    rcases p with ⟨z, v⟩
    obtain rfl : v = 0 := h.2
    exact LI.transverseShift_regular (connectedComponentIn_subset _ _ h.1).1 a
  have hi : InjOn (LI.transverseShift a) (K ×ˢ {(0 : Fin d → ℝ)}) := by
    rintro ⟨z, v⟩ hv ⟨w, u⟩ hu he
    obtain rfl : v = 0 := hv.2
    obtain rfl : u = 0 := hu.2
    rw [hz z hv.1, hz w hu.1] at he
    exact Prod.ext (show z = w from congrArg Prod.fst he) rfl
  obtain ⟨g, hg⟩ := compact_inverse (hc.prod isCompact_singleton) hi
    (fun p h => (hs p h).1) (fun p h => (hs p h).2)
  refine ⟨g, fun z h => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hg (z, 0) ⟨h, rfl⟩
  have hu := (connectedComponentIn_subset _ _ h).1
  have he : ∀ᶠ p in 𝓝 (z, (0 : Fin d → ℝ)), ContDiffAt ℝ ∞ (LI.transverseShift a) p := by
    filter_upwards [continuousAt_fst.eventually (LI.isOpen.eventually_mem hu),
      (LI.smooth_shift (p := (z, 0)) hu).continuousAt.eventually (LI.isOpen.eventually_mem
        (show LI.shift (z, 0) ∈ U by simpa))] with p hp hq
    have hshift := LI.smooth_shift (p := p) hp
    cases a
    · exact contDiffAt_fst.prodMk ((LI.contDiffAt_integralMap hq).comp p hshift)
    · exact hshift.prodMk ((LI.contDiffAt_integralMap hp).comp p contDiffAt_fst)
  have hall := (smooth_inverse_near he h₁ h₂ h₃).and h₂
  have hval := h₃.self_of_nhds
  rw [hz z h] at hall hval
  exact ⟨hval, hall, h₃⟩

include hc in
/-- Nearby levels admit a smooth parametrisation over the original component, with
a smooth projection back onto it. The same open set of values works at every point. -/
lemma exists_level_tube :
    ∃ (V : Set (Fin d → ℝ)) (φ : Ext → Phase(d)) (π : Phase(d) → Phase(d)),
      IsOpen V ∧ c ∈ V ∧ ∀ z ∈ connectedComponentIn (LI.jointLevel c) x,
        φ (z, c) = z ∧ ∀ b ∈ V, ContDiffAt ℝ ∞ φ (z, b) ∧ φ (z, b) ∈ U ∧
          LI.integralMap (φ (z, b)) = b ∧ ContDiffAt ℝ ∞ π (φ (z, b)) ∧ π (φ (z, b)) = z := by
  obtain ⟨g, hg⟩ := LI.transverseShift_inverse hc false
  obtain ⟨r, hr⟩ := LI.transverseShift_inverse hc true
  let φ := LI.shift ∘ g
  let π := fun w => (r (w, c)).1
  let K := connectedComponentIn (LI.jointLevel c) x
  let S := {p : Ext | p.1 ∈ K → ContDiffAt ℝ ∞ φ p ∧ φ p ∈ U ∧
    LI.integralMap (φ p) = p.2 ∧ ContDiffAt ℝ ∞ π (φ p) ∧ π (φ p) = p.1}
  have hval (z) (hz : z ∈ K) : φ (z, c) = z := by simp [φ, (hg z hz).1]
  have hsub : K ×ˢ {c} ⊆ interior S := by
    rintro ⟨z, b⟩ ⟨hz, hb⟩
    have hbc : b = c := hb
    subst b
    have hu := (connectedComponentIn_subset _ _ hz).1
    obtain ⟨he, hs, _⟩ := hg z hz
    have ht : Tendsto g (𝓝 (z, c)) (𝓝 (z, (0 : Fin d → ℝ))) := by
      simpa only [he] using hs.self_of_nhds.1.continuousAt.tendsto
    have hφ : Tendsto φ (𝓝 (z, c)) (𝓝 z) := by
      simpa only [shift_zero] using (LI.smooth_shift (p := (z, 0)) hu).continuousAt.tendsto.comp ht
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs, ht.eventually (hr z hz).2.2,
      (hφ.prodMk_nhds (tendsto_const_nhds (x := c))).eventually (hr z hz).2.1,
      hφ.eventually (LI.isOpen.eventually_mem hu)] with p hp hleft hright hU
    intro hk
    have hf : LI.integralMap p.1 = c := funext (connectedComponentIn_subset _ _ hk).2
    have hgp : (g p).1 = p.1 :=
      show (LI.transverseShift false (g p)).1 = p.1 from congrArg Prod.fst hp.2
    have hgu : (g p).1 ∈ U := hgp.symm ▸ (connectedComponentIn_subset _ _ hk).1
    have hshift := LI.smooth_shift (p := g p) hgu
    refine ⟨hshift.comp p hp.1, hU, ?_, ?_, ?_⟩
    · exact congrArg Prod.snd hp.2
    · exact (hright.1.comp (φ p) (contDiffAt_id.prodMk contDiffAt_const)).fst
    · have heq : LI.transverseShift true (g p) = (φ p, c) := by simp [transverseShift, φ, hgp, hf]
      rw [heq] at hleft
      exact (congrArg Prod.fst hleft).trans hgp
  obtain ⟨W, V, _, ho, hw, hv, hsub'⟩ :=
    generalized_tube_lemma hc isCompact_singleton isOpen_interior hsub
  exact ⟨V, φ, π, ho, hv rfl, fun z hz => ⟨hval z hz, fun b hb =>
    (show (z, b) ∈ S from interior_subset (hsub' ⟨hw hz, hb⟩)) hz⟩⟩

/-!

## C. Periodic coordinates

-/

/-- Extend the orbit parametrisation over nearby levels while preserving its periods. -/
lemma exists_torusFamily (y : connectedComponentIn (LI.jointLevel c) x) :
    Nonempty (LI.TorusFamily hc y) := by
  obtain ⟨V, φ, π, ho, hv, h⟩ := LI.exists_level_tube hc
  let f := fun t => (LI.jointFlow hc t y).val
  let ψ := fun p : Times × Times => φ (f p.2, p.1)
  have hp (p : Times × Times) (hb : p.1 ∈ V) :=
    (h _ (LI.jointFlow hc p.2 y).property).2 _ hb
  have hs (p : Times × Times) (hb : p.1 ∈ V) : ContDiffAt ℝ ∞ ψ p :=
    (hp p hb).1.comp p (((LI.contDiff_jointFlow hc y).contDiffAt.comp p
      contDiffAt_snd).prodMk contDiffAt_fst)
  refine ⟨⟨V, ho, hv, ψ, fun t => (h _ (LI.jointFlow hc t y).property).1, hs, ?_,
    fun p hb => (hp p hb).2.1, fun p hb => (hp p hb).2.2.1, ?_⟩⟩
  · intro p hb
    have hd := ((hs p hb).differentiableAt (by simp)).hasFDerivAt
    have df := (LI.hasStrictFDerivAt_integralMap (hp p hb).2.1).hasFDerivAt
    have dr := ((hp p hb).2.2.2.1.differentiableAt (by simp)).hasFDerivAt
    have he : (LI.integralMap ∘ ψ) =ᶠ[𝓝 p] Prod.fst :=
      (continuousAt_fst.eventually (ho.eventually_mem hb)).mono fun q hq => (hp q hq).2.2.1
    have hr : (π ∘ ψ) =ᶠ[𝓝 p] f ∘ Prod.snd :=
      (continuousAt_fst.eventually (ho.eventually_mem hb)).mono fun q hq => (hp q hq).2.2.2.2
    have hf := (df.comp p hd).unique (hasFDerivAt_fst.congr_of_eventuallyEq he)
    have ht := (dr.comp p hd).unique
      (((LI.hasStrictFDerivAt_jointFlow hc y p.2).hasFDerivAt.comp p
        hasFDerivAt_snd).congr_of_eventuallyEq hr)
    intro a b hab
    apply Prod.ext
    · exact (DFunLike.congr_fun hf a).symm.trans
        ((congrArg (LI.integralDifferential (ψ p)) hab).trans (DFunLike.congr_fun hf b))
    · have hu := (connectedComponentIn_subset _ _ (LI.jointFlow hc p.2 y).property).1
      apply LinearMap.ker_eq_bot.mp (LI.ker_orbitDifferential hu)
      exact (DFunLike.congr_fun ht a).symm.trans
        ((congrArg (fderiv ℝ π (ψ p)) hab).trans (DFunLike.congr_fun ht b))
  · intro b hb t s
    rw [← LI.jointFlow_eq_iff hc y]
    constructor
    · intro he
      apply Subtype.ext
      exact (hp (b, t) hb).2.2.2.2.symm.trans
        ((congrArg π he).trans (hp (b, s) hb).2.2.2.2)
    · intro he
      exact congrArg (fun z => φ (z, b)) (congrArg Subtype.val he)

end ClassicalMechanics.LiouvilleIntegrableOn
