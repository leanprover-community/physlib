/-
Copyright (c) 2026 Code-yD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Code-yD
-/
module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.InvariantTorus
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

- A. Inversion around a compact set
- B. Transverse shifts
- C. Smooth parametrisation of nearby levels
- D. Periodic coordinates

## iv. References

See `PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.InvariantTorus` for the
parametrisation of the original component by joint times.
-/

@[expose] public section
open Set Filter
open scoped ContDiff Topology
namespace ClassicalMechanics.LiouvilleIntegrableOn

/-!

## A. Inversion around a compact set

-/

/-- A regular map between spaces of equal dimension has an invertible derivative. -/
lemma equiv_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (he : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} {p : E} (hs : ContDiffAt ℝ ∞ f p)
    (hd : Function.Injective (fderiv ℝ f p)) :
    ∃ e : E ≃L[ℝ] F, HasFDerivAt f (e : E →L[ℝ] F) p := by
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (show Function.Injective (fderiv ℝ f p).toLinearMap from hd)
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f p)
    (LinearMap.ker_eq_bot.mpr hd) (LinearMap.range_eq_top.mpr h),
    (hs.differentiableAt (by simp)).hasFDerivAt⟩

/-- A local left inverse of a smooth regular map in equal dimensions is smooth. -/
lemma smooth_left_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → E} {p : E} (hs : ContDiffAt ℝ ∞ f p)
    (hd : Function.Injective (fderiv ℝ f p)) (hl : ∀ᶠ q in 𝓝 p, g (f q) = q) :
    ContDiffAt ℝ ∞ g (f p) := by
  obtain ⟨e, he⟩ := equiv_derivative rfl hs hd
  exact (hs.to_localInverse he (by simp)).congr_of_eventuallyEq
    ((hs.hasStrictFDerivAt he (by simp)).localInverse_unique hl)

private lemma compact_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K) {f : E → E}
    (hi : InjOn f K) (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hd : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ∀ x ∈ K, ContDiffAt ℝ ∞ g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) := by
  have hstrict (x) (hx : x ∈ K) := equiv_derivative rfl (hs x hx) (hd x hx)
  let W := {p : E × E | f p.1 = f p.2 → p.1 = p.2}
  have hw : K ×ˢ K ⊆ interior W := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases h : f x = f y
    · have hxy : x = y := hi hx hy h
      subst y
      obtain ⟨e, he⟩ := hstrict x hx
      have hl := ((hs x hx).hasStrictFDerivAt he (by simp)).eventually_left_inverse
      filter_upwards [continuousAt_fst.eventually hl, continuousAt_snd.eventually hl] with p hp hq
      exact fun h => hp.symm.trans ((congrArg _ h).trans hq)
    · have h₁ : ContinuousAt (fun p : E × E => f p.1) (x, y) :=
        (hs x hx).continuousAt.comp continuousAt_fst
      have h₂ : ContinuousAt (fun p : E × E => f p.2) (x, y) :=
        (hs y hy).continuousAt.comp continuousAt_snd
      filter_upwards [(h₁.prodMk_nhds h₂).eventually
        (isClosed_diagonal.isOpen_compl.eventually_mem
          (show (f x, f y) ∈ (diagonal E)ᶜ from h))] with p hp
      exact fun h => (hp h).elim
  obtain ⟨u, v, hu, hv, hku, hkv, huv⟩ :=
    generalized_tube_lemma hk hk isOpen_interior hw
  have hinj : InjOn f (u ∩ v) := fun a ha b hb => interior_subset (huv (a := (a, b)) ⟨ha.1, hb.2⟩)
  refine ⟨Function.invFunOn f (u ∩ v), fun x hx => ?_⟩
  have hl := (hu.inter hv).eventually_mem (show x ∈ u ∩ v from ⟨hku hx, hkv hx⟩)
  have hg := hl.mono fun _ hz => hinj.leftInvOn_invFunOn hz
  obtain ⟨e, he⟩ := hstrict x hx
  have h := (hs x hx).hasStrictFDerivAt he (by simp)
  have heq := h.localInverse_unique hg
  refine ⟨((hs x hx).to_localInverse he (by simp)).congr_of_eventuallyEq heq, ?_, hg⟩
  filter_upwards [heq, h.eventually_right_inverse] with y hy hy'
  exact (congrArg f hy).trans hy'

/-!

## B. Transverse shifts

-/
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}
  {c : Fin d → ℝ} (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

lemma contDiffAt_integralMap (hx : x ∈ U) : ContDiffAt ℝ ∞ LI.integralMap x :=
  contDiffAt_pi.mpr fun i =>
    (LI.contDiffOn i).contDiffAt (LI.isOpen.mem_nhds hx)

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

private lemma smooth_shift (hx : x ∈ U) : ContDiffAt ℝ ∞ LI.shift (x, 0) :=
  contDiffAt_fst.add (((LI.smooth_normals hx).comp (x, 0) contDiffAt_fst).clm_apply
    contDiffAt_snd)

@[simp] private lemma shift_zero (z : Phase(d)) : LI.shift (z, 0) = z := by simp [shift]

private lemma shift_deriv (hx : x ∈ U) (p : Ext) :
    fderiv ℝ LI.shift (x, 0) p = p.1 + LI.normals x p.2 := by
  have h := ((LI.smooth_normals hx).comp (x, (0 : Fin d → ℝ)) contDiffAt_fst).differentiableAt
    (by simp)
  rw [show fderiv ℝ LI.shift (x, 0) = _ from
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : Fin d → ℝ)))).add
      (h.hasFDerivAt.clm_apply hasFDerivAt_snd)).fderiv]
  simp

private noncomputable def extend (a : Bool) (p : Ext) : Ext :=
  if a then (LI.shift p, LI.integralMap p.1) else (p.1, LI.integralMap (LI.shift p))

private lemma extend_regular (hx : x ∈ U) (a : Bool) :
    ContDiffAt ℝ ∞ (LI.extend a) (x, 0) ∧ Function.Injective (fderiv ℝ (LI.extend a) (x, 0)) := by
  have hs := LI.smooth_shift hx
  have hf := LI.contDiffAt_integralMap hx
  have hf' := LI.contDiffAt_integralMap (show LI.shift (x, 0) ∈ U by simpa)
  have ds := (hs.differentiableAt (by simp)).hasFDerivAt
  have df := (LI.hasStrictFDerivAt_integralMap hx).hasFDerivAt
  have df' := (LI.hasStrictFDerivAt_integralMap (show LI.shift (x, 0) ∈ U by simpa)).hasFDerivAt
  have dp := hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : Fin d → ℝ)))
  cases a
  · refine ⟨contDiffAt_fst.prodMk (hf'.comp _ hs), ?_⟩
    rw [show fderiv ℝ (LI.extend false) (x, 0) = _ from (dp.prodMk (df'.comp _ ds)).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w, v⟩ h
    simp [LI.shift_deriv hx, Prod.ext_iff] at h
    have hw : w = 0 := Prod.ext h.1.1 h.1.2
    subst w
    exact Prod.ext rfl (LI.normals_regular hx v (by simpa using h.2))
  · refine ⟨hs.prodMk (hf.comp (x, (0 : Fin d → ℝ)) contDiffAt_fst), ?_⟩
    rw [show fderiv ℝ (LI.extend true) (x, 0) = _ from (ds.prodMk (df.comp _ dp)).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w, v⟩ h
    simp [LI.shift_deriv hx, Prod.ext_iff] at h
    have hv := LI.normals_regular hx v (by
      have he := congrArg (LI.integralDifferential x)
        (show w + LI.normals x v = 0 from Prod.ext h.1.1 h.1.2)
      simpa [h.2] using he)
    exact Prod.ext (by simpa [hv, Prod.ext_iff] using h.1) hv

/-!

## C. Smooth parametrisation of nearby levels

-/
private lemma smooth_inverse_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → E} {z : E}
    (hs : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g (f z))
    (hr : ∀ᶠ y in 𝓝 (f z), f (g y) = y) (hl : ∀ᶠ x in 𝓝 z, g (f x) = x) :
    ∀ᶠ y in 𝓝 (f z), ContDiffAt ℝ ∞ g y := by
  have ht : Tendsto g (𝓝 (f z)) (𝓝 z) := by
    simpa only [hl.self_of_nhds] using hg.continuousAt.tendsto
  have h₁ : ContDiffAt ℝ 1 g (f z) := hg.of_le (by simp)
  filter_upwards [ht.eventually hs, ht.eventually hl.eventually_nhds, hr,
    h₁.eventually (by simp)] with y hy hleft hright hd
  have df := (hy.differentiableAt (by simp)).hasFDerivAt
  have dg := (hd.differentiableAt (by simp)).hasFDerivAt
  rw [← hright] at dg
  have he := ((dg.comp _ df).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 (g y)] g ∘ f from (show g ∘ f =ᶠ[𝓝 (g y)] id from hleft).symm)).fderiv
  rw [fderiv_id] at he
  have hinj : Function.Injective (fderiv ℝ f (g y)) := by
    intro a b hab
    change ContinuousLinearMap.id ℝ E a = ContinuousLinearMap.id ℝ E b
    rw [he]
    simp [hab]
  exact hright ▸ smooth_left_inverse hy hinj hleft

include hc in
private lemma extend_inverse (a : Bool) :
    ∃ g : Ext → Ext, ∀ z ∈ connectedComponentIn (LI.jointLevel c) x,
      g (z, c) = (z, 0) ∧ (∀ᶠ p in 𝓝 (z, c), ContDiffAt ℝ ∞ g p ∧ LI.extend a (g p) = p) ∧
        ∀ᶠ p in 𝓝 (z, (0 : Fin d → ℝ)), g (LI.extend a p) = p := by
  let K := connectedComponentIn (LI.jointLevel c) x
  have hz (z) (h : z ∈ K) : LI.extend a (z, 0) = (z, c) := by
    have he : LI.integralMap z = c := funext (connectedComponentIn_subset _ _ h).2
    cases a <;> simp [extend, he]
  have hs (p) (h : p ∈ K ×ˢ {(0 : Fin d → ℝ)}) :
      ContDiffAt ℝ ∞ (LI.extend a) p ∧ Function.Injective (fderiv ℝ (LI.extend a) p) := by
    rcases p with ⟨z, v⟩
    obtain rfl : v = 0 := h.2
    exact LI.extend_regular (connectedComponentIn_subset _ _ h.1).1 a
  have hi : InjOn (LI.extend a) (K ×ˢ {(0 : Fin d → ℝ)}) := by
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
  have he : ∀ᶠ p in 𝓝 (z, (0 : Fin d → ℝ)), ContDiffAt ℝ ∞ (LI.extend a) p := by
    filter_upwards [continuousAt_fst.eventually (LI.isOpen.eventually_mem hu),
      (LI.smooth_shift hu).continuousAt.eventually (LI.isOpen.eventually_mem
        (show LI.shift (z, 0) ∈ U by simpa))] with p hp hq
    have hshift : ContDiffAt ℝ ∞ LI.shift p :=
      contDiffAt_fst.add (((LI.smooth_normals hp).comp p contDiffAt_fst).clm_apply
        contDiffAt_snd)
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
  obtain ⟨g, hg⟩ := LI.extend_inverse hc false
  obtain ⟨r, hr⟩ := LI.extend_inverse hc true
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
      simpa only [shift_zero] using (LI.smooth_shift hu).continuousAt.tendsto.comp ht
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs, ht.eventually (hr z hz).2.2,
      (hφ.prodMk_nhds (tendsto_const_nhds (x := c))).eventually (hr z hz).2.1,
      hφ.eventually (LI.isOpen.eventually_mem hu)] with p hp hleft hright hU
    intro hk
    have hf : LI.integralMap p.1 = c := funext (connectedComponentIn_subset _ _ hk).2
    have hgp : (g p).1 = p.1 :=
      show (LI.extend false (g p)).1 = p.1 from congrArg Prod.fst hp.2
    have hgu : (g p).1 ∈ U := hgp.symm ▸ (connectedComponentIn_subset _ _ hk).1
    have hshift : ContDiffAt ℝ ∞ LI.shift (g p) :=
      contDiffAt_fst.add (((LI.smooth_normals hgu).comp (g p) contDiffAt_fst).clm_apply
        contDiffAt_snd)
    refine ⟨hshift.comp p hp.1, hU, ?_, ?_, ?_⟩
    · exact congrArg Prod.snd hp.2
    · exact (hright.1.comp (φ p) (contDiffAt_id.prodMk contDiffAt_const)).fst
    · have heq : LI.extend true (g p) = (φ p, c) := by simp [extend, φ, hgp, hf]
      rw [heq] at hleft
      exact (congrArg Prod.fst hleft).trans hgp
  obtain ⟨W, V, _, ho, hw, hv, hsub'⟩ :=
    generalized_tube_lemma hc isCompact_singleton isOpen_interior hsub
  exact ⟨V, φ, π, ho, hv rfl, fun z hz => ⟨hval z hz, fun b hb =>
    (show (z, b) ∈ S from interior_subset (hsub' ⟨hw hz, hb⟩)) hz⟩⟩

/-!

## D. Periodic coordinates

-/

local notation "Times" => (Fin d → ℝ)

/-- A smooth family of tori with a fixed period group, parametrised by integral values. -/
structure TorusFamily (y : connectedComponentIn (LI.jointLevel c) x) where
  /-- Integral values covered by this family. -/
  base : Set Times
  isOpen : IsOpen base
  mem : c ∈ base
  /-- The lifted parametrisation, in the order integral values, joint times. -/
  chart : Times × Times → Phase(d)
  centre (t : Times) : chart (c, t) = (LI.jointFlow hc t y).val
  smooth (p : Times × Times) : p.1 ∈ base → ContDiffAt ℝ ∞ chart p
  regular (p : Times × Times) : p.1 ∈ base → Function.Injective (fderiv ℝ chart p)
  domain (p : Times × Times) : p.1 ∈ base → chart p ∈ U
  level (p : Times × Times) : p.1 ∈ base → LI.integralMap (chart p) = p.1
  period (b : Times) : b ∈ base → ∀ t s, chart (b, t) = chart (b, s) ↔
    t - s ∈ LI.periods hc y

/-- Extend the orbit parametrisation over nearby levels while preserving its periods. -/
lemma exists_torusFamily (y : connectedComponentIn (LI.jointLevel c) x) :
    Nonempty (LI.TorusFamily hc y) := by
  obtain ⟨V, φ, π, ho, hv, h⟩ := LI.exists_level_tube hc
  let f := fun t => (LI.jointFlow hc t y).val
  let ψ := fun p : Times × Times => φ (f p.2, p.1)
  have hp (p : Times × Times) (hb : p.1 ∈ V) :=
    (h _ (LI.jointFlow hc p.2 y).property).2 _ hb
  have hs (p : Times × Times) (hb : p.1 ∈ V) : ContDiffAt ℝ ∞ ψ p :=
    (hp p hb).1.comp p (((LI.contDiff_orbit hc y).contDiffAt.comp p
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
      (((LI.hasStrictFDerivAt_orbit hc y p.2).hasFDerivAt.comp p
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
