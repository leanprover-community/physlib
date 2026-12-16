/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import PhyslibAlpha.Mathematics.Geometry.Manifold.LieGroup.Adjoint
public import PhyslibAlpha.Mathematics.TauCeti.Topology.FiberBundle.Principal.Basic

/-!
# Smooth principal bundles

`C^n` principal `G`-bundles over a `C^n` manifold `B` with structure group a `C^n` Lie group `G`,
the resulting `C^n` manifold structure on the total space, and fundamental vertical vector fields.

## i. Overview

A topological principal `G`-bundle `TauCeti.PrincipalBundle G P` over a `C^n` manifold `B` with
structure group a `C^n` Lie group `G` is a `C^n` principal bundle
(`ContMDiffPrincipalBundle IB IG n G P`) when every transition function
`b ↦ e.coordChange e' b 1` between trivializations of its atlas is `C^n` on the overlap
`e.baseSet ∩ e'.baseSet`.

Since `TotalSpace G P` is already a charted space modelled on `B × G` via its trivializations
(`FiberBundle.chartedSpace'`) and `B × G` is modelled on `ModelProd HB HG`, composing the two
gives a `ChartedSpace (ModelProd HB HG) (TotalSpace G P)` structure. Because coordinate changes
between equivariant trivializations are left multiplications `(b, g) ↦ (b, c(b) * g)` with `C^n`
transition function `c` and `C^n` group multiplication, `TotalSpace G P` inherits an
`IsManifold (IB.prod IG) n` structure.

With this manifold structure, a map into `TotalSpace G P` is `C^n` exactly when its base
projection and its fibre coordinate in an atlas trivialization are `C^n`. Consequently the bundle
projection, the right `G`-action, and the division map are all `C^n`, and the trivial principal
bundle `Bundle.Trivial B G` is `C^n`. For each `p : TotalSpace G P`, differentiating the orbit map
`g ↦ p <• g` at `1 : G` produces the fundamental vertical vector field
`ContMDiffPrincipalBundle.fundamentalVectorField IB IG p : GroupLieAlgebra IG G →L[𝕜]
TangentSpace (IB.prod IG) p`, which lies in the kernel of `mfderiv (π G P)` and transforms under
right translation by `GroupLieAlgebra.adjoint IG g⁻¹`.

## ii. Key results

- `ContMDiffPrincipalBundle` : mixin class stating that the transition functions of a principal
  `G`-bundle are `C^n`.
- `ContMDiffPrincipalBundle.chartedSpace` and `ContMDiffPrincipalBundle.isManifold` : the `C^n`
  manifold structure on `TotalSpace G P` modelled on `IB.prod IG`.
- `ContMDiffPrincipalBundle.contMDiffWithinAt_iff` : a map into `TotalSpace G P` is `C^n` iff its
  base projection and fibre coordinate in an atlas trivialization are `C^n`.
- `ContMDiffPrincipalBundle.contMDiff_proj`, `ContMDiffPrincipalBundle.contMDiff_rightAction`,
  and `ContMDiffPrincipalBundle.contMDiff_division` : smoothness of the projection, right action,
  and division map.
- `ContMDiffPrincipalBundle.trivial` : `Bundle.Trivial B G` is a `C^n` principal bundle.
- `ContMDiffPrincipalBundle.fundamentalVectorField` : the fundamental vertical vector field
  `X ↦ X#_p` at `p : TotalSpace G P`.
- `ContMDiffPrincipalBundle.mfderiv_proj_fundamentalVectorField` : fundamental vector fields are
  vertical.
- `ContMDiffPrincipalBundle.mfderiv_rightTranslation_fundamentalVectorField` : right-equivariance
  of fundamental vector fields, `dR_g (X#_p) = (Ad_{g⁻¹} X)#_{p • g}`.
- `ContMDiffPrincipalBundle.mfderiv_rightAction_apply` : the differential of the right action
  `(p, g) ↦ p <• g` is `dR_g(v) + (θ_L(g)(w))#_{p • g}`.

## iii. Table of contents

- A. `C^n` principal bundles and transition functions
- B. The manifold structure on the total space
- C. Smoothness characterization and bundle operations
- D. The trivial smooth principal bundle
- E. Fundamental vertical vector fields

## iv. References

* None.
-/

@[expose] public section

open Bundle Filter MulOpposite OpenPartialHomeomorph Set TauCeti Topology
open scoped ContDiff Manifold RightActions

/-!
## A. `C^n` principal bundles and transition functions
-/

section Def

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners 𝕜 EG HG)
  (n : ℕ∞ω)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- A topological principal `G`-bundle `P → B` over a charted space `B` with model `IB` and
structure group `G` with model `IG` is a `C^n` principal bundle when the transition functions
`b ↦ e.coordChange e' b 1` between trivializations of its atlas are `C^n` on their overlap. -/
class ContMDiffPrincipalBundle : Prop where
  contMDiffOn_coordChange_one :
    ∀ (e e' : Trivialization G (π G P)) [MemTrivializationAtlas e] [MemTrivializationAtlas e'],
      ContMDiffOn IB IG n (fun b : B => e.coordChange e' b 1) (e.baseSet ∩ e'.baseSet)

end Def

namespace ContMDiffPrincipalBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  {n : ℕ∞ω}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- A `C^n` principal bundle is `C^m` for every `m ≤ n`. -/
lemma of_le {m n : ℕ∞ω} (hmn : m ≤ n) [h : ContMDiffPrincipalBundle IB IG n G P] :
    ContMDiffPrincipalBundle IB IG m G P :=
  ⟨fun e e' _ _ => (h.contMDiffOn_coordChange_one e e').of_le hmn⟩

instance {a : ℕ∞ω} [ContMDiffPrincipalBundle IB IG ∞ G P] [h : ENat.LEInfty a] :
    ContMDiffPrincipalBundle IB IG a G P :=
  of_le h.out

instance {a : ℕ∞ω} [ContMDiffPrincipalBundle IB IG ω G P] :
    ContMDiffPrincipalBundle IB IG a G P :=
  of_le le_top

section CoordChange

variable [ContMDiffPrincipalBundle IB IG n G P]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
lemma contMDiffAt_coordChange_one {e e' : Trivialization G (π G P)}
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] {b : B}
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) :
    ContMDiffAt IB IG n (fun x : B => e.coordChange e' x 1) b :=
  (ContMDiffPrincipalBundle.contMDiffOn_coordChange_one
    (IB := IB) (IG := IG) (n := n) e e').contMDiffAt <|
    (e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hb, hb'⟩

/-- In a `C^n` principal bundle with a `C^n` Lie structure group, the coordinate change between two
atlas trivializations is `C^n` on their overlap. -/
lemma contMDiffOn_coordChange [LieGroup IG n G] (e e' : Trivialization G (π G P))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContMDiffOn (IB.prod IG) IG n (fun p : B × G => e.coordChange e' p.1 p.2)
      ((e.baseSet ∩ e'.baseSet) ×ˢ univ) := by
  have h1 : ContMDiffOn (IB.prod IG) IG n (fun p : B × G => e.coordChange e' p.1 1)
      ((e.baseSet ∩ e'.baseSet) ×ˢ univ) :=
    (ContMDiffPrincipalBundle.contMDiffOn_coordChange_one
      (IB := IB) (IG := IG) (n := n) e e').comp contMDiffOn_fst (fun _ hp => hp.1)
  refine (h1.mul contMDiffOn_snd).congr fun p hp => ?_
  exact e.coordChange_eq_mul e' hp.1.1 hp.1.2 p.2

/-- The change-of-trivialization map `e.symm ≫ₕ e'` on `B × G` is `C^n` on its source. -/
lemma contMDiffOn_symm_trans [LieGroup IG n G] (e e' : Trivialization G (π G P))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] :
    ContMDiffOn (IB.prod IG) (IB.prod IG) n
      (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph)
      (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph).source := by
  have hsrc : (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph).source =
      (e.baseSet ∩ e'.baseSet) ×ˢ univ := by
    ext ⟨b, g⟩
    simp only [trans_source, symm_source, e.target_eq, e'.source_eq, mem_inter_iff, mem_prod,
      mem_univ, and_true, mem_preimage]
    constructor
    · rintro ⟨hb, hb'⟩
      exact ⟨hb, by simpa [e.proj_symm_apply' hb] using hb'⟩
    · rintro ⟨hb, hb'⟩
      exact ⟨hb, by simpa [e.proj_symm_apply' hb] using hb'⟩
  rw [hsrc]
  refine (contMDiffOn_fst.prodMk
    (contMDiffOn_coordChange (IB := IB) (IG := IG) (n := n) e e')).congr fun ⟨b, g⟩ hp => ?_
  have hb' : (e.toOpenPartialHomeomorph.symm (b, g)).proj ∈ e'.baseSet := by
    simpa [e.proj_symm_apply' hp.1.1] using hp.1.2
  exact Prod.ext ((e'.coe_fst' hb').trans (e.proj_symm_apply' hp.1.1)) rfl

end CoordChange

/-!
## B. The manifold structure on the total space
-/

section Manifold

/-- The charted space structure on the total space of a principal `G`-bundle modelled on
`ModelProd HB HG`, obtained by composing the bundle trivializations into `B × G` with the product
charts of `B × G`. -/
scoped instance chartedSpace : ChartedSpace (ModelProd HB HG) (TotalSpace G P) :=
  ChartedSpace.comp (ModelProd HB HG) (B × G) (TotalSpace G P)

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
lemma chartAt_eq (p : TotalSpace G P) :
    chartAt (ModelProd HB HG) p =
      (trivializationAt G P p.proj).toOpenPartialHomeomorph ≫ₕ
        (chartAt HB p.proj).prod (chartAt HG (trivializationAt G P p.proj p).2) := by
  change chartAt (B × G) p ≫ₕ chartAt (ModelProd HB HG) (chartAt (B × G) p p) = _
  rw [FiberBundle.chartedSpace'_chartAt, prodChartedSpace_chartAt]
  have hfst : ((trivializationAt G P p.proj).toOpenPartialHomeomorph p).1 = p.proj :=
    (trivializationAt G P p.proj).coe_fst' (mem_baseSet_trivializationAt G P p.proj)
  rw [hfst]
  rfl

/-- The total space of a `C^n` principal `G`-bundle over a `C^n` manifold `B` with `C^n` Lie
structure group `G` is naturally a `C^n` manifold modelled on `IB.prod IG`. -/
scoped instance isManifold [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P] :
    IsManifold (IB.prod IG) n (TotalSpace G P) := by
  refine { compatible := ?_ }
  rintro _ _ ⟨_, ⟨e, he, rfl⟩, f, hf, rfl⟩ ⟨_, ⟨e', he', rfl⟩, f', hf', rfl⟩
  have : MemTrivializationAtlas e := ⟨he⟩
  have : MemTrivializationAtlas e' := ⟨he'⟩
  have hloc := (isLocalStructomorphOn_contDiffGroupoid_iff (I := IB.prod IG) (n := n)
      (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph)).2
    ⟨contMDiffOn_symm_trans (IB := IB) (IG := IG) (n := n) e e', by
      simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
        contMDiffOn_symm_trans (IB := IB) (IG := IG) (n := n) e' e⟩
  apply (contDiffGroupoid n (IB.prod IG)).locality
  intro x hx
  simp only [mfld_simps] at hx
  have hxs : x ∈ f.symm ⁻¹' (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph).source :=
    by simp only [hx, mfld_simps]
  have hxs' : x ∈ f.target ∩ f.symm ⁻¹'
      ((e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph).source ∩
        (e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph) ⁻¹' f'.source) := by
    simp only [hx, mfld_simps]
  obtain ⟨φ, hφG, hφ, hφ_dom⟩ := StructureGroupoid.LocalInvariantProp.liftPropOn_indep_chart
    (StructureGroupoid.isLocalStructomorphWithinAt_localInvariantProp
      (contDiffGroupoid n (IB.prod IG)))
    ((contDiffGroupoid n (IB.prod IG)).subset_maximalAtlas hf)
    ((contDiffGroupoid n (IB.prod IG)).subset_maximalAtlas hf') hloc hxs' hxs
  simp_rw [← OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_assoc] at hφ
  simp_rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc]
  have hs : IsOpen (f.symm ≫ₕ e.toOpenPartialHomeomorph.symm ≫ₕ
      e'.toOpenPartialHomeomorph ≫ₕ f').source :=
    (f.symm ≫ₕ e.toOpenPartialHomeomorph.symm ≫ₕ e'.toOpenPartialHomeomorph ≫ₕ f').open_source
  refine ⟨_, hs.inter φ.open_source, ⟨by simp only [hx, mfld_simps], hφ_dom⟩, ?_⟩
  refine (contDiffGroupoid n (IB.prod IG)).mem_of_eqOnSource
    (closedUnderRestriction' hφG hs) ?_
  rw [OpenPartialHomeomorph.restr_source_inter]
  refine OpenPartialHomeomorph.Set.EqOn.restr_eqOn_source (hφ.mono ?_)
  mfld_set_tac

end Manifold

/-!
## C. Smoothness characterization and bundle operations
-/

section Smoothness

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

private lemma contMDiffAt_trivializationAt [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P] (p : TotalSpace G P) :
    ContMDiffAt (IB.prod IG) (IB.prod IG) n
      (trivializationAt G P p.proj).toOpenPartialHomeomorph p := by
  let e₀ := (trivializationAt G P p.proj).toOpenPartialHomeomorph
  let f := chartAt (ModelProd HB HG) (e₀ p)
  have hp_src : p ∈ e₀.source :=
    (trivializationAt G P p.proj).mem_source.2 (mem_baseSet_trivializationAt G P p.proj)
  have hchart : ContMDiffAt (IB.prod IG) (IB.prod IG) n (chartAt (ModelProd HB HG) p) p :=
    (contMDiffOn_chart (I := IB.prod IG) (n := n) (x := p)).contMDiffAt
      ((chartAt (ModelProd HB HG) p).open_source.mem_nhds (mem_chart_source _ p))
  have hchart_p : chartAt (ModelProd HB HG) p p = f (e₀ p) := rfl
  have hfsymm : ContMDiffAt (IB.prod IG) (IB.prod IG) n f.symm (chartAt (ModelProd HB HG) p p) :=
    (contMDiffOn_chart_symm (I := IB.prod IG) (n := n) (x := e₀ p)).contMDiffAt <|
      f.open_target.mem_nhds (hchart_p ▸ f.map_source (mem_chart_source _ (e₀ p)))
  refine (hfsymm.comp p hchart).congr_of_eventuallyEq ?_
  have hmem : (e₀ ≫ₕ f).source ∈ 𝓝 p :=
    (e₀ ≫ₕ f).open_source.mem_nhds ⟨hp_src, mem_chart_source (ModelProd HB HG) (e₀ p)⟩
  filter_upwards [hmem] with q hq
  change e₀ q = f.symm ((e₀ ≫ₕ f) q)
  rw [trans_apply]
  exact (f.left_inv hq.2).symm

/-- An atlas trivialization `e` is `C^n` on its source `e.source`. -/
lemma contMDiffOn_trivialization [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P]
    (e : Trivialization G (π G P)) [MemTrivializationAtlas e] :
    ContMDiffOn (IB.prod IG) (IB.prod IG) n e.toOpenPartialHomeomorph e.source := by
  intro p hp
  let e₀ := (trivializationAt G P p.proj).toOpenPartialHomeomorph
  have hp_src : p ∈ e₀.source :=
    (trivializationAt G P p.proj).mem_source.2 (mem_baseSet_trivializationAt G P p.proj)
  have h1 := (contMDiffAt_trivializationAt (IB := IB) (IG := IG) (n := n) p).contMDiffWithinAt
    (s := e.source)
  have htr : ContMDiffAt (IB.prod IG) (IB.prod IG) n
      (e₀.symm ≫ₕ e.toOpenPartialHomeomorph) (e₀ p) :=
    (contMDiffOn_symm_trans (IB := IB) (IG := IG) (n := n)
      (trivializationAt G P p.proj) e).contMDiffAt <|
      (e₀.symm ≫ₕ e.toOpenPartialHomeomorph).open_source.mem_nhds
        ⟨e₀.map_source hp_src, by change e₀.symm (e₀ p) ∈ e.source; rwa [e₀.left_inv hp_src]⟩
  refine (htr.comp_contMDiffWithinAt p h1).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (e₀.open_source.mem_nhds hp_src)] with q hq
    change e.toOpenPartialHomeomorph q = e.toOpenPartialHomeomorph (e₀.symm (e₀ q))
    rw [e₀.left_inv hq]
  · change e.toOpenPartialHomeomorph p = e.toOpenPartialHomeomorph (e₀.symm (e₀ p))
    rw [e₀.left_inv hp_src]

/-- The inverse of an atlas trivialization `e` is `C^n` on its target `e.target`. -/
lemma contMDiffOn_trivialization_symm [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P]
    (e : Trivialization G (π G P)) [MemTrivializationAtlas e] :
    ContMDiffOn (IB.prod IG) (IB.prod IG) n e.toOpenPartialHomeomorph.symm e.target := by
  intro x hx
  set p := e.toOpenPartialHomeomorph.symm x
  let e₀ := (trivializationAt G P p.proj).toOpenPartialHomeomorph
  let f := chartAt (ModelProd HB HG) (e₀ p)
  have hp_src : p ∈ e₀.source :=
    (trivializationAt G P p.proj).mem_source.2 (mem_baseSet_trivializationAt G P p.proj)
  have htr : ContMDiffAt (IB.prod IG) (IB.prod IG) n (e.toOpenPartialHomeomorph.symm ≫ₕ e₀) x :=
    (contMDiffOn_symm_trans (IB := IB) (IG := IG) (n := n)
      e (trivializationAt G P p.proj)).contMDiffAt <|
      (e.toOpenPartialHomeomorph.symm ≫ₕ e₀).open_source.mem_nhds ⟨hx, hp_src⟩
  have hf : ContMDiffAt (IB.prod IG) (IB.prod IG) n f (e₀ p) :=
    (contMDiffOn_chart (I := IB.prod IG) (n := n) (x := e₀ p)).contMDiffAt
      (f.open_source.mem_nhds (mem_chart_source (ModelProd HB HG) (e₀ p)))
  have hcsymm : ContMDiffAt (IB.prod IG) (IB.prod IG) n
      (chartAt (ModelProd HB HG) p).symm (f (e₀ p)) :=
    (contMDiffOn_chart_symm (I := IB.prod IG) (n := n) (x := p)).contMDiffAt <|
      (chartAt (ModelProd HB HG) p).open_target.mem_nhds <|
        (chartAt (ModelProd HB HG) p).map_source (mem_chart_source (ModelProd HB HG) p)
  have hcomp := (hcsymm.comp x (hf.comp x htr)).contMDiffWithinAt (s := e.target)
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · have hmem : (e.toOpenPartialHomeomorph.symm ≫ₕ (e₀ ≫ₕ f)).source ∈ 𝓝 x :=
      (e.toOpenPartialHomeomorph.symm ≫ₕ (e₀ ≫ₕ f)).open_source.mem_nhds
        ⟨hx, hp_src, mem_chart_source (ModelProd HB HG) (e₀ p)⟩
    filter_upwards [nhdsWithin_le_nhds hmem] with y hy
    change e.toOpenPartialHomeomorph.symm y = (chartAt (ModelProd HB HG) p).symm
      (chartAt (ModelProd HB HG) p (e.toOpenPartialHomeomorph.symm y))
    exact ((chartAt (ModelProd HB HG) p).left_inv hy.2).symm
  · change p = (chartAt (ModelProd HB HG) p).symm (chartAt (ModelProd HB HG) p p)
    exact ((chartAt (ModelProd HB HG) p).left_inv (mem_chart_source (ModelProd HB HG) p)).symm

/-- A map into `TotalSpace G P` is `C^n` within `s` at `x₀` if and only if its base projection
and its fibre coordinate in an atlas trivialization containing `f x₀` are `C^n`. -/
lemma contMDiffWithinAt_iff [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P]
    {e : Trivialization G (π G P)} [MemTrivializationAtlas e]
    {f : M → TotalSpace G P} {s : Set M} {x₀ : M} (he : f x₀ ∈ e.source) :
    ContMDiffWithinAt IM (IB.prod IG) n f s x₀ ↔
      ContMDiffWithinAt IM IB n (fun x => (f x).proj) s x₀ ∧
      ContMDiffWithinAt IM IG n (fun x => (e (f x)).2) s x₀ := by
  constructor
  · intro hf
    have he_at : ContMDiffAt (IB.prod IG) (IB.prod IG) n e.toOpenPartialHomeomorph (f x₀) :=
      (contMDiffOn_trivialization (IB := IB) (IG := IG) (n := n) e).contMDiffAt
        (e.open_source.mem_nhds he)
    have hcomp := he_at.comp_contMDiffWithinAt x₀ hf
    refine ⟨?_, contMDiffAt_snd.comp_contMDiffWithinAt x₀ hcomp⟩
    refine (contMDiffAt_fst.comp_contMDiffWithinAt x₀ hcomp).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hf.continuousWithinAt (e.open_source.mem_nhds he)] with x hx
      exact (e.coe_fst hx).symm
    · exact (e.coe_fst he).symm
  · rintro ⟨hproj, hsnd⟩
    have hpair : ContMDiffWithinAt IM (IB.prod IG) n (fun x => ((f x).proj, (e (f x)).2)) s x₀ :=
      hproj.prodMk hsnd
    have hsymm : ContMDiffAt (IB.prod IG) (IB.prod IG) n e.toOpenPartialHomeomorph.symm
        ((f x₀).proj, (e (f x₀)).2) :=
      (contMDiffOn_trivialization_symm (IB := IB) (IG := IG) (n := n) e).contMDiffAt <|
        e.open_target.mem_nhds (e.mem_target.2 (e.mem_source.1 he))
    refine (hsymm.comp_contMDiffWithinAt x₀ hpair).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hproj.continuousWithinAt (e.open_baseSet.mem_nhds (e.mem_source.1 he))]
        with x hx
      have hfx : f x ∈ e.source := e.mem_source.2 hx
      have hpair_eq : ((f x).proj, (e (f x)).2) = e.toOpenPartialHomeomorph (f x) :=
        Prod.ext (e.coe_fst hfx).symm rfl
      change f x = e.toOpenPartialHomeomorph.symm ((f x).proj, (e (f x)).2)
      rw [hpair_eq, e.toOpenPartialHomeomorph.left_inv hfx]
    · have hpair_eq : ((f x₀).proj, (e (f x₀)).2) = e.toOpenPartialHomeomorph (f x₀) :=
        Prod.ext (e.coe_fst he).symm rfl
      change f x₀ = e.toOpenPartialHomeomorph.symm ((f x₀).proj, (e (f x₀)).2)
      rw [hpair_eq, e.toOpenPartialHomeomorph.left_inv he]

lemma contMDiffAt_iff [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P]
    {e : Trivialization G (π G P)} [MemTrivializationAtlas e]
    {f : M → TotalSpace G P} {x₀ : M} (he : f x₀ ∈ e.source) :
    ContMDiffAt IM (IB.prod IG) n f x₀ ↔
      ContMDiffAt IM IB n (fun x => (f x).proj) x₀ ∧
      ContMDiffAt IM IG n (fun x => (e (f x)).2) x₀ := by
  simpa [← contMDiffWithinAt_univ] using
    contMDiffWithinAt_iff (IM := IM) (IB := IB) (IG := IG) (n := n) (s := univ) he

/-- The bundle projection `π G P : TotalSpace G P → B` is `C^n`. -/
lemma contMDiff_proj [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P] :
    ContMDiff (IB.prod IG) IB n (π G P) := fun p =>
  ((contMDiffAt_iff (IM := IB.prod IG) (IB := IB) (IG := IG) (n := n)
      (e := trivializationAt G P p.proj) (f := id)
      ((trivializationAt G P p.proj).mem_source.2
        (mem_baseSet_trivializationAt G P p.proj))).1 contMDiffAt_id).1

/-- The right action `(p, g) ↦ p <• g` of `G` on `TotalSpace G P` is `C^n`. -/
lemma contMDiff_rightAction [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P] :
    ContMDiff ((IB.prod IG).prod IG) (IB.prod IG) n
      (fun z : TotalSpace G P × G => z.1 <• z.2) := by
  intro ⟨p, g⟩
  set e := trivializationAt G P p.proj
  have hp : p ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt G P p.proj)
  have hpg : p <• g ∈ e.source := by
    rw [e.mem_source, TotalSpace.proj_smul]
    exact mem_baseSet_trivializationAt G P p.proj
  rw [contMDiffAt_iff (IM := (IB.prod IG).prod IG) (M := TotalSpace G P × G)
      (IB := IB) (IG := IG) (n := n) (e := e) hpg]
  refine ⟨?_, ?_⟩
  · have hproj : ContMDiffAt (IB.prod IG) IB n (π G P) p :=
      (contMDiff_proj (IB := IB) (IG := IG) (n := n) (P := P)).contMDiffAt
    have hfst : ContMDiffAt ((IB.prod IG).prod IG) (IB.prod IG) n Prod.fst (p, g) :=
      contMDiffAt_fst
    simp only [TotalSpace.proj_smul]
    exact hproj.comp (p, g) hfst
  · have hfst : ContMDiffAt ((IB.prod IG).prod IG) (IB.prod IG) n Prod.fst (p, g) :=
      contMDiffAt_fst
    have he_snd : ContMDiffAt (IB.prod IG) IG n (fun q : TotalSpace G P => (e q).2) p :=
      ((contMDiffAt_iff (IM := IB.prod IG) (IB := IB) (IG := IG) (n := n) (e := e) (f := id) hp).1
        contMDiffAt_id).2
    have hfst_snd := he_snd.comp (p, g) hfst
    refine (hfst_snd.mul contMDiffAt_snd).congr_of_eventuallyEq ?_
    have hmem : e.source ×ˢ univ ∈ 𝓝 (p, g) :=
      (e.open_source.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩
    filter_upwards [hmem] with ⟨q, h⟩ ⟨hq, _⟩
    exact e.snd_apply_smul (e.mem_source.1 hq) q.2 h

/-- Right translation `p ↦ p <• g` by a fixed `g : G` is `C^n`. -/
lemma contMDiff_rightTranslation [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P] (g : G) :
    ContMDiff (IB.prod IG) (IB.prod IG) n (fun p : TotalSpace G P => p <• g) :=
  (contMDiff_rightAction (IB := IB) (IG := IG) (n := n) (P := P)).comp
    (contMDiff_id.prodMk contMDiff_const)

/-- The orbit map `g ↦ p <• g` at a fixed `p : TotalSpace G P` is `C^n`. -/
lemma contMDiff_orbitMap [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P] (p : TotalSpace G P) :
    ContMDiff IG (IB.prod IG) n (fun g : G => p <• g) :=
  (contMDiff_rightAction (IB := IB) (IG := IG) (n := n) (P := P)).comp
    (contMDiff_const.prodMk contMDiff_id)

/-- The division map of a `C^n` principal bundle is `C^n` on pairs of `C^n` families lying over
a common varying base point. -/
lemma contMDiff_division [IsManifold IB n B] [LieGroup IG n G]
    [ContMDiffPrincipalBundle IB IG n G P]
    {f : M → B} {p q : ∀ x, P (f x)}
    (hp : ContMDiff IM (IB.prod IG) n (fun x => TotalSpace.mk' G (f x) (p x)))
    (hq : ContMDiff IM (IB.prod IG) n (fun x => TotalSpace.mk' G (f x) (q x))) :
    ContMDiff IM IG n (fun x => PrincipalBundle.division G (p x) (q x)) := by
  intro x₀
  set e := trivializationAt G P (f x₀)
  have hx₀ : f x₀ ∈ e.baseSet := mem_baseSet_trivializationAt G P (f x₀)
  have hp_snd := ((contMDiffAt_iff (IM := IM) (IB := IB) (IG := IG) (n := n) (e := e)
      (e.mem_source.2 hx₀)).1 (hp x₀)).2
  have hq_snd := ((contMDiffAt_iff (IM := IM) (IB := IB) (IG := IG) (n := n) (e := e)
      (e.mem_source.2 hx₀)).1 (hq x₀)).2
  have hf_cont : ContinuousAt f x₀ :=
    ((contMDiffAt_iff (IM := IM) (IB := IB) (IG := IG) (n := n) (e := e)
      (e.mem_source.2 hx₀)).1 (hp x₀)).1.continuousAt
  refine (hp_snd.inv.mul hq_snd).congr_of_eventuallyEq ?_
  filter_upwards [hf_cont (e.open_baseSet.mem_nhds hx₀)] with x hx
  exact PrincipalBundle.division_eq_of_mem_baseSet hx (p x) (q x)

end Smoothness

/-!
## D. The trivial smooth principal bundle
-/

section Trivial

/-- The trivial principal bundle `Bundle.Trivial B G` is a `C^n` principal bundle. -/
instance trivial : ContMDiffPrincipalBundle IB IG n G (Bundle.Trivial B G) where
  contMDiffOn_coordChange_one e e' _ _ := by
    rw [Trivial.eq_trivialization B G e, Trivial.eq_trivialization B G e']
    have hconst : (fun b : B =>
        (Trivial.trivialization B G).coordChange (Trivial.trivialization B G) b (1 : G)) =
        fun _ => (1 : G) := by
      ext b
      simp [Trivialization.coordChange]
    rw [hconst]
    exact contMDiffOn_const

/-- The canonical projection `TotalSpace G (Bundle.Trivial B G) → B × G` is `C^n`. -/
lemma contMDiff_trivialToProd [IsManifold IB n B] [LieGroup IG n G] :
    ContMDiff (IB.prod IG) (IB.prod IG) n
      (TotalSpace.toProd B G : TotalSpace G (Bundle.Trivial B G) → B × G) := by
  intro p
  have : MemTrivializationAtlas (Trivial.trivialization B G) := ⟨mem_singleton _⟩
  exact (contMDiffOn_trivialization (IB := IB) (IG := IG) (n := n)
    (P := Bundle.Trivial B G) (Trivial.trivialization B G)).contMDiffAt
    (by simp)

/-- The canonical inclusion `B × G → TotalSpace G (Bundle.Trivial B G)` is `C^n`. -/
lemma contMDiff_trivialOfProd [IsManifold IB n B] [LieGroup IG n G] :
    ContMDiff (IB.prod IG) (IB.prod IG) n
      (fun x : B × G => (TotalSpace.mk' G x.1 x.2 : TotalSpace G (Bundle.Trivial B G))) := by
  intro x
  have : MemTrivializationAtlas (Trivial.trivialization B G) := ⟨mem_singleton _⟩
  exact (contMDiffOn_trivialization_symm (IB := IB) (IG := IG) (n := n)
    (P := Bundle.Trivial B G) (Trivial.trivialization B G)).contMDiffAt
    (by simp)

end Trivial

/-!
## E. Fundamental vertical vector fields
-/

section FundamentalVectorField

variable (IB IG)

/-- The fundamental vertical vector field at `p : TotalSpace G P`: for `X ∈ GroupLieAlgebra IG G`,
`fundamentalVectorField IB IG p X` is the velocity at `1 : G` of the orbit `g ↦ p <• g`. -/
noncomputable def fundamentalVectorField (p : TotalSpace G P) :
    GroupLieAlgebra IG G →L[𝕜] TangentSpace (IB.prod IG) p :=
  (tangentSpaceCast (IB.prod IG) (p <• (1 : G)) p :
      TangentSpace (IB.prod IG) (p <• (1 : G)) →L[𝕜] TangentSpace (IB.prod IG) p).comp
    (mfderiv IG (IB.prod IG) (fun g : G => p <• g) (1 : G))

omit [PrincipalBundle G P] in
lemma fundamentalVectorField_apply (p : TotalSpace G P) (X : GroupLieAlgebra IG G) :
    fundamentalVectorField IB IG p X =
      tangentSpaceCast (IB.prod IG) (p <• (1 : G)) p
        (mfderiv IG (IB.prod IG) (fun g : G => p <• g) (1 : G) X) := rfl

variable [IsManifold IB n B] [LieGroup IG n G] [ContMDiffPrincipalBundle IB IG n G P]

/-- Fundamental vector fields are vertical: they lie in the kernel of `dπ`. -/
lemma mfderiv_proj_fundamentalVectorField (hn : n ≠ 0) (p : TotalSpace G P)
    (X : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) IB (π G P) p (fundamentalVectorField IB IG p X) = 0 := by
  have hconst : (π G P) ∘ (fun g : G => p <• g) = fun _ => p.proj := by
    ext g; exact TotalSpace.proj_smul (op g) p
  have horb : MDifferentiableAt IG (IB.prod IG) (fun g : G => p <• g) (1 : G) :=
    (contMDiff_orbitMap (IB := IB) (IG := IG) (n := n) p).contMDiffAt.mdifferentiableAt hn
  have hproj : MDifferentiableAt (IB.prod IG) IB (π G P) (p <• (1 : G)) :=
    (contMDiff_proj (IB := IB) (IG := IG) (n := n) (P := P)).contMDiffAt.mdifferentiableAt hn
  have hcomp := hproj.hasMFDerivAt.comp (1 : G) horb.hasMFDerivAt
  have hcongr := hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hconst.symm)
  have huniq := hcongr.mfderiv.symm.trans (hasMFDerivAt_const p.proj (1 : G)).mfderiv
  have huniqX := congrArg (fun L => L X) huniq
  simp only [ContinuousLinearMap.comp_apply, zero_apply, ContinuousLinearEquiv.coe_coe] at huniqX
  have hp1 : p <• (1 : G) = p := by simp
  rw [fundamentalVectorField_apply]
  generalize mfderiv IG (IB.prod IG) (fun g : G => p <• g) 1 X = v at huniqX ⊢
  generalize p <• (1 : G) = q at hp1 v huniqX ⊢
  subst hp1
  exact huniqX

/-- Right translation by `g` transforms the fundamental vertical vector field of `X` into the
fundamental vertical vector field of `Ad_{g⁻¹}(X)`. -/
lemma mfderiv_rightTranslation_fundamentalVectorField (hn : n ≠ 0) (p : TotalSpace G P) (g : G)
    (X : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p (fundamentalVectorField IB IG p X) =
      fundamentalVectorField IB IG (p <• g) (GroupLieAlgebra.adjoint IG g⁻¹ X) := by
  have heq : (· <• g) ∘ (fun h : G => p <• h) =
      (fun h : G => (p <• g) <• h) ∘ (fun h : G => g⁻¹ * h * (g⁻¹)⁻¹) := by
    funext h
    simp only [Function.comp_apply, inv_inv]
    rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_assoc,
      mul_inv_cancel_left]
  have horb_p : MDifferentiableAt IG (IB.prod IG) (fun h : G => p <• h) (1 : G) :=
    (contMDiff_orbitMap (IB := IB) (IG := IG) (n := n) p).contMDiffAt.mdifferentiableAt hn
  have hR_g : MDifferentiableAt (IB.prod IG) (IB.prod IG) (· <• g) (p <• (1 : G)) :=
    (contMDiff_rightTranslation (IB := IB) (IG := IG) (n := n) g).contMDiffAt.mdifferentiableAt hn
  have hconj : MDifferentiableAt IG IG (fun h : G => g⁻¹ * h * (g⁻¹)⁻¹) (1 : G) :=
    ((contMDiff_mul_right (I := IG) (n := n) (a := (g⁻¹)⁻¹)).comp
      (contMDiff_mul_left (I := IG) (n := n) (a := g⁻¹))).contMDiffAt.mdifferentiableAt hn
  have horb_pg : MDifferentiableAt IG (IB.prod IG) (fun h : G => (p <• g) <• h)
      (g⁻¹ * 1 * (g⁻¹)⁻¹) :=
    (contMDiff_orbitMap (IB := IB) (IG := IG) (n := n) (p <• g)).contMDiffAt.mdifferentiableAt hn
  have hL := hR_g.hasMFDerivAt.comp (1 : G) horb_p.hasMFDerivAt
  have hR := horb_pg.hasMFDerivAt.comp (1 : G) hconj.hasMFDerivAt
  have huniq := (hL.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)).mfderiv.symm.trans
    hR.mfderiv
  have huniqX := congrArg (fun L => L X) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at huniqX
  have hp1 : p <• (1 : G) = p := by simp
  have hg1 : g⁻¹ * (1 : G) * (g⁻¹)⁻¹ = 1 := by simp
  rw [fundamentalVectorField_apply, fundamentalVectorField_apply, GroupLieAlgebra.adjoint_apply]
  have huniqX' := congrArg (tangentSpaceCast (IB.prod IG)
    (((fun h : G => (p <• g) <• h) ∘ fun h => g⁻¹ * h * (g⁻¹)⁻¹) 1) (p <• g)) huniqX
  clear huniq huniqX
  generalize mfderiv IG (IB.prod IG) (fun h : G => p <• h) 1 X = v at huniqX' ⊢
  generalize mfderiv IG IG (fun h : G => g⁻¹ * h * (g⁻¹)⁻¹) 1 X = w at huniqX' ⊢
  revert v w huniqX'
  generalize p <• (1 : G) = q at hp1
  generalize g⁻¹ * (1 : G) * (g⁻¹)⁻¹ = u at hg1
  subst hp1
  subst hg1
  intro v w huniqX'
  exact huniqX'

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the right action `(p, g) ↦ p <• g` splits into the differential of right
translation plus the fundamental vertical vector field of the left Maurer–Cartan form:
`d(rightAction)_{(p, g)} (v, w) = dR_g (v) + (θ_L(g)(w))#_{p • g}`. -/
lemma mfderiv_rightAction_apply (hn : n ≠ 0) (p : TotalSpace G P) (g : G)
    (vw : TangentSpace ((IB.prod IG).prod IG) (p, g)) :
    mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun z : TotalSpace G P × G => z.1 <• z.2) (p, g) vw =
      mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p vw.1 +
        fundamentalVectorField IB IG (p <• g) (GroupLieAlgebra.leftMaurerCartan IG g vw.2) := by
  have hact : MDifferentiableAt ((IB.prod IG).prod IG) (IB.prod IG)
      (fun z : TotalSpace G P × G => z.1 <• z.2) (p, g) :=
    (contMDiff_rightAction (IB := IB) (IG := IG) (n := n) (P := P)).contMDiffAt.mdifferentiableAt hn
  rw [mfderiv_prod_eq_add_apply hact]
  congr 1
  have heq : (fun h : G => p <• h) = (fun h : G => (p <• g) <• h) ∘ (g⁻¹ * ·) := by
    funext h
    simp only [Function.comp_apply]
    rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel_left]
  have horb_p : MDifferentiableAt IG (IB.prod IG) (fun h : G => p <• h) g :=
    (contMDiff_orbitMap (IB := IB) (IG := IG) (n := n) p).contMDiffAt.mdifferentiableAt hn
  have hmul : MDifferentiableAt IG IG (g⁻¹ * ·) g :=
    (contMDiff_mul_left (I := IG) (n := n) (a := g⁻¹)).contMDiffAt.mdifferentiableAt hn
  have horb_pg : MDifferentiableAt IG (IB.prod IG) (fun h : G => (p <• g) <• h) (g⁻¹ * g) :=
    (contMDiff_orbitMap (IB := IB) (IG := IG) (n := n) (p <• g)).contMDiffAt.mdifferentiableAt hn
  have hR := horb_pg.hasMFDerivAt.comp g hmul.hasMFDerivAt
  have huniq := (horb_p.hasMFDerivAt.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq heq.symm)).mfderiv.symm.trans hR.mfderiv
  have huniqW := congrArg (fun L => L vw.2) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at huniqW
  have hcast := congrArg (tangentSpaceCast (IB.prod IG)
    (((fun h : G => (p <• g) <• h) ∘ (g⁻¹ * ·)) g) (p <• g)) huniqW
  refine hcast.trans ?_
  have hgg : g⁻¹ * g = 1 := inv_mul_cancel g
  rw [fundamentalVectorField_apply, GroupLieAlgebra.leftMaurerCartan_apply]
  clear huniq huniqW hcast
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  generalize mfderiv IG IG (g⁻¹ * ·) g vw.2 = u
  revert u
  generalize g⁻¹ * g = a at hgg ⊢
  subst hgg
  intro u
  rfl

end FundamentalVectorField

end ContMDiffPrincipalBundle
