/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.LieGroup.Adjoint
public import PhyslibAlpha.Mathematics.TauCeti.Geometry.Manifold.FiberBundle.Principal

/-!
# Principal connections

Fundamental vertical vector fields and smooth connection one-forms on a smooth principal
`G`-bundle (`TauCeti.PrincipalBundle G P`, `TauCeti.ContMDiffFiberBundle ∞ G P IB IG`) with
charted total space `TauCeti.ManifoldTotalSpace G P`.

## i. Overview

In the geometric formulation of gauge theory, a gauge field on a smooth principal `G`-bundle
`P → B` (with base a smooth real manifold `B`, structure group a smooth real Lie group `G`, and
charted total space `TauCeti.ManifoldTotalSpace G P`) is a principal connection
(`GaugeTheory.PrincipalConnection IB IG G P`).

Differentiating the orbit map `g ↦ p <• g` at `1 : G` gives the fundamental vertical vector field
`GaugeTheory.PrincipalConnection.fundamentalVectorField IB IG p : GroupLieAlgebra IG G →L[ℝ]
TangentSpace (IB.prod IG) p`, which is vertical and right-equivariant. A principal connection `c`
is a smooth `GroupLieAlgebra IG G`-valued one-form on `ManifoldTotalSpace G P` reproducing
generators on fundamental vertical vector fields (`c.form p (X#_p) = X`) and transforming by
`Ad_{g⁻¹}` under right translation.

At each point `p`, the kernel `c.horizontalSubspace p` is a right-invariant horizontal subspace
complementing the vertical directions: every tangent vector `v` splits as
`c.horizontalPart p v + (c.form p v)#_p` with `dπ (c.horizontalPart p v) = dπ v`.

Pulling `c` back along a smooth section `σ : B → ManifoldTotalSpace G P` gives the local gauge
potential `c.pullbackPotential σ`. Changing the section by a smooth map `u : B → G` via
`σ' b = σ b <• u b` transforms the potential by `A' = Ad_{u⁻¹} A + u^* θ_L`, where `θ_L` is the
left Maurer–Cartan form (`GaugeTheory.PrincipalConnection.pullbackPotential_smul`). On the trivial
bundle `Bundle.Trivial B G`, pulling back `θ_L` along the fiber projection defines the canonical
flat connection `GaugeTheory.PrincipalConnection.trivial IB IG G B`.

## ii. Key results

- `GaugeTheory.PrincipalConnection.fundamentalVectorField` : the fundamental vertical vector field
  `X ↦ X#_p` on `TauCeti.ManifoldTotalSpace G P`.
- `GaugeTheory.PrincipalConnection.mfderiv_rightAction_apply` : differential of the right action
  `(p, g) ↦ p <• g`.
- `GaugeTheory.PrincipalConnection` : a smooth principal connection one-form on a smooth principal
  `G`-bundle.
- `GaugeTheory.PrincipalConnection.horizontalSubspace` and
  `GaugeTheory.PrincipalConnection.horizontalPart` : the right-invariant horizontal distribution
  and horizontal-vertical splitting of `T_p P`.
- `GaugeTheory.PrincipalConnection.pullback` : pullback of a principal connection along a smooth
  `G`-equivariant map of the total space.
- `GaugeTheory.PrincipalConnection.pullbackPotential` and
  `GaugeTheory.PrincipalConnection.pullbackPotential_smul` : local gauge potentials and their
  section-change transformation law.
- `GaugeTheory.PrincipalConnection.trivial` : the canonical flat connection on
  `Bundle.Trivial B G`.

## iii. Table of contents

- A. Fundamental vertical vector fields
- B. Principal connections
- C. Horizontal distribution and tangent splitting
- D. Pullback along smooth equivariant bundle maps
- E. Local gauge potentials and section changes
- F. The canonical flat connection on the trivial bundle

## iv. References

* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle GroupLieAlgebra MulOpposite TauCeti
open scoped ContDiff Manifold RightActions

namespace GaugeTheory

/-!
## A. Fundamental vertical vector fields
-/

namespace PrincipalConnection

section FundamentalVectorField

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- The fundamental vertical vector field at `p : ManifoldTotalSpace G P`: for
`X ∈ GroupLieAlgebra IG G`, `fundamentalVectorField IB IG p X` is the velocity at `1 : G` of the
orbit `g ↦ p <• g`. -/
noncomputable def fundamentalVectorField (p : ManifoldTotalSpace G P) :
    GroupLieAlgebra IG G →L[ℝ] TangentSpace (IB.prod IG) p :=
  (tangentSpaceCast (IB.prod IG) (p <• (1 : G)) p :
      TangentSpace (IB.prod IG) (p <• (1 : G)) →L[ℝ] TangentSpace (IB.prod IG) p).comp
    (mfderiv IG (IB.prod IG) (fun g : G => p <• g) (1 : G))

lemma fundamentalVectorField_apply (p : ManifoldTotalSpace G P) (X : GroupLieAlgebra IG G) :
    fundamentalVectorField IB IG p X =
      tangentSpaceCast (IB.prod IG) (p <• (1 : G)) p
        (mfderiv IG (IB.prod IG) (fun g : G => p <• g) (1 : G) X) := rfl

variable [LieGroup IG ∞ G] [PrincipalBundle G P]

/-- Fundamental vector fields are vertical: they lie in the kernel of `dπ`. -/
lemma mfderiv_proj_fundamentalVectorField (p : ManifoldTotalSpace G P)
    (X : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) IB
        (fun x : ManifoldTotalSpace G P => ((ManifoldTotalSpace.homeomorph G P).symm x).proj) p
        (fundamentalVectorField IB IG p X) = 0 := by
  have hconst : (fun x : ManifoldTotalSpace G P =>
      ((ManifoldTotalSpace.homeomorph G P).symm x).proj) ∘ (fun g : G => p <• g) =
      fun _ => ((ManifoldTotalSpace.homeomorph G P).symm p).proj := by
    funext g
    simp [ManifoldTotalSpace.homeomorph_symm_smul]
  have horb := PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞)
    (by simp) p (1 : G)
  have hproj := (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).contMDiffAt (x := p <• (1 : G))
    |>.mdifferentiableAt (by simp)
  have huniq := ((hproj.hasMFDerivAt.comp (1 : G) horb.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hconst.symm)).mfderiv.symm.trans
    (hasMFDerivAt_const ((ManifoldTotalSpace.homeomorph G P).symm p).proj (1 : G)).mfderiv
  have huniqX := congrArg (fun L => L X) huniq
  simp only [ContinuousLinearMap.comp_apply, zero_apply, ContinuousLinearEquiv.coe_coe] at huniqX
  have hp1 : p <• (1 : G) = p := by simp
  rw [fundamentalVectorField_apply]
  generalize mfderiv IG (IB.prod IG) (fun g : G => p <• g) 1 X = v at huniqX ⊢
  generalize p <• (1 : G) = q at hp1 v huniqX ⊢
  subst hp1
  exact huniqX

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the right action `(p, g) ↦ p <• g` splits into the differential of right
translation plus the fundamental vertical vector field of the left Maurer–Cartan form:
`d(rightAction)_{(p, g)} (v, w) = dR_g (v) + (θ_L(g)(w))#_{p • g}`. -/
lemma mfderiv_rightAction_apply (p : ManifoldTotalSpace G P) (g : G)
    (vw : TangentSpace ((IB.prod IG).prod IG) (p, g)) :
    mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun z : ManifoldTotalSpace G P × G => z.1 <• z.2) (p, g) vw =
      mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p vw.1 +
        fundamentalVectorField IB IG (p <• g) (leftMaurerCartan IG g vw.2) := by
  have hact : MDifferentiableAt ((IB.prod IG).prod IG) (IB.prod IG)
      (fun z : ManifoldTotalSpace G P × G => z.1 <• z.2) (p, g) :=
    (PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞) (P := P)).contMDiffAt
      |>.mdifferentiableAt (by simp)
  rw [mfderiv_prod_eq_add_apply hact]
  congr 1
  have heq : (fun h : G => p <• h) = (fun h : G => (p <• g) <• h) ∘ (g⁻¹ * ·) := by
    funext h
    simp only [Function.comp_apply]
    rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel_left]
  have horb_p := PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞)
    (by simp) p g
  have hmul := (contMDiff_mul_left (I := IG) (n := ∞) (a := g⁻¹)).contMDiffAt (x := g)
    |>.mdifferentiableAt (by simp)
  have horb_pg := PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞)
    (by simp) (p <• g) (g⁻¹ * g)
  have huniq := (horb_p.hasMFDerivAt.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq heq.symm)).mfderiv.symm.trans
    (horb_pg.hasMFDerivAt.comp g hmul.hasMFDerivAt).mfderiv
  have hcast := congrArg (fun L => tangentSpaceCast (IB.prod IG)
    (((fun h : G => (p <• g) <• h) ∘ (g⁻¹ * ·)) g) (p <• g) (L vw.2)) huniq
  refine hcast.trans ?_
  have hgg : g⁻¹ * g = 1 := inv_mul_cancel g
  rw [fundamentalVectorField_apply, leftMaurerCartan_apply]
  clear huniq hcast
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  generalize mfderiv IG IG (g⁻¹ * ·) g vw.2 = u
  revert u
  generalize g⁻¹ * g = a at hgg ⊢
  subst hgg
  intro u
  rfl

end FundamentalVectorField

end PrincipalConnection

/-!
## B. Principal connections
-/

section Def

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- A smooth principal connection on a smooth principal `G`-bundle `P → B`: a smooth
`GroupLieAlgebra IG G`-valued one-form on `TauCeti.ManifoldTotalSpace G P` that reproduces
generators on fundamental vertical vector fields and transforms by `Ad_{g⁻¹}` under right
translation. -/
@[ext] structure PrincipalConnection where
  /-- The Lie-algebra-valued connection one-form at each point of the charted total space. -/
  form : ∀ p : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) p →L[ℝ] GroupLieAlgebra IG G
  /-- Vertical reproduction: evaluating on `X#_p` returns `X`. -/
  vertical : ∀ p X, form p (PrincipalConnection.fundamentalVectorField IB IG p X) = X
  /-- Right-equivariance: `c.form (p • g) (dR_g v) = Ad_{g⁻¹} (c.form p v)`. -/
  equivariant : ∀ p (g : G) v,
    form (p <• g) (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) =
      adjoint IG g⁻¹ (form p v)
  /-- The connection is smooth on the tangent bundle of `ManifoldTotalSpace G P`. -/
  smooth : ContMDiff (IB.prod IG).tangent IG.tangent ∞
    (fun v : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) =>
      TotalSpace.mk' EG (1 : G) (form v.proj v.snd))

end Def

namespace PrincipalConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [ContMDiffFiberBundle ∞ G P IB IG]

attribute [simp] PrincipalConnection.vertical

/-!
## C. Horizontal distribution and tangent splitting
-/

/-- The horizontal subspace `H_p = ker c_p ⊆ T_p P` defined by a principal connection `c`. -/
noncomputable def horizontalSubspace (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) : Submodule ℝ (TangentSpace (IB.prod IG) p) :=
  LinearMap.ker (c.form p).toLinearMap

@[simp]
lemma mem_horizontalSubspace_iff (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    v ∈ c.horizontalSubspace p ↔ c.form p v = 0 := Iff.rfl

/-- The horizontal projection of a tangent vector `v ∈ T_p P`, obtained by subtracting the
fundamental vertical vector field of `c.form p v`. -/
noncomputable def horizontalPart (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    TangentSpace (IB.prod IG) p :=
  v - fundamentalVectorField IB IG p (c.form p v)

@[simp]
lemma form_horizontalPart (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    c.form p (c.horizontalPart p v) = 0 := by
  rw [horizontalPart, map_sub, c.vertical, sub_self]

/-- The horizontal part of any tangent vector lies in the horizontal subspace. -/
lemma horizontalPart_mem (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    c.horizontalPart p v ∈ c.horizontalSubspace p :=
  c.form_horizontalPart p v

/-- Every tangent vector decomposes as its horizontal part plus the fundamental vertical vector
field of its connection value. -/
lemma eq_horizontalPart_add_vertical (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    v = c.horizontalPart p v + fundamentalVectorField IB IG p (c.form p v) :=
  (sub_add_cancel v _).symm

/-- Taking the horizontal part preserves the base projection `dπ`. -/
@[simp]
lemma mfderiv_proj_horizontalPart [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) IB
        (fun x : ManifoldTotalSpace G P => ((ManifoldTotalSpace.homeomorph G P).symm x).proj) p
        (c.horizontalPart p v) =
      mfderiv (IB.prod IG) IB
        (fun x : ManifoldTotalSpace G P => ((ManifoldTotalSpace.homeomorph G P).symm x).proj) p
        v := by
  rw [horizontalPart, map_sub, mfderiv_proj_fundamentalVectorField, sub_zero]

/-- The horizontal distribution is right-invariant: `dR_g (H_p) ⊆ H_{p • g}`. -/
lemma rightTranslation_mem_horizontalSubspace (c : PrincipalConnection IB IG G P)
    {p : ManifoldTotalSpace G P} {v : TangentSpace (IB.prod IG) p}
    (hv : v ∈ c.horizontalSubspace p) (g : G) :
    mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v ∈ c.horizontalSubspace (p <• g) := by
  rw [mem_horizontalSubspace_iff, c.equivariant, (mem_horizontalSubspace_iff c p v).1 hv, map_zero]

/-!
## D. Pullback along smooth equivariant bundle maps
-/

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- A smooth `G`-equivariant map `f : P → P` preserves fundamental vertical vector fields. -/
lemma mfderiv_fundamentalVectorField_of_equivariant [PrincipalBundle G P]
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : ManifoldTotalSpace G P) (X : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) (IB.prod IG) f p (fundamentalVectorField IB IG p X) =
      fundamentalVectorField IB IG (f p) X := by
  have hcomp_eq : f ∘ (fun g : G => p <• g) = fun g : G => f p <• g := by
    funext g; exact heq p g
  have horb_p := PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞)
    (by simp) p (1 : G)
  have hf_at := hf.contMDiffAt (x := p <• (1 : G)) |>.mdifferentiableAt (by simp)
  have horb_fp := PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞)
    (by simp) (f p) (1 : G)
  have huniq := ((hf_at.hasMFDerivAt.comp (1 : G) horb_p.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans
    horb_fp.hasMFDerivAt.mfderiv
  have hcast := congrArg (fun L => tangentSpaceCast (IB.prod IG) (f p <• (1 : G)) (f p) (L X)) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hcast
  have hp1 : p <• (1 : G) = p := by simp
  rw [fundamentalVectorField_apply, fundamentalVectorField_apply]
  clear huniq
  generalize mfderiv IG (IB.prod IG) (fun g : G => p <• g) 1 X = v at hcast ⊢
  revert v hcast
  generalize p <• (1 : G) = q at hp1 ⊢
  subst hp1
  intro v hcast
  exact hcast

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The differential of a smooth `G`-equivariant map `f : P → P` commutes with right
translation. -/
lemma mfderiv_comm_rightTranslation_of_equivariant [PrincipalBundle G P]
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : ManifoldTotalSpace G P) (g : G) (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) (IB.prod IG) f (p <• g)
        (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) =
      tangentSpaceCast (IB.prod IG) (f p <• g) (f (p <• g))
        (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) (f p)
          (mfderiv (IB.prod IG) (IB.prod IG) f p v)) := by
  have hcomp_eq : f ∘ (· <• g) = (· <• g) ∘ f := by funext q; exact heq q g
  have hR_p := (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).contMDiffAt (x := p)
    |>.mdifferentiableAt (by simp)
  have hf_pg := hf.contMDiffAt (x := p <• g) |>.mdifferentiableAt (by simp)
  have hf_p := hf.contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
  have hR_fp := (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).contMDiffAt (x := f p)
    |>.mdifferentiableAt (by simp)
  have huniq := ((hR_fp.hasMFDerivAt.comp p hf_p.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq)).mfderiv.symm.trans
    (hf_pg.hasMFDerivAt.comp p hR_p.hasMFDerivAt).mfderiv
  exact (congrArg (fun L => L v) huniq).symm

/-- Pull a principal connection `c` back along a smooth `G`-equivariant map `f : P → P`. -/
noncomputable def pullback [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    (f : ManifoldTotalSpace G P → ManifoldTotalSpace G P)
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g) :
    PrincipalConnection IB IG G P where
  form p := (c.form (f p)).comp (mfderiv (IB.prod IG) (IB.prod IG) f p)
  vertical p X := by
    rw [ContinuousLinearMap.comp_apply,
      mfderiv_fundamentalVectorField_of_equivariant hf heq p X, c.vertical]
  equivariant p g v := by
    rw [ContinuousLinearMap.comp_apply,
      mfderiv_comm_rightTranslation_of_equivariant hf heq p g v]
    have hfg : f (p <• g) = f p <• g := heq p g
    rw [ContinuousLinearMap.comp_apply,
      ← c.equivariant (f p) g (mfderiv (IB.prod IG) (IB.prod IG) f p v)]
    generalize mfderiv (IB.prod IG) (IB.prod IG) (· <• g) (f p)
      (mfderiv (IB.prod IG) (IB.prod IG) f p v) = w
    revert w
    generalize f (p <• g) = q at hfg ⊢
    subst hfg
    intro w
    rfl
  smooth := c.smooth.comp (hf.contMDiff_tangentMap le_rfl)

@[simp]
lemma pullback_form_apply [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    (f : ManifoldTotalSpace G P → ManifoldTotalSpace G P)
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    (c.pullback f hf heq).form p v = c.form (f p) (mfderiv (IB.prod IG) (IB.prod IG) f p v) := rfl

/-!
## E. Local gauge potentials and section changes
-/

/-- The gauge potential on `B` obtained by pulling back a principal connection `c` along a smooth
section `σ : B → ManifoldTotalSpace G P`: `A_b(v) = c.form (σ b) (dσ_b v)`. -/
noncomputable def pullbackPotential (c : PrincipalConnection IB IG G P)
    (σ : B → ManifoldTotalSpace G P) (b : B) :
    TangentSpace IB b →L[ℝ] GroupLieAlgebra IG G :=
  (c.form (σ b)).comp (mfderiv IB (IB.prod IG) σ b)

lemma pullbackPotential_apply (c : PrincipalConnection IB IG G P)
    (σ : B → ManifoldTotalSpace G P) (b : B) (v : TangentSpace IB b) :
    c.pullbackPotential σ b v = c.form (σ b) (mfderiv IB (IB.prod IG) σ b v) := rfl

/-- The pullback potential along a smooth section is smooth as a map `TB → TG` over `1 : G`. -/
lemma contMDiff_pullbackPotential (c : PrincipalConnection IB IG G P)
    {σ : B → ManifoldTotalSpace G P} (hσ : ContMDiff IB (IB.prod IG) ∞ σ) :
    ContMDiff IB.tangent IG.tangent ∞
      (fun v : TangentBundle IB B =>
        TotalSpace.mk' EG (1 : G) (c.pullbackPotential σ v.proj v.snd)) :=
  c.smooth.comp (hσ.contMDiff_tangentMap le_rfl)

set_option backward.isDefEq.respectTransparency false in
/-- **Section-change law for local potentials:** changing a smooth section `σ` to
`σ' b = σ b <• u b` by a smooth map `u : B → G` transforms the pullback potential by
`A' = Ad_{u⁻¹} A + u^* θ_L`, where `θ_L` is the left Maurer–Cartan form. -/
lemma pullbackPotential_smul [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    {σ : B → ManifoldTotalSpace G P} {u : B → G}
    (hσ : ContMDiff IB (IB.prod IG) ∞ σ) (hu : ContMDiff IB IG ∞ u)
    (b : B) (v : TangentSpace IB b) :
    c.pullbackPotential (fun x => σ x <• u x) b v =
      adjoint IG (u b)⁻¹ (c.pullbackPotential σ b v) +
        leftMaurerCartan IG (u b) (mfderiv IB IG u b v) := by
  have hact := (PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞) (P := P))
    |>.contMDiffAt (x := (σ b, u b)) |>.mdifferentiableAt (by simp)
  have hσ_at := hσ.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
  have hu_at := hu.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
  have hcomp_v : mfderiv IB (IB.prod IG) (fun x => σ x <• u x) b v =
      mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun z : ManifoldTotalSpace G P × G => z.1 <• z.2) (σ b, u b)
        (mfderiv IB ((IB.prod IG).prod IG) (fun x => (σ x, u x)) b v) :=
    mfderiv_comp_apply b hact (hσ_at.prodMk hu_at) v
  rw [pullbackPotential_apply, hcomp_v, mfderiv_rightAction_apply IB IG,
    map_add, c.equivariant, c.vertical]
  have hprod := mfderiv_prodMk hσ_at hu_at
  have h1 : (mfderiv IB ((IB.prod IG).prod IG) (fun x => (σ x, u x)) b v).1 =
      mfderiv IB (IB.prod IG) σ b v := congrArg (fun L => (L v).1) hprod
  have h2 : (mfderiv IB ((IB.prod IG).prod IG) (fun x => (σ x, u x)) b v).2 =
      mfderiv IB IG u b v := congrArg (fun L => (L v).2) hprod
  rw [h1, h2, pullbackPotential_apply]

/-!
## F. The canonical flat connection on the trivial bundle
-/

section Trivial

variable (IB IG G B)

omit [Group G] [LieGroup IG ∞ G] [IsManifold IB ∞ B] in
lemma contMDiff_trivialSnd :
    ContMDiff (IB.prod IG) IG ∞
      (fun p : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2) :=
  (contMDiff_snd.comp (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).contMDiff).congr fun p =>
    (congrArg Prod.snd (ManifoldTotalSpace.diffeomorphProd_apply ∞ IB IG p)).symm

private lemma trivialSnd_smul (p : ManifoldTotalSpace G (Bundle.Trivial B G)) (g : G) :
    ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).2 =
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2 * g := by
  rw [ManifoldTotalSpace.homeomorph_symm_smul]
  rfl

/-- The canonical flat connection on the trivial principal bundle `Bundle.Trivial B G`, defined
as the pullback of the left Maurer–Cartan form `θ_L` along the fiber projection. -/
noncomputable def trivial : PrincipalConnection IB IG G (Bundle.Trivial B G) where
  form p := (leftMaurerCartan IG
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2).comp
    (mfderiv (IB.prod IG) IG (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) p)
  vertical p X := by
    rw [ContinuousLinearMap.comp_apply, fundamentalVectorField_apply]
    have hcomp_eq : (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) ∘ (fun g : G => p <• g) =
        (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2 * ·) :=
      funext (trivialSnd_smul G B p)
    have horb := PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞)
      (by simp) p (1 : G)
    have hsnd := (contMDiff_trivialSnd IB IG G B).contMDiffAt (x := p <• (1 : G))
      |>.mdifferentiableAt (by simp)
    have hmul := (contMDiff_mul_left (I := IG) (n := ∞)
      (a := ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2)).contMDiffAt
      (x := (1 : G)) |>.mdifferentiableAt (by simp)
    have huniq := ((hsnd.hasMFDerivAt.comp (1 : G) horb.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans hmul.hasMFDerivAt.mfderiv
    have hcast := congrArg (fun L => leftMaurerCartan IG
      (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2 * 1) (L X)) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hcast
    refine Eq.trans ?_ (leftMaurerCartan_mfderiv_mul_left IG (n := ∞) (by simp)
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2 X)
    refine Eq.trans ?_ hcast
    have hp1 : p <• (1 : G) = p := by simp
    clear huniq hcast
    generalize mfderiv IG (IB.prod IG) (fun g : G => p <• g) 1 X = v
    revert v
    generalize p <• (1 : G) = q at hp1 ⊢
    subst hp1
    intro v
    have hq_id : tangentSpaceCast (IB.prod IG) q q v = v := rfl
    rw [hq_id]
    have h1 : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2 * 1 =
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2 := mul_one _
    generalize mfderiv (IB.prod IG) IG
      (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) q v = w
    revert w
    generalize ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2 * 1 = a at h1 ⊢
    subst h1
    intro w
    rfl
  equivariant p g v := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hcomp_eq : (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) ∘ (· <• g) =
        (· * g) ∘ (fun q =>
          ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) :=
      funext fun q => trivialSnd_smul G B q g
    have hR := (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).contMDiffAt (x := p)
      |>.mdifferentiableAt (by simp)
    have hsnd_pg := (contMDiff_trivialSnd IB IG G B).contMDiffAt (x := p <• g)
      |>.mdifferentiableAt (by simp)
    have hsnd_p := (contMDiff_trivialSnd IB IG G B).contMDiffAt (x := p)
      |>.mdifferentiableAt (by simp)
    have hmul := (contMDiff_mul_right (I := IG) (n := ∞) (a := g)).contMDiffAt
      (x := ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2)
      |>.mdifferentiableAt (by simp)
    have huniq := ((hsnd_pg.hasMFDerivAt.comp p hR.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans
      (hmul.hasMFDerivAt.comp p hsnd_p.hasMFDerivAt).mfderiv
    have huniqV := congrArg (fun L => L v) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at huniqV
    rw [← leftMaurerCartan_mfderiv_mul_right IG (n := ∞) (by simp), ← huniqV]
    have hpg : ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).2 =
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2 * g :=
      trivialSnd_smul G B p g
    generalize mfderiv (IB.prod IG) IG
      (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) (p <• g)
      (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) = w
    revert w
    generalize ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm (p <• g)).2 = a at hpg ⊢
    subst hpg
    intro w
    rfl
  smooth :=
    (contMDiff_leftMaurerCartan IG).comp
      ((contMDiff_trivialSnd IB IG G B).contMDiff_tangentMap le_rfl)

/-- The canonical flat connection has vanishing gauge potential on the identity section
`b ↦ homeomorph ⟨b, 1⟩`. -/
@[simp]
lemma pullbackPotential_trivial_one (b : B) :
    (trivial IB IG G B).pullbackPotential
      (fun x : B => ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨x, 1⟩) b = 0 := by
  ext v
  rw [pullbackPotential_apply, zero_apply]
  have hsec_smooth : ContMDiff IB (IB.prod IG) ∞
      (fun x : B => ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨x, 1⟩) :=
    ((ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).symm.contMDiff.comp
      (contMDiff_id.prodMk (contMDiff_const (c := (1 : G))))).congr fun x =>
      (ManifoldTotalSpace.diffeomorphProd_symm_apply ∞ IB IG (x, 1)).symm
  have hsec := hsec_smooth.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
  have hsnd := (contMDiff_trivialSnd IB IG G B).contMDiffAt
    (x := ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩)
    |>.mdifferentiableAt (by simp)
  have hcomp_eq : (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) ∘
      (fun x : B => ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨x, 1⟩) =
      fun _ => (1 : G) := by
    funext x; dsimp only [Function.comp_apply]; rw [Homeomorph.symm_apply_apply]
  change leftMaurerCartan IG _
    (mfderiv (IB.prod IG) IG
      (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2)
      (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩)
      (mfderiv IB (IB.prod IG)
        (fun x : B => ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨x, 1⟩) b v)) = 0
  rw [← mfderiv_comp_apply b hsnd hsec v]
  have h0 : mfderiv IB IG
      ((fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) ∘
        fun x : B => ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨x, 1⟩) b v = 0 := by
    have huniq := ((hsnd.hasMFDerivAt.comp b hsec.hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans
      (hasMFDerivAt_const (1 : G) b).mfderiv
    have h := congrArg (fun L => L v) huniq
    simp only [ContinuousLinearMap.comp_apply, zero_apply, ContinuousLinearEquiv.coe_coe] at h
    exact (tangentSpaceCast IG _ (1 : G)).injective <| by
      rw [← mfderiv_comp_apply b hsnd hsec v] at h
      exact h.trans (map_zero _).symm
  rw [h0, map_zero]

end Trivial

end PrincipalConnection

end GaugeTheory
