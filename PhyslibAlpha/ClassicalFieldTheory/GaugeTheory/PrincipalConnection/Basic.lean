/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.PrincipalBundle.Basic

/-!
# Principal connections

Smooth connection one-forms on a smooth principal `G`-bundle for a Lie group `G`, their
horizontal distributions, local gauge potentials, and the canonical flat connection on the
trivial bundle.

## i. Overview

In the geometric formulation of gauge theory, a gauge field on a smooth principal `G`-bundle
`P → B` (with base a smooth real manifold `B` and structure group a smooth real Lie group `G`) is
a principal connection (`PrincipalConnection IB IG G P`). It is a smooth one-form `c` on the total
space `P` with values in the Lie algebra `GroupLieAlgebra IG G` satisfying two axioms:

1. **Vertical reproduction:** `c.form p (X#_p) = X` for every `X ∈ GroupLieAlgebra IG G`, where
   `X#_p = ContMDiffPrincipalBundle.fundamentalVectorField IB IG p X` is the fundamental vertical
   vector field.
2. **Right-equivariance:** `c.form (p • g) (dR_g v) = Ad_{g⁻¹} (c.form p v)` for every `g : G`
   and `v ∈ T_p P`.

Smoothness is stated directly on the tangent bundle: the map `v ↦ ⟨1, c.form v.proj v.snd⟩` from
`TangentBundle (IB.prod IG) (TotalSpace G P)` into `TangentBundle IG G` is `C^∞`.

At each point `p : TotalSpace G P`, the kernel `c.horizontalSubspace p` is a right-invariant
horizontal subspace complementing the vertical directions: every tangent vector `v` splits as
`c.horizontalPart p v + (c.form p v)#_p` with `c.horizontalPart p v ∈ c.horizontalSubspace p` and
`dπ (c.horizontalPart p v) = dπ v`.

Pulling `c` back along a smooth section `σ : B → TotalSpace G P` gives the local gauge potential
`c.pullbackPotential σ`, a smooth Lie-algebra-valued one-form on `B`. Changing the section by a
smooth group-valued map `u : B → G` via `σ' b = σ b <• u b` transforms the potential by
`A' = Ad_{u⁻¹} A + u^* θ_L`, where `θ_L` is the left Maurer–Cartan form
(`PrincipalConnection.pullbackPotential_smul`). On the trivial bundle `Bundle.Trivial B G`, the
pullback of `θ_L` along the fibre projection defines the canonical flat connection
`PrincipalConnection.trivial IB IG G B`, whose potential on the identity section vanishes.

## ii. Key results

- `PrincipalConnection` : a smooth principal connection one-form on a smooth principal `G`-bundle.
- `PrincipalConnection.horizontalSubspace` and `PrincipalConnection.horizontalPart` : the
  right-invariant horizontal distribution and horizontal-vertical splitting of `T_p P`.
- `PrincipalConnection.pullback` : pullback of a principal connection along a smooth
  `G`-equivariant map of the total space.
- `PrincipalConnection.pullbackPotential` : the local gauge potential obtained by pulling back a
  connection along a smooth section `σ : B → TotalSpace G P`.
- `PrincipalConnection.pullbackPotential_smul` : transformation law of local gauge potentials
  under changing section by a smooth map `u : B → G`.
- `PrincipalConnection.trivial` : the canonical flat connection on `Bundle.Trivial B G`.

## iii. Table of contents

- A. Principal connections
- B. Horizontal distribution and tangent splitting
- C. Pullback along smooth equivariant bundle maps
- D. Local gauge potentials and section changes
- E. The canonical flat connection on the trivial bundle

## iv. References

* None.
-/

@[expose] public section

open Bundle ContMDiffPrincipalBundle GroupLieAlgebra MulOpposite TauCeti
open scoped ContDiff ContMDiffPrincipalBundle Manifold RightActions

/-!
## A. Principal connections
-/

section Def

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffPrincipalBundle IB IG ∞ G P]

/-- A smooth principal connection on a smooth principal `G`-bundle `P → B`: a smooth
`GroupLieAlgebra IG G`-valued one-form on the total space `P` that reproduces generators on
fundamental vertical vector fields and transforms by `Ad_{g⁻¹}` under right translation. -/
@[ext] structure PrincipalConnection where
  /-- The Lie-algebra-valued connection one-form at each point of the total space. -/
  form : ∀ p : TotalSpace G P, TangentSpace (IB.prod IG) p →L[ℝ] GroupLieAlgebra IG G
  /-- Vertical reproduction: evaluating on `X#_p` returns `X`. -/
  vertical : ∀ p X, form p (fundamentalVectorField IB IG p X) = X
  /-- Right-equivariance: `ω_{p • g} (dR_g v) = Ad_{g⁻¹} (ω_p v)`. -/
  equivariant : ∀ p (g : G) v,
    form (p <• g) (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) =
      adjoint IG g⁻¹ (form p v)
  /-- The connection is smooth on the tangent bundle `TP`. -/
  smooth : ContMDiff (IB.prod IG).tangent IG.tangent ∞
    (fun v : TangentBundle (IB.prod IG) (TotalSpace G P) =>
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
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffPrincipalBundle IB IG ∞ G P]

attribute [simp] PrincipalConnection.vertical

/-!
## B. Horizontal distribution and tangent splitting
-/

/-- The horizontal subspace `H_p = ker c_p ⊆ T_p P` defined by a principal connection `c`. -/
noncomputable def horizontalSubspace (c : PrincipalConnection IB IG G P) (p : TotalSpace G P) :
    Submodule ℝ (TangentSpace (IB.prod IG) p) :=
  LinearMap.ker (c.form p).toLinearMap

/-- A tangent vector lies in `horizontalSubspace` iff it is annihilated by `c`. -/
@[simp]
lemma mem_horizontalSubspace_iff (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    v ∈ c.horizontalSubspace p ↔ c.form p v = 0 := Iff.rfl

/-- The horizontal projection of a tangent vector `v ∈ T_p P`, obtained by subtracting the
fundamental vertical vector field of `c_p v`. -/
noncomputable def horizontalPart (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) : TangentSpace (IB.prod IG) p :=
  v - fundamentalVectorField IB IG p (c.form p v)

/-- Evaluating a principal connection on the horizontal part of any tangent vector yields zero. -/
@[simp]
lemma form_horizontalPart (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    c.form p (c.horizontalPart p v) = 0 := by
  rw [horizontalPart, map_sub, c.vertical, sub_self]

/-- The horizontal part of any tangent vector lies in the horizontal subspace. -/
lemma horizontalPart_mem (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    c.horizontalPart p v ∈ c.horizontalSubspace p :=
  c.form_horizontalPart p v

/-- Every tangent vector decomposes as its horizontal part plus the fundamental vertical vector
field of its connection value. -/
lemma eq_horizontalPart_add_vertical (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    v = c.horizontalPart p v + fundamentalVectorField IB IG p (c.form p v) :=
  (sub_add_cancel v _).symm

/-- Taking the horizontal part preserves the base projection `dπ`. -/
@[simp]
lemma mfderiv_proj_horizontalPart (c : PrincipalConnection IB IG G P) (p : TotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) IB (π G P) p (c.horizontalPart p v) =
      mfderiv (IB.prod IG) IB (π G P) p v := by
  rw [horizontalPart, map_sub,
    mfderiv_proj_fundamentalVectorField IB IG (n := ∞) (by simp), sub_zero]

/-- The horizontal distribution is right-invariant: `dR_g (H_p) ⊆ H_{p • g}`. -/
lemma rightTranslation_mem_horizontalSubspace (c : PrincipalConnection IB IG G P)
    {p : TotalSpace G P} {v : TangentSpace (IB.prod IG) p} (hv : v ∈ c.horizontalSubspace p)
    (g : G) :
    mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v ∈ c.horizontalSubspace (p <• g) := by
  rw [mem_horizontalSubspace_iff, c.equivariant, (mem_horizontalSubspace_iff c p v).1 hv, map_zero]

/-- The vertical and horizontal subspaces intersect trivially: a fundamental vertical vector
field `X#_p` is horizontal only if `X = 0`. -/
lemma eq_zero_of_fundamentalVectorField_mem_horizontalSubspace (c : PrincipalConnection IB IG G P)
    {p : TotalSpace G P} {X : GroupLieAlgebra IG G}
    (hX : fundamentalVectorField IB IG p X ∈ c.horizontalSubspace p) : X = 0 := by
  simpa [mem_horizontalSubspace_iff, c.vertical] using hX

/-!
## C. Pullback along smooth equivariant bundle maps
-/

/-- A smooth `G`-equivariant map `f : P → P` preserves fundamental vertical vector fields:
`df_p (X#_p) = X#_{f p}`. -/
lemma mfderiv_fundamentalVectorField_of_equivariant
    {f : TotalSpace G P → TotalSpace G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : TotalSpace G P) (X : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) (IB.prod IG) f p (fundamentalVectorField IB IG p X) =
      fundamentalVectorField IB IG (f p) X := by
  have hcomp_eq : f ∘ (fun g : G => p <• g) = fun g : G => f p <• g := by
    funext g; exact heq p g
  have horb_p : MDifferentiableAt IG (IB.prod IG) (fun g : G => p <• g) (1 : G) :=
    (contMDiff_orbitMap (IB := IB) (IG := IG) (n := ∞) p).contMDiffAt.mdifferentiableAt (by simp)
  have hf_at : MDifferentiableAt (IB.prod IG) (IB.prod IG) f (p <• (1 : G)) :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have horb_fp : MDifferentiableAt IG (IB.prod IG) (fun g : G => f p <• g) (1 : G) :=
    (contMDiff_orbitMap (IB := IB) (IG := IG) (n := ∞) (f p)).contMDiffAt.mdifferentiableAt
      (by simp)
  have hL := hf_at.hasMFDerivAt.comp (1 : G) horb_p.hasMFDerivAt
  have huniq := (hL.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans
    horb_fp.hasMFDerivAt.mfderiv
  have huniqX := congrArg (fun L => L X) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at huniqX
  have hcast := congrArg (tangentSpaceCast (IB.prod IG) (f p <• (1 : G)) (f p)) huniqX
  have hp1 : p <• (1 : G) = p := by simp
  rw [fundamentalVectorField_apply, fundamentalVectorField_apply]
  clear huniq huniqX
  generalize mfderiv IG (IB.prod IG) (fun g : G => p <• g) 1 X = v at hcast ⊢
  revert v hcast
  generalize p <• (1 : G) = q at hp1 ⊢
  subst hp1
  intro v hcast
  exact hcast

/-- The differential of a smooth `G`-equivariant map `f : P → P` commutes with right
translation. -/
lemma mfderiv_comm_rightTranslation_of_equivariant
    {f : TotalSpace G P → TotalSpace G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : TotalSpace G P) (g : G) (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) (IB.prod IG) f (p <• g)
        (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) =
      tangentSpaceCast (IB.prod IG) (f p <• g) (f (p <• g))
        (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) (f p)
          (mfderiv (IB.prod IG) (IB.prod IG) f p v)) := by
  have hcomp_eq : f ∘ (· <• g) = (· <• g) ∘ f := by
    funext q; exact heq q g
  have hR_p : MDifferentiableAt (IB.prod IG) (IB.prod IG) (· <• g) p :=
    (contMDiff_rightTranslation (IB := IB) (IG := IG) (n := ∞) g).contMDiffAt.mdifferentiableAt
      (by simp)
  have hf_pg : MDifferentiableAt (IB.prod IG) (IB.prod IG) f (p <• g) :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hf_p : MDifferentiableAt (IB.prod IG) (IB.prod IG) f p :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hR_fp : MDifferentiableAt (IB.prod IG) (IB.prod IG) (· <• g) (f p) :=
    (contMDiff_rightTranslation (IB := IB) (IG := IG) (n := ∞) g).contMDiffAt.mdifferentiableAt
      (by simp)
  have hL := hf_pg.hasMFDerivAt.comp p hR_p.hasMFDerivAt
  have hR := hR_fp.hasMFDerivAt.comp p hf_p.hasMFDerivAt
  have huniq := (hR.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hcomp_eq)).mfderiv.symm.trans
    hL.mfderiv
  exact (congrArg (fun L => L v) huniq).symm

/-- Pull a principal connection `c` back along a smooth `G`-equivariant map `f : P → P`. -/
noncomputable def pullback (c : PrincipalConnection IB IG G P)
    (f : TotalSpace G P → TotalSpace G P)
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
    have hc := c.equivariant (f p) g (mfderiv (IB.prod IG) (IB.prod IG) f p v)
    rw [ContinuousLinearMap.comp_apply, ← hc]
    generalize mfderiv (IB.prod IG) (IB.prod IG) (· <• g) (f p)
      (mfderiv (IB.prod IG) (IB.prod IG) f p v) = w
    revert w
    generalize f (p <• g) = q at hfg ⊢
    subst hfg
    intro w
    rfl
  smooth := c.smooth.comp (hf.contMDiff_tangentMap le_rfl)

@[simp]
lemma pullback_form_apply (c : PrincipalConnection IB IG G P)
    (f : TotalSpace G P → TotalSpace G P)
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : TotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    (c.pullback f hf heq).form p v = c.form (f p) (mfderiv (IB.prod IG) (IB.prod IG) f p v) := rfl

/-!
## D. Local gauge potentials and section changes
-/

/-- The gauge potential on `B` obtained by pulling back a principal connection `c` along a smooth
section (or smooth map) `σ : B → TotalSpace G P`: `A_b(v) = c_{σ b}(dσ_b(v))`. -/
noncomputable def pullbackPotential (c : PrincipalConnection IB IG G P)
    (σ : B → TotalSpace G P) (b : B) :
    TangentSpace IB b →L[ℝ] GroupLieAlgebra IG G :=
  (c.form (σ b)).comp (mfderiv IB (IB.prod IG) σ b)

lemma pullbackPotential_apply (c : PrincipalConnection IB IG G P)
    (σ : B → TotalSpace G P) (b : B) (v : TangentSpace IB b) :
    c.pullbackPotential σ b v = c.form (σ b) (mfderiv IB (IB.prod IG) σ b v) := rfl

/-- The pullback potential along a smooth section is smooth as a map `TB → TG` over `1 : G`. -/
lemma contMDiff_pullbackPotential (c : PrincipalConnection IB IG G P)
    {σ : B → TotalSpace G P} (hσ : ContMDiff IB (IB.prod IG) ∞ σ) :
    ContMDiff IB.tangent IG.tangent ∞
      (fun v : TangentBundle IB B =>
        TotalSpace.mk' EG (1 : G) (c.pullbackPotential σ v.proj v.snd)) :=
  c.smooth.comp (hσ.contMDiff_tangentMap le_rfl)

set_option backward.isDefEq.respectTransparency false in
/-- **Gauge transformation law of local potentials:** changing a smooth section `σ` to
`σ' b = σ b <• u b` by a smooth map `u : B → G` transforms the pullback potential by
`A' = Ad_{u⁻¹} A + u^* θ_L`, where `θ_L` is the left Maurer–Cartan form. -/
lemma pullbackPotential_smul (c : PrincipalConnection IB IG G P)
    {σ : B → TotalSpace G P} {u : B → G}
    (hσ : ContMDiff IB (IB.prod IG) ∞ σ) (hu : ContMDiff IB IG ∞ u)
    (b : B) (v : TangentSpace IB b) :
    c.pullbackPotential (fun x => σ x <• u x) b v =
      adjoint IG (u b)⁻¹ (c.pullbackPotential σ b v) +
        leftMaurerCartan IG (u b) (mfderiv IB IG u b v) := by
  have hact : MDifferentiableAt ((IB.prod IG).prod IG) (IB.prod IG)
      (fun z : TotalSpace G P × G => z.1 <• z.2) (σ b, u b) :=
    (contMDiff_rightAction (IB := IB) (IG := IG) (n := ∞) (P := P)).contMDiffAt.mdifferentiableAt
      (by simp)
  have hσ_at : MDifferentiableAt IB (IB.prod IG) σ b := hσ.contMDiffAt.mdifferentiableAt (by simp)
  have hu_at : MDifferentiableAt IB IG u b := hu.contMDiffAt.mdifferentiableAt (by simp)
  have hpair : MDifferentiableAt IB ((IB.prod IG).prod IG) (fun x => (σ x, u x)) b :=
    hσ_at.prodMk hu_at
  have hcomp_v : mfderiv IB (IB.prod IG) (fun x => σ x <• u x) b v =
      mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun z : TotalSpace G P × G => z.1 <• z.2) (σ b, u b)
        (mfderiv IB ((IB.prod IG).prod IG) (fun x => (σ x, u x)) b v) :=
    mfderiv_comp_apply b hact hpair v
  rw [pullbackPotential_apply, hcomp_v,
    mfderiv_rightAction_apply IB IG (n := ∞) (by simp),
    map_add, c.equivariant, c.vertical]
  have hprod := mfderiv_prodMk hσ_at hu_at
  have h1 : (mfderiv IB ((IB.prod IG).prod IG) (fun x => (σ x, u x)) b v).1 =
      mfderiv IB (IB.prod IG) σ b v := by
    rw [hprod]; rfl
  have h2 : (mfderiv IB ((IB.prod IG).prod IG) (fun x => (σ x, u x)) b v).2 =
      mfderiv IB IG u b v := by
    rw [hprod]; rfl
  rw [h1, h2, pullbackPotential_apply]

/-!
## E. The canonical flat connection on the trivial bundle
-/

section Trivial

variable (IB IG G B)

lemma contMDiff_trivialSnd :
    ContMDiff (IB.prod IG) IG ∞
      (fun p : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G p).2) :=
  contMDiff_snd.comp (contMDiff_trivialToProd (IB := IB) (IG := IG) (n := ∞))

/-- The canonical flat connection on the trivial principal bundle `Bundle.Trivial B G`, defined
as the pullback of the left Maurer–Cartan form `θ_L` along the fibre projection. -/
noncomputable def trivial : PrincipalConnection IB IG G (Bundle.Trivial B G) where
  form p := (leftMaurerCartan IG (TotalSpace.toProd B G p).2).comp
    (mfderiv (IB.prod IG) IG (fun q : TotalSpace G (Bundle.Trivial B G) =>
      (TotalSpace.toProd B G q).2) p)
  vertical p X := by
    rw [ContinuousLinearMap.comp_apply, fundamentalVectorField_apply]
    have hcomp_eq : (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) ∘
        (fun g : G => p <• g) = ((TotalSpace.toProd B G p).2 * ·) := by
      funext g; rfl
    have horb : MDifferentiableAt IG (IB.prod IG) (fun g : G => p <• g) (1 : G) :=
      (contMDiff_orbitMap (IB := IB) (IG := IG) (n := ∞) p).contMDiffAt.mdifferentiableAt (by simp)
    have hsnd : MDifferentiableAt (IB.prod IG) IG
        (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) (p <• (1 : G)) :=
      (contMDiff_trivialSnd IB IG G B).contMDiffAt.mdifferentiableAt (by simp)
    have hmul : MDifferentiableAt IG IG ((TotalSpace.toProd B G p).2 * ·) (1 : G) :=
      (contMDiff_mul_left (I := IG) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have hL := hsnd.hasMFDerivAt.comp (1 : G) horb.hasMFDerivAt
    have huniq := (hL.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans hmul.hasMFDerivAt.mfderiv
    have huniqX := congrArg (fun L => L X) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at huniqX
    refine Eq.trans ?_
      (leftMaurerCartan_mfderiv_mul_left IG (n := ∞) (by simp) (TotalSpace.toProd B G p).2 X)
    have hp1 : p <• (1 : G) = p := by simp
    have hcast := congrArg (leftMaurerCartan IG ((TotalSpace.toProd B G p).2 * 1)) huniqX
    refine Eq.trans ?_ hcast
    clear huniq huniqX hcast
    generalize mfderiv IG (IB.prod IG) (fun g : G => p <• g) 1 X = v
    revert v
    generalize p <• (1 : G) = q at hp1 ⊢
    subst hp1
    intro v
    have hq_id : tangentSpaceCast (IB.prod IG) q q v = v := rfl
    rw [hq_id]
    have h1 : (TotalSpace.toProd B G q).2 * 1 = (TotalSpace.toProd B G q).2 := mul_one _
    generalize mfderiv (IB.prod IG) IG
      (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) q v = w
    revert w
    generalize (TotalSpace.toProd B G q).2 * 1 = a at h1 ⊢
    subst h1
    intro w
    rfl
  equivariant p g v := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hcomp_eq : (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) ∘
        (· <• g) = (· * g) ∘ (fun q => (TotalSpace.toProd B G q).2) := by
      funext q; rfl
    have hR : MDifferentiableAt (IB.prod IG) (IB.prod IG) (· <• g) p :=
      (contMDiff_rightTranslation (IB := IB) (IG := IG) (n := ∞) g).contMDiffAt.mdifferentiableAt
        (by simp)
    have hsnd_pg : MDifferentiableAt (IB.prod IG) IG
        (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) (p <• g) :=
      (contMDiff_trivialSnd IB IG G B).contMDiffAt.mdifferentiableAt (by simp)
    have hsnd_p : MDifferentiableAt (IB.prod IG) IG
        (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) p :=
      (contMDiff_trivialSnd IB IG G B).contMDiffAt.mdifferentiableAt (by simp)
    have hmul : MDifferentiableAt IG IG (· * g) (TotalSpace.toProd B G p).2 :=
      (contMDiff_mul_right (I := IG) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
    have hL := hsnd_pg.hasMFDerivAt.comp p hR.hasMFDerivAt
    have hR' := hmul.hasMFDerivAt.comp p hsnd_p.hasMFDerivAt
    have huniq := (hL.congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans hR'.mfderiv
    have huniqV := congrArg (fun L => L v) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at huniqV
    have hmc := leftMaurerCartan_mfderiv_mul_right IG (n := ∞) (by simp)
      (TotalSpace.toProd B G p).2 g
      (mfderiv (IB.prod IG) IG (fun q : TotalSpace G (Bundle.Trivial B G) =>
        (TotalSpace.toProd B G q).2) p v)
    rw [← hmc, ← huniqV]
    rfl
  smooth :=
    (contMDiff_leftMaurerCartan IG).comp
      ((contMDiff_trivialSnd IB IG G B).contMDiff_tangentMap le_rfl)

/-- The canonical flat connection has vanishing gauge potential on the identity section
`b ↦ ⟨b, 1⟩`. -/
@[simp]
lemma pullbackPotential_trivial_one (b : B) :
    (trivial IB IG G B).pullbackPotential
      (fun x : B => (TotalSpace.mk' G x (1 : G) : TotalSpace G (Bundle.Trivial B G))) b = 0 := by
  ext v
  rw [pullbackPotential_apply, zero_apply]
  change leftMaurerCartan IG (1 : G)
    (mfderiv (IB.prod IG) IG
      (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) ⟨b, 1⟩
      (mfderiv IB (IB.prod IG)
        (fun x : B => (TotalSpace.mk' G x (1 : G) : TotalSpace G (Bundle.Trivial B G))) b v)) = 0
  have hsec : MDifferentiableAt IB (IB.prod IG)
      (fun x : B => (TotalSpace.mk' G x (1 : G) : TotalSpace G (Bundle.Trivial B G))) b :=
    ((contMDiff_trivialOfProd (IB := IB) (IG := IG) (n := ∞)).comp
      (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.mdifferentiableAt (by simp)
  have hsnd : MDifferentiableAt (IB.prod IG) IG
      (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) ⟨b, 1⟩ :=
    (contMDiff_trivialSnd IB IG G B).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp_eq : (fun q : TotalSpace G (Bundle.Trivial B G) => (TotalSpace.toProd B G q).2) ∘
      (fun x : B => (TotalSpace.mk' G x (1 : G) : TotalSpace G (Bundle.Trivial B G))) =
      fun _ => (1 : G) := rfl
  rw [← mfderiv_comp_apply b hsnd hsec v, hcomp_eq, mfderiv_const, zero_apply, map_zero]

end Trivial

end PrincipalConnection
