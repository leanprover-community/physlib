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

Pulling `c` back along a smooth map `σ : M → ManifoldTotalSpace G P` gives a Lie-algebra-valued
one-form `c.pullbackPotential σ`, the local gauge potential when `σ` is a section.
Changing the map by a smooth `u : M → G` via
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
- `GaugeTheory.PrincipalConnection.horizontalPartCLM` and
  `GaugeTheory.PrincipalConnection.mfderiv_rightTranslation_horizontalPart` : the horizontal
  projection as a continuous linear map and its right-invariance.
- `GaugeTheory.PrincipalConnection.pullback` : pullback of a principal connection along a smooth
  `G`-equivariant map of the total space.
- `GaugeTheory.PrincipalConnection.pullbackPotential` and
  `GaugeTheory.PrincipalConnection.pullbackPotential_smul` : local gauge potentials and their
  section-change transformation law.
- `GaugeTheory.PrincipalConnection.trivialIdentitySection` and
  `GaugeTheory.PrincipalConnection.trivial` : the identity section and canonical flat connection
  on `Bundle.Trivial B G`.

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

open Bundle DifferentialForm GroupLieAlgebra MulOpposite TauCeti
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
  have hproj := (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).contMDiffAt (x := p)
    |>.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (1 : G) hproj horb (by simp) X
  rw [hconst, mfderiv_const] at h
  exact h.symm

variable {IB IG} in
/-- Right translation `R_g` maps the fundamental vertical vector field `X#_p` to
`(Ad_{g⁻¹} X)#_{p <• g}`. -/
lemma mfderiv_rightTranslation_fundamentalVectorField
    (p : ManifoldTotalSpace G P) (g : G) (X : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p (fundamentalVectorField IB IG p X) =
      fundamentalVectorField IB IG (p <• g) (adjoint IG g⁻¹ X) := by
  have hcomp_eq : (· <• g) ∘ (fun h : G => p <• h) =
      (fun k : G => (p <• g) <• k) ∘ (fun h : G => g⁻¹ * h * (g⁻¹)⁻¹) := by
    funext h; simp [← mul_smul, ← MulOpposite.op_mul, mul_assoc]
  have hR := (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).mdifferentiable
    (by simp) (p <• (1 : G))
  have hconj : MDifferentiableAt IG IG (fun h : G => g⁻¹ * h * (g⁻¹)⁻¹) 1 :=
    ((contMDiff_mul_right (I := IG) (n := ∞) (a := (g⁻¹)⁻¹)).comp
      (contMDiff_mul_left (I := IG) (n := ∞) (a := g⁻¹))).contMDiffAt.mdifferentiableAt (by simp)
  have hL := hR.hasMFDerivAt.comp (1 : G) (PrincipalBundle.mdifferentiableAt_orbit
    (IB := IB) (IG := IG) (n := ∞) (by simp) p 1).hasMFDerivAt
  have hR' := (PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞) (by simp)
    (p <• g) (g⁻¹ * 1 * (g⁻¹)⁻¹)).hasMFDerivAt.comp (1 : G) hconj.hasMFDerivAt
  have hX := congrArg (· X)
    ((hL.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hcomp_eq.symm)).mfderiv.symm.trans
      hR'.mfderiv)
  exact ((congrArg (fun q => mfderiv (IB.prod IG) (IB.prod IG) (· <• g) q
      (mfderiv IG (IB.prod IG) (fun h : G => p <• h) 1 X)) (by simp)).symm.trans hX).trans
    (congrArg (fun u => mfderiv IG (IB.prod IG) (fun k : G => (p <• g) <• k) u
      (mfderiv IG IG (fun h : G => g⁻¹ * h * (g⁻¹)⁻¹) 1 X)) (by simp))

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
  have hmul := (contMDiff_mul_left (I := IG) (n := ∞) (a := g⁻¹)).contMDiffAt (x := g)
    |>.mdifferentiableAt (by simp)
  have horb_pg := PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞)
    (by simp) (p <• g) (1 : G)
  have h := mfderiv_comp_apply_of_eq g horb_pg hmul (inv_mul_cancel g) vw.2
  rw [← heq] at h
  exact h

/-- At `(p, 1)` the differential of the right action sends `(v, X)` to `v + X#_p`. -/
lemma mfderiv_rightAction_one (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) (X : GroupLieAlgebra IG G) :
    mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun z : ManifoldTotalSpace G P × G => z.1 <• z.2) (p, 1) (v, X) =
      v + fundamentalVectorField IB IG p X := by
  have hright : (· <• (1 : G)) = (id : ManifoldTotalSpace G P → _) := by funext q; simp
  refine (mfderiv_rightAction_apply IB IG p 1 (v, X)).trans ?_
  rw [hright, mfderiv_id]
  exact congrArg (v + ·) ((congrArg (fundamentalVectorField IB IG (p <• (1 : G)))
    (leftMaurerCartan_one_apply IG X)).trans
      (congrArg (fun q => fundamentalVectorField IB IG q X) (congrFun hright p)))

end FundamentalVectorField

end PrincipalConnection

/-!
## B. Principal connections
-/

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [ContMDiffFiberBundle ∞ G P IB IG]

variable (IB IG G P) in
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

namespace PrincipalConnection

attribute [simp] PrincipalConnection.vertical

/-- The connection one-form is a differentiable `GroupLieAlgebra`-valued `1`-form at every point
of the total space. -/
lemma mdiffFormAt_form (c : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P) :
    MDiffFormAt (IB.prod IG) (ofLinear (IB.prod IG) c.form) p :=
  mdiffFormAt_ofLinear_of_contMDiff_tangentSpace (n := ∞) (by simp) c.smooth p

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

/-- The horizontal projection `v ↦ v - (c.form p v)#_p` as a continuous linear endomorphism of
`T_p P`. -/
noncomputable def horizontalPartCLM (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) :
    TangentSpace (IB.prod IG) p →L[ℝ] TangentSpace (IB.prod IG) p :=
  ContinuousLinearMap.id ℝ (TangentSpace (IB.prod IG) p) -
    (fundamentalVectorField IB IG p).comp (c.form p)

@[simp]
lemma horizontalPartCLM_apply (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    c.horizontalPartCLM p v = c.horizontalPart p v := rfl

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

/-- The horizontal projection commutes with right translation: `dR_g (h v) = h (dR_g v)`. -/
lemma mfderiv_rightTranslation_horizontalPart [PrincipalBundle G P]
    (c : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P) (g : G)
    (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p (c.horizontalPart p v) =
      c.horizontalPart (p <• g) (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p v) := by
  rw [horizontalPart, horizontalPart, map_sub,
    mfderiv_rightTranslation_fundamentalVectorField, c.equivariant]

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
  have hf_at := hf.contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (1 : G) hf_at horb_p (by simp) X
  rw [hcomp_eq] at h
  exact h.symm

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
  have hR (q : ManifoldTotalSpace G P) :=
    (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).mdifferentiable (by simp) q
  have hdf := hf.mdifferentiable (by simp)
  have h := mfderiv_comp_apply p (hdf (p <• g)) (hR p) v
  rw [hcomp_eq, mfderiv_comp_apply p (hR (f p)) (hdf p)] at h
  exact h.symm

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
    rw [ContinuousLinearMap.comp_apply, mfderiv_comm_rightTranslation_of_equivariant hf heq p g v,
      heq p g]
    exact c.equivariant (f p) g _
  smooth := c.smooth.comp (hf.contMDiff_tangentMap le_rfl)

@[simp]
lemma pullback_form_apply [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    (f : ManifoldTotalSpace G P → ManifoldTotalSpace G P)
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    (c.pullback f hf heq).form p v = c.form (f p) (mfderiv (IB.prod IG) (IB.prod IG) f p v) := rfl

/-- Smooth `G`-equivariant bundle maps intertwine the horizontal projections of `c.pullback f`
and `c`. -/
lemma mfderiv_equivariant_horizontalPart [PrincipalBundle G P]
    (c : PrincipalConnection IB IG G P)
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) p) :
    mfderiv (IB.prod IG) (IB.prod IG) f p ((c.pullback f hf heq).horizontalPart p v) =
      c.horizontalPart (f p) (mfderiv (IB.prod IG) (IB.prod IG) f p v) := by
  rw [horizontalPart, horizontalPart, map_sub,
    mfderiv_fundamentalVectorField_of_equivariant hf heq, pullback_form_apply]

/-!
## E. Local gauge potentials and section changes
-/

section PullbackPotential

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Pull back the connection form along `σ : M → ManifoldTotalSpace G P`. For a section of
the bundle this is the local gauge potential on the base. -/
noncomputable def pullbackPotential (c : PrincipalConnection IB IG G P)
    (σ : M → ManifoldTotalSpace G P) (b : M) :
    TangentSpace IM b →L[ℝ] GroupLieAlgebra IG G :=
  (c.form (σ b)).comp (mfderiv IM (IB.prod IG) σ b)

lemma pullbackPotential_apply (c : PrincipalConnection IB IG G P)
    (σ : M → ManifoldTotalSpace G P) (b : M) (v : TangentSpace IM b) :
    c.pullbackPotential σ b v = c.form (σ b) (mfderiv IM (IB.prod IG) σ b v) := rfl

/-- The pullback along a smooth map is smooth as a map `TM → TG` over `1 : G`. -/
lemma contMDiff_pullbackPotential [IsManifold IM ∞ M] (c : PrincipalConnection IB IG G P)
    {σ : M → ManifoldTotalSpace G P} (hσ : ContMDiff IM (IB.prod IG) ∞ σ) :
    ContMDiff IM.tangent IG.tangent ∞
      (fun v : TangentBundle IM M =>
        TotalSpace.mk' EG (1 : G) (c.pullbackPotential σ v.proj v.snd)) :=
  c.smooth.comp (hσ.contMDiff_tangentMap le_rfl)

/-- **Section-change law for local potentials:** changing a smooth map `σ` to
`σ' b = σ b <• u b` by a smooth map `u : M → G` transforms the pullback potential by
`A' = Ad_{u⁻¹} A + u^* θ_L`, where `θ_L` is the left Maurer–Cartan form. -/
lemma pullbackPotential_smul [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    {σ : M → ManifoldTotalSpace G P} {u : M → G}
    (hσ : ContMDiff IM (IB.prod IG) ∞ σ) (hu : ContMDiff IM IG ∞ u)
    (b : M) (v : TangentSpace IM b) :
    c.pullbackPotential (fun x => σ x <• u x) b v =
      adjoint IG (u b)⁻¹ (c.pullbackPotential σ b v) +
        leftMaurerCartan IG (u b) (mfderiv IM IG u b v) := by
  have hact := (PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞) (P := P))
    |>.contMDiffAt (x := (σ b, u b)) |>.mdifferentiableAt (by simp)
  have hσ_at := hσ.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
  have hu_at := hu.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
  have hcomp_v : mfderiv IM (IB.prod IG) (fun x => σ x <• u x) b v =
      mfderiv ((IB.prod IG).prod IG) (IB.prod IG)
        (fun z : ManifoldTotalSpace G P × G => z.1 <• z.2) (σ b, u b)
        (mfderiv IM ((IB.prod IG).prod IG) (fun x => (σ x, u x)) b v) :=
    mfderiv_comp_apply b hact (hσ_at.prodMk hu_at) v
  rw [pullbackPotential_apply, hcomp_v, mfderiv_rightAction_apply IB IG,
    mfderiv_prodMk hσ_at hu_at, map_add, pullbackPotential_apply]
  exact congrArg₂ (· + ·) (c.equivariant (σ b) (u b) _) (c.vertical _ _)

end PullbackPotential

/-!
## F. The canonical flat connection on the trivial bundle
-/

section Trivial

/-- The canonical identity section `b ↦ (b, 1)` of `ManifoldTotalSpace G (Bundle.Trivial B G)`. -/
def trivialIdentitySection (B G : Type*) [TopologicalSpace B] [TopologicalSpace G] [One G] :
    B → ManifoldTotalSpace G (Bundle.Trivial B G) :=
  fun b => ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩

lemma contMDiff_trivialIdentitySection (IB : ModelWithCorners ℝ EB HB)
    (IG : ModelWithCorners ℝ EG HG) (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
    (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [One G] :
    ContMDiff IB (IB.prod IG) ∞ (trivialIdentitySection B G) :=
  ((ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).symm.contMDiff.comp
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : G))))).congr fun x =>
    (ManifoldTotalSpace.diffeomorphProd_symm_apply ∞ IB IG (x, 1)).symm

variable (IB IG G B)

omit [Group G] [LieGroup IG ∞ G] [IsManifold IB ∞ B] in
lemma contMDiff_trivialSnd :
    ContMDiff (IB.prod IG) IG ∞
      (fun p : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2) :=
  (contMDiff_snd.comp (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).contMDiff).congr fun p =>
    (congrArg Prod.snd (ManifoldTotalSpace.diffeomorphProd_apply ∞ IB IG p)).symm

lemma trivialSnd_smul (p : ManifoldTotalSpace G (Bundle.Trivial B G)) (g : G) :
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
    have hcomp_eq : (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) ∘ (fun g : G => p <• g) =
        (((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm p).2 * ·) :=
      funext (trivialSnd_smul G B p)
    have horb := PrincipalBundle.mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞)
      (by simp) p (1 : G)
    have hsnd := (contMDiff_trivialSnd IB IG G B).mdifferentiable (by simp) p
    have h := congrArg (fun f : G → G => leftMaurerCartan IG (f 1) (mfderiv IG IG f 1 X)) hcomp_eq
    rw [mfderiv_comp_apply_of_eq (1 : G) hsnd horb (by simp) X,
      leftMaurerCartan_mfderiv_mul_left IG (n := ∞) (by simp)] at h
    rw [Function.comp_apply, show p <• (1 : G) = p by simp] at h
    exact h
  equivariant p g v := by
    have hcomp_eq : (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
        ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) ∘ (· <• g) =
        (· * g) ∘ (fun q =>
          ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) :=
      funext fun q => trivialSnd_smul G B q g
    have hR := (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).mdifferentiable (by simp) p
    have hsnd := (contMDiff_trivialSnd IB IG G B).mdifferentiable (by simp)
    have hmul := (contMDiff_mul_right (I := IG) (n := ∞) (a := g)).mdifferentiable (by simp)
    have h := congrArg (fun f : ManifoldTotalSpace G (Bundle.Trivial B G) → G =>
      leftMaurerCartan IG (f p) (mfderiv (IB.prod IG) IG f p v)) hcomp_eq
    rw [mfderiv_comp_apply p (hsnd (p <• g)) hR, mfderiv_comp_apply p (hmul _) (hsnd p)] at h
    exact h.trans (leftMaurerCartan_mfderiv_mul_right IG (n := ∞) (by simp) _ g _)
  smooth :=
    (contMDiff_leftMaurerCartan IG).comp
      ((contMDiff_trivialSnd IB IG G B).contMDiff_tangentMap le_rfl)

/-- The canonical flat connection has vanishing gauge potential on the identity section
`b ↦ homeomorph ⟨b, 1⟩`. -/
@[simp]
lemma pullbackPotential_trivial_one (b : B) :
    (trivial IB IG G B).pullbackPotential (IM := IB) (trivialIdentitySection B G) b = 0 := by
  ext v
  rw [pullbackPotential_apply, zero_apply]
  have hsec := (contMDiff_trivialIdentitySection IB IG B G).mdifferentiable (by simp) b
  have hsnd := (contMDiff_trivialSnd IB IG G B).contMDiffAt
    (x := trivialIdentitySection B G b)
    |>.mdifferentiableAt (by simp)
  have hcomp_eq : (fun q : ManifoldTotalSpace G (Bundle.Trivial B G) =>
      ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2) ∘
      trivialIdentitySection B G =
      fun _ => (1 : G) := by
    funext x
    dsimp only [Function.comp_apply, trivialIdentitySection]
    rw [Homeomorph.symm_apply_apply]
  have h0 (f : B → G) (hf : f = fun _ => 1) : mfderiv IB IG f b v = 0 := by
    subst f
    rw [mfderiv_const, zero_apply]
  dsimp only [trivial, ContinuousLinearMap.comp_apply]
  rw [← mfderiv_comp_apply b hsnd hsec v, h0 _ hcomp_eq, map_zero]

end Trivial

end PrincipalConnection

end GaugeTheory
