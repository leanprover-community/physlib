/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.PrincipalBundle.GaugeAction

/-!
# Curvature of a principal connection

Bundled principal curvature and field strength two-forms, gauge covariance, and Cartan's equation.

## i. Overview

On a smooth principal `G`-bundle `P → B`, a horizontal, right-equivariant `GroupLieAlgebra`-valued
two-form on `TauCeti.ManifoldTotalSpace G P` (a tensorial two-form of type `Ad`) is bundled as
`GaugeTheory.PrincipalCurvature IB IG G P`, with smooth gauge transformations acting by inverse
pullback. Pulling back along a map or local section `σ : M → P` gives a Lie-algebra-valued
two-form on the base, bundled as `GaugeTheory.FieldStrength IM IG M G`, with smooth `G`-valued maps
acting pointwise by `adjoint`.

Following Kobayashi–Nomizu and Bleecker, the **covariant exterior derivative** of an `n`-form `α`
for a principal connection `c` is `(D_c α)_p(v₁, …, v_{n+1}) = (dα)_p(h v₁, …, h v_{n+1})`
(`covExtDeriv`, for any normable Hausdorff target space including `GroupLieAlgebra IG G`). The
**curvature two-form**
`c.curvature : PrincipalCurvature IB IG G P` is `Ω_c := D_c ω`, which is horizontal,
right-equivariant (`R_g^* Ω_c = Ad_{g⁻¹} ∘ Ω_c`), natural under smooth `G`-equivariant bundle maps
(`curvature_pullback`), gauge-equivariant (`curvature_smul`), vanishes for the trivial connection
(`curvature_trivial`), and on horizontal vector fields satisfies `Ω_c(V, W) = -ω([V, W])`
(`curvature_apply_horizontal_vectorField`).

Pulling `c.form` back along the right action `ρ : P × G → P` and differentiating at `(p, 1)` via
`GroupLieAlgebra.mextDeriv_adjoint_inv` yields **infinitesimal equivariance**
`dω(v, X#) = -⁅ω v, X⁆` (`mextDeriv_form_fundamentalVectorField`), **Cartan's structure
equation** `Ω_c(v, w) = dω(v, w) + ⁅ω v, ω w⁆` (`curvature_eq_mextDeriv_add_bracket`), and the
local **Yang–Mills formula** `F_σ(v, w) = dA(v, w) + ⁅A v, A w⁆`
(`pullbackCurvature_eq_mextDeriv_add_bracket`).

## ii. Key results

- `GaugeTheory.PrincipalCurvature` : bundled horizontal, right-equivariant `GroupLieAlgebra`-valued
  two-form on a principal bundle, with `Zero`, `pullback`, and gauge `MulAction`.
- `GaugeTheory.FieldStrength` : bundled `GroupLieAlgebra`-valued two-form on a base manifold, with
  `Zero` and pointwise adjoint `MulAction`.
- `GaugeTheory.PrincipalConnection.covExtDeriv` : covariant exterior derivative `D_c α = dα ∘ h`.
- `GaugeTheory.PrincipalConnection.curvature`, `curvature_pullback`, and `curvature_smul` :
  curvature two-form `Ω_c = D_c ω`, naturality, and gauge equivariance.
- `GaugeTheory.PrincipalConnection.pullbackCurvature`, `pullbackCurvature_smul`, and
  `pullbackCurvature_smul_gauge` : local field strength and gauge covariance.
- `GaugeTheory.PrincipalConnection.curvature_trivial` and
  `curvature_apply_horizontal_vectorField` : flatness of the trivial connection and the curvature
  on horizontal vector fields.
- `GaugeTheory.PrincipalConnection.curvature_eq_mextDeriv_add_bracket` and
  `pullbackCurvature_eq_mextDeriv_add_bracket` : Cartan's structure equation and the local
  Yang–Mills formula.

## iii. Table of contents

- A. Principal curvature and field strength structures
- B. Covariant exterior derivative and curvature of a connection
- C. Local field strength and gauge covariance
- D. Flatness and horizontal vector fields
- E. Cartan's structure equation
  - E.1. Infinitesimal equivariance
  - E.2. Cartan's equation and the local formula

## iv. References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter II, §5.
* D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981,
  Chapter 2, §2.2; Chapter 3, §3.2. [ref: bleecker_1981]
-/

@[expose] public section

open Bundle DifferentialForm GroupLieAlgebra MulOpposite TauCeti
open scoped ContDiff Manifold RightActions

noncomputable section

namespace GaugeTheory

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-!
## A. Principal curvature and field strength structures
-/

variable (IB IG G P) in
/-- A horizontal, right-equivariant `GroupLieAlgebra IG G`-valued two-form on a smooth principal
`G`-bundle `P → B` (a tensorial two-form of type `Ad`). -/
@[ext] structure PrincipalCurvature where
  /-- The Lie-algebra-valued two-form at each point of the charted total space. -/
  form : ∀ p : ManifoldTotalSpace G P,
    TangentSpace (IB.prod IG) p [⋀^Fin 2]→L[ℝ] GroupLieAlgebra IG G
  /-- Horizontality: evaluating on a fundamental vertical vector field in the first slot
  vanishes. -/
  horizontal : ∀ p X v,
    form p ![PrincipalConnection.fundamentalVectorField IB IG p X, v] = 0
  /-- Right-equivariance: `Ω_{p <• g}(dR_g v, dR_g w) = Ad_{g⁻¹}(Ω_p(v, w))`. -/
  equivariant : ∀ p (g : G) (v : Fin 2 → TangentSpace (IB.prod IG) p),
    form (p <• g) (fun i => mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p (v i)) =
      adjoint IG g⁻¹ (form p v)

namespace PrincipalCurvature

attribute [simp] PrincipalCurvature.horizontal

omit [LieGroup IG ∞ G] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- A principal curvature two-form is antisymmetric in its two tangent arguments. -/
lemma form_swap (Ω : PrincipalCurvature IB IG G P) (p : ManifoldTotalSpace G P)
    (v w : TangentSpace (IB.prod IG) p) : Ω.form p ![v, w] = -Ω.form p ![w, v] :=
  by simpa using (Ω.form p).map_swap ![w, v] zero_ne_one

/-- The zero curvature two-form on a principal bundle. -/
instance instZero : Zero (PrincipalCurvature IB IG G P) :=
  ⟨⟨fun _ => 0, fun _ _ _ => rfl, fun _ _ _ => (map_zero _).symm⟩⟩

omit [LieGroup IG ∞ G] [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp] lemma zero_form (p : ManifoldTotalSpace G P) :
    (0 : PrincipalCurvature IB IG G P).form p = 0 := rfl

/-- Pullback of a principal curvature two-form along a smooth `G`-equivariant bundle map. -/
def pullback [PrincipalBundle G P] (Ω : PrincipalCurvature IB IG G P)
    (f : ManifoldTotalSpace G P → ManifoldTotalSpace G P)
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g) : PrincipalCurvature IB IG G P where
  form := mpullback (IB.prod IG) (IB.prod IG) f Ω.form
  horizontal p X v := by
    rw [mpullback_apply, show (fun i => mfderiv (IB.prod IG) (IB.prod IG) f p
        (![PrincipalConnection.fundamentalVectorField IB IG p X, v] i)) =
        ![PrincipalConnection.fundamentalVectorField IB IG (f p) X,
          mfderiv (IB.prod IG) (IB.prod IG) f p v] by
      funext i; fin_cases i
      · exact PrincipalConnection.mfderiv_fundamentalVectorField_of_equivariant hf heq p X
      · rfl, Ω.horizontal]
  equivariant p g v := by
    rw [mpullback_apply, mpullback_apply, ← Ω.equivariant (f p) g]
    have hR (q : ManifoldTotalSpace G P) :=
      (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).mdifferentiable (by simp) q
    have huniq := (((hf.mdifferentiable (by simp) (p <• g)).hasMFDerivAt.comp p
      (hR p).hasMFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun q => (heq q g).symm))).mfderiv.symm.trans
      ((hR (f p)).hasMFDerivAt.comp p (hf.mdifferentiable (by simp) p).hasMFDerivAt).mfderiv
    rw [show (fun i => mfderiv (IB.prod IG) (IB.prod IG) f (p <• g)
        (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p (v i))) = _ from
      funext fun i => congrArg (· (v i)) huniq]
    exact congrArg (fun q => Ω.form q _) (heq p g)

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp] lemma pullback_form_apply [PrincipalBundle G P] (Ω : PrincipalCurvature IB IG G P)
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f) (heq : ∀ p (g : G), f (p <• g) = f p <• g)
    (p : ManifoldTotalSpace G P) (v : Fin 2 → TangentSpace (IB.prod IG) p) :
    (Ω.pullback f hf heq).form p v =
      Ω.form (f p) (fun i => mfderiv (IB.prod IG) (IB.prod IG) f p (v i)) := rfl

/-- Smooth gauge transformations act on principal curvature two-forms by inverse pullback:
`f • Ω = (f⁻¹)^* Ω`. -/
instance instSMulSmoothGaugeTransforms [IsTopologicalGroup G] [PrincipalBundle G P] :
    SMul (smoothGaugeTransforms IB IG G P) (PrincipalCurvature IB IG G P) where
  smul f Ω := Ω.pullback f⁻¹.1.toManifoldMap f⁻¹.2 f⁻¹.1.toManifoldMap_op_smul

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp] lemma smul_form_apply [IsTopologicalGroup G] [PrincipalBundle G P]
    (f : smoothGaugeTransforms IB IG G P) (Ω : PrincipalCurvature IB IG G P)
    (p : ManifoldTotalSpace G P) (v : Fin 2 → TangentSpace (IB.prod IG) p) :
    (f • Ω).form p v = Ω.form (f⁻¹.1.toManifoldMap p)
      (fun i => mfderiv (IB.prod IG) (IB.prod IG) f⁻¹.1.toManifoldMap p (v i)) := rfl

/-- The gauge action on principal curvature two-forms is a left action. -/
instance instMulActionSmoothGaugeTransforms [IsTopologicalGroup G] [PrincipalBundle G P] :
    MulAction (smoothGaugeTransforms IB IG G P) (PrincipalCurvature IB IG G P) where
  one_smul Ω := by
    ext p v
    have hone : ((1 : smoothGaugeTransforms IB IG G P)⁻¹ :
        smoothGaugeTransforms IB IG G P).1.toManifoldMap = id := by
      rw [inv_one]; exact GaugeTransform.toManifoldMap_one
    rw [smul_form_apply, hone, mfderiv_id]; rfl
  mul_smul f₁ f₂ Ω := by
    ext p v
    have hmul : (f₁ * f₂)⁻¹.1.toManifoldMap = f₂⁻¹.1.toManifoldMap ∘ f₁⁻¹.1.toManifoldMap := by
      rw [mul_inv_rev]; exact GaugeTransform.toManifoldMap_mul f₂⁻¹.1 f₁⁻¹.1
    rw [smul_form_apply, smul_form_apply, smul_form_apply, hmul]
    exact congrArg (Ω.form _) (funext fun i => mfderiv_comp_apply p
      (f₂⁻¹.2.mdifferentiable (by simp) _) (f₁⁻¹.2.mdifferentiable (by simp) p) (v i))

end PrincipalCurvature

/-- A `GroupLieAlgebra IG G`-valued two-form (Yang–Mills field strength) on a manifold `M`. -/
@[ext] structure FieldStrength
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
    (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] where
  /-- The Lie-algebra-valued two-form at each point of the manifold. -/
  form : ∀ x : M, TangentSpace IM x [⋀^Fin 2]→L[ℝ] GroupLieAlgebra IG G

namespace FieldStrength

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

omit [LieGroup IG ∞ G] in
/-- A field strength two-form is antisymmetric in its two tangent arguments. -/
lemma form_swap (F : FieldStrength IM IG M G) (x : M) (v w : TangentSpace IM x) :
    F.form x ![v, w] = -F.form x ![w, v] :=
  by simpa using (F.form x).map_swap ![w, v] zero_ne_one

/-- The zero field strength two-form on a manifold. -/
instance instZero : Zero (FieldStrength IM IG M G) := ⟨⟨fun _ => 0⟩⟩

omit [LieGroup IG ∞ G] in
@[simp] lemma zero_form (x : M) : (0 : FieldStrength IM IG M G).form x = 0 := rfl

/-- Pointwise adjoint action `(U • F)_x = Ad_{U(x)} ∘ F_x` of smooth `G`-valued maps. -/
instance instSMulSmoothMap : SMul C^∞⟮IM, M; IG, G⟯ (FieldStrength IM IG M G) where
  smul U F := ⟨fun x => (adjoint IG (U x)).compContinuousAlternatingMap (F.form x)⟩

omit [LieGroup IG ∞ G] in
@[simp] lemma smul_form (U : C^∞⟮IM, M; IG, G⟯) (F : FieldStrength IM IG M G)
    (x : M) (v : Fin 2 → TangentSpace IM x) : (U • F).form x v = adjoint IG (U x) (F.form x v) :=
  rfl

instance instMulActionSmoothMap : MulAction C^∞⟮IM, M; IG, G⟯ (FieldStrength IM IG M G) where
  one_smul F := by
    ext x v; exact DFunLike.congr_fun (adjoint_one IG (n := ∞) (by simp)) (F.form x v)
  mul_smul U₁ U₂ F := by
    ext x v; exact adjoint_mul_apply IG (n := ∞) (by simp) (U₁ x) (U₂ x) (F.form x v)

end FieldStrength

namespace PrincipalConnection

attribute [local instance] IsManifold.minSmoothness_of_isRCLikeNormedField

/-!
## B. Covariant exterior derivative and curvature of a connection
-/

/-- The covariant exterior derivative of a differential form valued in any normable Hausdorff space
(including `GroupLieAlgebra IG G`), obtained by applying the exterior derivative to the horizontal
projections of the tangent arguments. -/
def covExtDeriv {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsNormableSpace ℝ F] [T2Space F] {n : ℕ}
    (c : PrincipalConnection IB IG G P)
    (α : ∀ p : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) p [⋀^Fin n]→L[ℝ] F)
    (p : ManifoldTotalSpace G P) : TangentSpace (IB.prod IG) p [⋀^Fin (n + 1)]→L[ℝ] F :=
  (mextDeriv (IB.prod IG) α p).compContinuousLinearMap (c.horizontalPartCLM p)

@[simp] lemma covExtDeriv_apply {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsNormableSpace ℝ F] [T2Space F] {n : ℕ}
    (c : PrincipalConnection IB IG G P)
    (α : ∀ p : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) p [⋀^Fin n]→L[ℝ] F)
    (p : ManifoldTotalSpace G P) (v : Fin (n + 1) → TangentSpace (IB.prod IG) p) :
    c.covExtDeriv α p v = mextDeriv (IB.prod IG) α p (fun i => c.horizontalPart p (v i)) := rfl

/-- The curvature two-form of a principal connection, defined geometrically as the covariant
exterior derivative of the connection one-form. -/
def curvature [PrincipalBundle G P] (c : PrincipalConnection IB IG G P) :
    PrincipalCurvature IB IG G P where
  form := c.covExtDeriv (ofLinear (IB.prod IG) c.form)
  horizontal p X v :=
    (mextDeriv (IB.prod IG) (ofLinear (IB.prod IG) c.form) p).map_coord_zero (0 : Fin 2)
      (by simp [horizontalPart])
  equivariant p g v := by
    have hR : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞ (· <• g) p :=
      (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g)).contMDiffAt
    have hpull : mpullback (IB.prod IG) (IB.prod IG) (· <• g) (ofLinear (IB.prod IG) c.form) =
        fun q => (adjoint IG g⁻¹).compContinuousAlternatingMap
          (ofLinear (IB.prod IG) c.form q) := by
      ext q w; simp [c.equivariant]
    have hnat := mextDeriv_mpullback (r := ∞) (c.mdiffFormAt_form (p <• g)) hR (by simp)
    rw [hpull, mextDeriv_comp_clm (adjoint IG g⁻¹) (c.mdiffFormAt_form p)] at hnat
    rw [covExtDeriv_apply, covExtDeriv_apply,
      show (fun i => c.horizontalPart (p <• g)
          (mfderiv (IB.prod IG) (IB.prod IG) (· <• g) p (v i))) = _ from
        funext fun i => (c.mfderiv_rightTranslation_horizontalPart p g (v i)).symm]
    exact congrArg (· (fun i => c.horizontalPart p (v i))) hnat.symm

lemma curvature_form_apply [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : Fin 2 → TangentSpace (IB.prod IG) p) :
    c.curvature.form p v =
      mextDeriv (IB.prod IG) (ofLinear (IB.prod IG) c.form) p
        (fun i => c.horizontalPart p (v i)) := rfl

/-- The curvature two-form is natural under smooth equivariant bundle maps. -/
lemma curvature_pullback [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (heq : ∀ p (g : G), f (p <• g) = f p <• g) :
    (c.pullback f hf heq).curvature = c.curvature.pullback f hf heq := by
  ext p v
  have hnat := mextDeriv_mpullback (r := ∞) (c.mdiffFormAt_form (f p)) hf.contMDiffAt (by simp)
  rw [curvature_form_apply, PrincipalCurvature.pullback_form_apply, curvature_form_apply,
    show ofLinear (IB.prod IG) (c.pullback f hf heq).form =
      mpullback (IB.prod IG) (IB.prod IG) f (ofLinear (IB.prod IG) c.form) from rfl,
    hnat, mpullback_apply]
  exact congrArg _ (funext fun i => c.mfderiv_equivariant_horizontalPart hf heq p (v i))

/-- The curvature two-form is equivariant under smooth gauge transformations. -/
lemma curvature_smul [IsTopologicalGroup G] [PrincipalBundle G P]
    (f : smoothGaugeTransforms IB IG G P) (c : PrincipalConnection IB IG G P) :
    (f • c).curvature = f • c.curvature :=
  c.curvature_pullback f⁻¹.2 f⁻¹.1.toManifoldMap_op_smul

/-!
## C. Local field strength and gauge covariance
-/

section PullbackCurvature

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The local Yang–Mills field strength obtained by pulling the curvature two-form of a principal
connection back along a map into the total space. -/
def pullbackCurvature [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    (σ : M → ManifoldTotalSpace G P) : FieldStrength IM IG M G :=
  ⟨mpullback IM (IB.prod IG) σ c.curvature.form⟩

@[simp]
lemma pullbackCurvature_form_apply [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    (σ : M → ManifoldTotalSpace G P) (b : M) (v : Fin 2 → TangentSpace IM b) :
    (c.pullbackCurvature σ).form b v =
      c.curvature.form (σ b) (fun i => mfderiv IM (IB.prod IG) σ b (v i)) := rfl

/-- Changing a local section by a smooth group-valued map conjugates the local field strength by
the inverse adjoint action. -/
lemma pullbackCurvature_smul [PrincipalBundle G P] (c : PrincipalConnection IB IG G P)
    {σ : M → ManifoldTotalSpace G P} {u : M → G}
    (hσ : ContMDiff IM (IB.prod IG) ∞ σ) (hu : ContMDiff IM IG ∞ u)
    (b : M) (v : Fin 2 → TangentSpace IM b) :
    (c.pullbackCurvature (fun x => σ x <• u x)).form b v =
      adjoint IG (u b)⁻¹ ((c.pullbackCurvature σ).form b v) := by
  have hd (i : Fin 2) : mfderiv IM (IB.prod IG) (fun x => σ x <• u x) b (v i) =
      mfderiv (IB.prod IG) (IB.prod IG) (· <• u b) (σ b) (mfderiv IM (IB.prod IG) σ b (v i)) +
        fundamentalVectorField IB IG (σ b <• u b)
          (leftMaurerCartan IG (u b) (mfderiv IM IG u b (v i))) := by
    have hσ_at := hσ.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
    have hu_at := hu.contMDiffAt (x := b) |>.mdifferentiableAt (by simp)
    refine (mfderiv_comp_apply b ((PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IG) (n := ∞)
      (P := P)).contMDiffAt (x := (σ b, u b)) |>.mdifferentiableAt (by simp))
      (hσ_at.prodMk hu_at) (v i)).trans ?_
    rw [mfderiv_rightAction_apply IB IG, mfderiv_prodMk hσ_at hu_at]; rfl
  rw [pullbackCurvature_form_apply, pullbackCurvature_form_apply,
    ← c.curvature.equivariant (σ b) (u b), curvature_form_apply, curvature_form_apply]
  congr 1; funext i; rw [hd i, ← horizontalPartCLM_apply, map_add]; simp [horizontalPart]

/-- Acting on a principal connection by a smooth gauge transformation conjugates its local field
strength by the adjoint action of the gauge transformation's equivariant map. -/
lemma pullbackCurvature_smul_gauge [IsTopologicalGroup G] [PrincipalBundle G P]
    (f : smoothGaugeTransforms IB IG G P) (c : PrincipalConnection IB IG G P)
    {σ : M → ManifoldTotalSpace G P} (hσ : ContMDiff IM (IB.prod IG) ∞ σ)
    (b : M) (v : Fin 2 → TangentSpace IM b) :
    ((f • c).pullbackCurvature σ).form b v =
      adjoint IG (f.1.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm (σ b)))
        ((c.pullbackCurvature σ).form b v) := by
  let U : M → G := fun x => f.1.toEquivariantMap ((ManifoldTotalSpace.homeomorph G P).symm (σ x))
  have hcomp_eq : f⁻¹.1.toManifoldMap ∘ σ = fun x => σ x <• (U x)⁻¹ := funext fun x =>
    (ManifoldTotalSpace.homeomorph G P).symm.injective (by
      simp only [Function.comp_apply, GaugeTransform.toManifoldMap, Homeomorph.symm_apply_apply,
        ManifoldTotalSpace.homeomorph_symm_smul, Subgroup.coe_inv]; exact f.1.inv_apply _)
  have hnat : ((f • c).pullbackCurvature σ).form b v =
      (c.pullbackCurvature (f⁻¹.1.toManifoldMap ∘ σ)).form b v := by
    rw [pullbackCurvature_form_apply, curvature_smul, PrincipalCurvature.smul_form_apply,
      pullbackCurvature_form_apply]
    exact congrArg _ (funext fun i => (mfderiv_comp_apply b
      (f⁻¹.2.mdifferentiable (by simp) (σ b)) (hσ.mdifferentiable (by simp) b) (v i)).symm)
  rw [hnat, hcomp_eq, c.pullbackCurvature_smul (u := fun x => (U x)⁻¹) hσ
    ((GaugeTransform.contMDiff_toEquivariantMap (IB := IB) (IG := IG) f.2).comp hσ).inv, inv_inv]

end PullbackCurvature

/-!
## D. Flatness and horizontal vector fields
-/

/-- The canonical trivial connection on a trivial principal bundle is flat. -/
@[simp]
lemma curvature_trivial : (PrincipalConnection.trivial IB IG G B).curvature = 0 := by
  ext p v
  rw [curvature_form_apply, PrincipalCurvature.zero_form]
  let pr2 : ManifoldTotalSpace G (Bundle.Trivial B G) → G :=
    fun q => ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm q).2
  have hform : ofLinear (IB.prod IG) (PrincipalConnection.trivial IB IG G B).form =
      mpullback (IB.prod IG) IG pr2 (ofLinear IG (leftMaurerCartan IG (G := G))) := by
    ext q w; rfl
  have hnat := mextDeriv_mpullback (r := ∞) (mdiffFormAt_leftMaurerCartan IG (pr2 p))
    (contMDiff_trivialSnd IB IG G B).contMDiffAt (by simp)
  rw [hform, hnat, mpullback_apply]
  have h0 : (fun i : Fin 2 => mfderiv (IB.prod IG) IG pr2 p
      ((PrincipalConnection.trivial IB IG G B).horizontalPart p (v i))) 0 = 0 :=
    leftMaurerCartan_injective IG (pr2 p)
      (((PrincipalConnection.trivial IB IG G B).form_horizontalPart p (v 0)).trans
        (map_zero _).symm)
  exact (mextDeriv IG (ofLinear IG (leftMaurerCartan IG (G := G))) (pr2 p)).map_coord_zero
    (0 : Fin 2) h0

/-- On horizontal differentiable vector fields, the curvature equals minus the connection form
evaluated on their Lie bracket. -/
lemma curvature_apply_horizontal_vectorField [PrincipalBundle G P]
    (c : PrincipalConnection IB IG G P) {p : ManifoldTotalSpace G P}
    {V W : ∀ q : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) q}
    (hV : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent (T% V) p)
    (hW : MDifferentiableAt (IB.prod IG) (IB.prod IG).tangent (T% W) p)
    (hVhor : ∀ q, c.form q (V q) = 0) (hWhor : ∀ q, c.form q (W q) = 0) :
    c.curvature.form p ![V p, W p] = -c.form p (VectorField.mlieBracket (IB.prod IG) V W p) := by
  rw [curvature_form_apply, show (fun i : Fin 2 => c.horizontalPart p (![V p, W p] i)) = ![V p, W p]
    by funext i; fin_cases i <;> simp [horizontalPart, hVhor p, hWhor p]]
  exact mextDeriv_ofLinear_apply_vectorField_of_const (c.mdiffFormAt_form p) hV hW hVhor hWhor

/-!
## E. Cartan's structure equation

### E.1. Infinitesimal equivariance
-/

section CartanStructureEquation

/-- Evaluating the exterior derivative of a connection form on a tangent vector and a fundamental
vertical vector field yields minus the Lie bracket of the connection value and the generator. -/
lemma mextDeriv_form_fundamentalVectorField [PrincipalBundle G P]
    (c : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) p) (X : GroupLieAlgebra IG G) :
    mextDeriv (IB.prod IG) (ofLinear (IB.prod IG) c.form) p
        ![v, fundamentalVectorField IB IG p X] = -⁅c.form p v, X⁆ := by
  let ρ := fun z : ManifoldTotalSpace G P × G => z.1 <• z.2
  let α : ∀ z : ManifoldTotalSpace G P × G,
      TangentSpace ((IB.prod IG).prod IG) z →L[ℝ] GroupLieAlgebra IG G :=
    fun z => (c.form (ρ z)).comp (mfderiv ((IB.prod IG).prod IG) (IB.prod IG) ρ z)
  have hρ : ContMDiffAt ((IB.prod IG).prod IG) (IB.prod IG) ∞ ρ (p, 1) :=
    PrincipalBundle.contMDiff_op_smul.contMDiffAt
  have hω := c.mdiffFormAt_form (ρ (p, 1))
  have hα : MDiffFormAt ((IB.prod IG).prod IG)
      (ofLinear ((IB.prod IG).prod IG) α) (p, 1) := hω.mpullback hρ (by simp)
  have hnat := congrArg (· ![(v, 0), (0, X)]) (mextDeriv_mpullback hω hρ (by simp))
  have hsmul (q : ManifoldTotalSpace G P) (g : G) (u : TangentSpace (IB.prod IG) q)
      (w : TangentSpace IG g) : α (q, g) (u, w) =
        adjoint IG g⁻¹ (c.form q u) + leftMaurerCartan IG g w := by
    have h := c.pullbackPotential_smul (σ := Prod.fst) (u := Prod.snd)
      (IM := (IB.prod IG).prod IG) contMDiff_fst contMDiff_snd (q, g) (u, w)
    simp only [pullbackPotential, mfderiv_fst, mfderiv_snd] at h
    exact h
  have hprod := mextDeriv_ofLinear_prod_base_vertical (α := α) v X
    (β₂ := leftMaurerCartan IG)
    (fun q g w => (hsmul q g 0 w).trans (by rw [map_zero, map_zero, zero_add]))
    (fun g => (hsmul p g v 0).trans (by rw [map_zero, add_zero]))
    (mdiffFormAt_ofFun_adjoint_inv IG 1 (c.form p v)) hα
  have h := hprod.symm.trans hnat
  rw [mextDeriv_adjoint_inv, neg_neg, inv_one, adjoint_one IG (n := ∞) (by simp),
    ContinuousLinearMap.id_apply, leftMaurerCartan_one_apply, mpullback_apply,
    lie_swap IG X (c.form p v)] at h
  have hp : ρ (p, 1) = p := by simp [ρ]
  refine Eq.symm (h.trans (Eq.trans ?_ (congrArg (fun q => mextDeriv (IB.prod IG)
    (ofLinear (IB.prod IG) c.form) q ![v, fundamentalVectorField IB IG p X]) hp)))
  apply congrArg (mextDeriv (IB.prod IG) (ofLinear (IB.prod IG) c.form) (ρ (p, 1)))
  funext i; fin_cases i
  · exact (mfderiv_rightAction_one IB IG p v 0).trans
      ((congrArg (v + ·) (map_zero (fundamentalVectorField IB IG p))).trans (add_zero v))
  · exact (mfderiv_rightAction_one IB IG p 0 X).trans (zero_add _)

/-!
### E.2. Cartan's equation and the local formula
-/

/-- Cartan's structure equation expresses the curvature two-form as the exterior derivative of the
connection form plus the Lie bracket of its values. -/
lemma curvature_eq_mextDeriv_add_bracket [PrincipalBundle G P]
    (c : PrincipalConnection IB IG G P) (p : ManifoldTotalSpace G P)
    (v w : TangentSpace (IB.prod IG) p) :
    c.curvature.form p ![v, w] =
      mextDeriv (IB.prod IG) (ofLinear (IB.prod IG) c.form) p ![v, w] +
        ⁅c.form p v, c.form p w⁆ := by
  let dω := mextDeriv (IB.prod IG) (ofLinear (IB.prod IG) c.form) p
  have hswap (a b : TangentSpace (IB.prod IG) p) : dω ![a, b] = -dω ![b, a] := by
    simpa using dω.map_swap ![b, a] zero_ne_one
  have hleft (u t : TangentSpace (IB.prod IG) p) :
      dω ![c.horizontalPart p u, t] = dω ![u, t] - ⁅c.form p t, c.form p u⁆ := by
    rw [horizontalPart, ContinuousAlternatingMap.map_vecCons_sub,
      hswap (fundamentalVectorField IB IG p _) t,
      c.mextDeriv_form_fundamentalVectorField, neg_neg]
  have hvec : (fun i => c.horizontalPart p (![v, w] i)) =
      ![c.horizontalPart p v, c.horizontalPart p w] :=
    (FinVec.map_eq (c.horizontalPart p) ![v, w]).symm
  rw [curvature_form_apply, hvec, hleft, c.form_horizontalPart,
    zero_lie_eq_zero IG, sub_zero, hswap v (c.horizontalPart p w), hleft, hswap w v]
  abel

/-- The local Yang–Mills field strength along a smooth map equals the exterior derivative of the
pullback gauge potential plus the Lie bracket of its values. -/
lemma pullbackCurvature_eq_mextDeriv_add_bracket [PrincipalBundle G P]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (c : PrincipalConnection IB IG G P) {σ : M → ManifoldTotalSpace G P}
    (hσ : ContMDiff IM (IB.prod IG) ∞ σ) (b : M) (v w : TangentSpace IM b) :
    (c.pullbackCurvature σ).form b ![v, w] =
      mextDeriv IM (ofLinear IM (c.pullbackPotential σ)) b ![v, w] +
        ⁅c.pullbackPotential σ b v, c.pullbackPotential σ b w⁆ := by
  have hnat := mextDeriv_mpullback (r := ∞) (c.mdiffFormAt_form (σ b)) hσ.contMDiffAt (by simp)
  have hvec : (fun i => mfderiv IM (IB.prod IG) σ b (![v, w] i)) =
      ![mfderiv IM (IB.prod IG) σ b v, mfderiv IM (IB.prod IG) σ b w] :=
    (FinVec.map_eq (mfderiv IM (IB.prod IG) σ b) ![v, w]).symm
  rw [pullbackCurvature_form_apply, hvec, c.curvature_eq_mextDeriv_add_bracket]
  have hmv := congrArg (· ![v, w]) hnat
  rw [mpullback_apply, hvec] at hmv
  rw [← hmv]; rfl

end CartanStructureEquation

end PrincipalConnection

end GaugeTheory
