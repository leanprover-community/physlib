/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Metrics.Basic
public import Physlib.Relativity.Tensors.RealTensor.Units.Basic
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibAlpha.Mathematics.Calculus.MatrixDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!

# Coordinate metric fields

Spacetime coordinate metric fields `g : SpaceTime d → ℝT[d, .down, .down]` and inverse metric
fields `ginv : SpaceTime d → ℝT[d, .up, .up]`, together with regularity, symmetry, and
contraction identities in tensor index notation.

## i. Overview

A `CoordinateMetric d` packages a covariant metric tensor field
`g : SpaceTime d → ℝT[d, .down, .down]`, a contravariant inverse metric tensor field
`ginv : SpaceTime d → ℝT[d, .up, .up]`, and a regular coordinate patch `domain : Set (SpaceTime d)`
on which `g` and `ginv` contract to the real Lorentz unit tensors (`δ_μ^ν` and `δ^μ_ν`). Storing
`ginv` explicitly allows closed-form inverse metrics (such as diagonal or constant metrics,
including flat Minkowski spacetime `η' d` and `η d`) to be supplied directly, while on `domain`
the component matrix of `ginv` agrees with `(gMatrix x)⁻¹`, inherits symmetry
`{C.ginv x | μ ν = C.ginv x | ν μ}ᵀ`, and inherits componentwise differentiability from `g`.

## ii. Key results

- `CoordinateMetric` : spacetime metric and inverse metric tensor fields on `SpaceTime d` with
  symmetry and mutual inverse contractions in tensor index notation.
- `CoordinateMetric.gComp`, `CoordinateMetric.ginvComp` : standard-basis components `g_{μν}(x)`
  and `g^{μν}(x)` indexed by `Fin 1 ⊕ Fin d`.
- `CoordinateMetric.ofInvLeft` : constructor deriving the right-inverse contraction from the
  left-inverse contraction.
- `CoordinateMetric.const`, `CoordinateMetric.minkowski` : constant metric fields and the
  `(1 + d)`-dimensional Minkowski spacetime metric built from `η' d` and `η d`.
- `CoordinateMetric.ginv_symm`, `CoordinateMetric.ginvComp_symm` : symmetry of the inverse metric
  on `domain` in index notation and component form.
- `CoordinateMetric.ginvComp_differentiableAt` : differentiability of inverse metric components at
  interior points of `domain`.
- `CoordinateMetric.sum_g_mul_ginv`, `CoordinateMetric.sum_ginv_mul_g` : Kronecker-delta
  contraction identities on `domain`.

## iii. Table of contents

- A. Coordinate metric structure
  - A.1. Component accessors and matrix bridge
  - A.2. Constructors and Minkowski specialization
  - A.3. Inverse metric symmetry, differentiability, and contractions

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2 & Ch. 3. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Metric Tensors. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2, The Metric Again
  (https://arxiv.org/pdf/gr-qc/9712019#page=54). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. Coordinate metric structure

A coordinate metric carries covariant tensor components `g_{μν}(x) : ℝT[d, .down, .down]`,
contravariant inverse tensor components `g^{μν}(x) : ℝT[d, .up, .up]`, symmetry of `g`, and the
regular coordinate patch `domain : Set (SpaceTime d)` on which `g` and `ginv` contract to the
real Lorentz unit tensors.

-/

/-- A metric tensor field `g : SpaceTime d → ℝT[d, .down, .down]` and its inverse
`ginv : SpaceTime d → ℝT[d, .up, .up]` on `SpaceTime d` that are symmetric and mutual tensor
inverses on the nondegenerate coordinate patch `domain`. -/
structure CoordinateMetric (d : ℕ := 3) where
  /-- Covariant metric tensor field `g_{μν}(x)` on `SpaceTime d`. -/
  g : SpaceTime d → ℝT[d, .down, .down]
  /-- Contravariant inverse metric tensor field `g^{μν}(x)` on `SpaceTime d`. -/
  ginv : SpaceTime d → ℝT[d, .up, .up]
  /-- Coordinate domain where the metric is nondegenerate and invertible. -/
  domain : Set (SpaceTime d)
  /-- Symmetry of the covariant metric tensor: `{g x | μ ν = g x | ν μ}ᵀ`. -/
  symm : ∀ x, {g x | μ ν = g x | ν μ}ᵀ
  /-- Left inverse contraction `g_{μρ} g^{ρν} = δ_μ^ν` on `domain`. -/
  inv_left : ∀ x ∈ domain,
    permT id (IsReindexing.auto) {g x | μ ρ ⊗ ginv x | ρ ν}ᵀ =
      unitTensor (S := realLorentzTensor d) .up
  /-- Right inverse contraction `g^{μρ} g_{ρν} = δ^μ_ν` on `domain`. -/
  inv_right : ∀ x ∈ domain,
    permT id (IsReindexing.auto) {ginv x | μ ρ ⊗ g x | ρ ν}ᵀ =
      unitTensor (S := realLorentzTensor d) .down

namespace CoordinateMetric

/-!

### A.1. Component accessors and matrix bridge

Evaluating `g x` and `ginv x` in the standard basis of `realLorentzTensor d` yields component
functions `gComp` and `ginvComp` and `(Fin 1 ⊕ Fin d)`-indexed matrices `gMatrix` and `ginvMatrix`.

-/

/-- Standard-basis covariant metric component `g_{μν}(x)`. -/
noncomputable def gComp {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr (C.g x) ![μ, ν]

/-- Standard-basis contravariant inverse metric component `g^{μν}(x)`. -/
noncomputable def ginvComp {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  (Tensor.basis _).repr (C.ginv x) ![μ, ν]

/-- Standard-basis evaluation of `C.g x` matches `C.gComp x`. -/
lemma g_basis_repr_apply {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down]) :
    (Tensor.basis _).repr (C.g x) b = C.gComp x (b 0) (b 1) := by
  have hb : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
  simpa [gComp] using congrArg ((Tensor.basis _).repr (C.g x)) hb

/-- Standard-basis evaluation of `C.ginv x` matches `C.ginvComp x`. -/
lemma ginv_basis_repr_apply {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.up, .up]) :
    (Tensor.basis _).repr (C.ginv x) b = C.ginvComp x (b 0) (b 1) := by
  have hb : b = ![b 0, b 1] := by ext i; fin_cases i <;> rfl
  simpa [ginvComp] using congrArg ((Tensor.basis _).repr (C.ginv x)) hb

/-- Matrix of covariant metric components `g_{μν}(x)`. -/
noncomputable def gMatrix {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.of (C.gComp x)

/-- Matrix of contravariant inverse metric components `g^{μν}(x)`. -/
noncomputable def ginvMatrix {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.of (C.ginvComp x)

private lemma inv_perm_eq {n : ℕ} {c₁ c₂ : Fin n → Color} (f g : Fin n → Fin n)
    (hinj : ∀ a b : Fin n, f a = f b → a = b)
    (hfg : ∀ i : Fin n, f (g i) = i) {hf : IsReindexing c₁ c₂ f} (i : Fin n) :
    IsReindexing.inv f hf i = g i :=
  hinj _ _ (by rw [IsReindexing.inv_apply_apply f hf, hfg])

/-- Symmetry of covariant metric components: `g_{μν}(x) = g_{νμ}(x)`. -/
lemma gComp_symm {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    C.gComp x μ ν = C.gComp x ν μ := by
  have h := congrArg (fun t : ℝT[d, .down, .down] => (Tensor.basis _).repr t ![μ, ν]) (C.symm x)
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    inv_perm_eq ![1, 0] ![1, 0] (by decide) (by decide)] at h
  have hp : (fun i : Fin 2 => ![μ, ν] (![1, 0] i)) = ![ν, μ] := by
    ext i; fin_cases i <;> rfl
  simpa [gComp, hp] using h

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise expansion of the left contraction `g_{μρ} g^{ρν}`. -/
lemma contr_g_ginv_basis_repr {d : ℕ} (G : ℝT[d, .down, .down]) (Ginv : ℝT[d, .up, .up])
    {h : IsReindexing (Fin.append ![Color.down, Color.down] ![Color.up, Color.up] ∘
      Fin.succSuccAbove 1 2) ![(realLorentzTensor d).τ Color.up, Color.up] id}
    (b : ComponentIdx (S := realLorentzTensor d) ![(realLorentzTensor d).τ Color.up, Color.up]) :
    (Tensor.basis _).repr (permT id h {G | μ ρ ⊗ Ginv | ρ ν}ᵀ) b =
      ∑ ρ : Fin 1 ⊕ Fin d,
        (Tensor.basis _).repr G ![b 0, ρ] * (Tensor.basis _).repr Ginv ![ρ, b 1] := by
  simp only [permT_basis_repr_symm_apply, contrT_basis_repr_apply_eq_fin,
    prodT_basis_repr_apply, basisIdxCongr_const, Equiv.refl_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1
  · congr 1; ext i; fin_cases i <;> rfl
  · congr 1; ext i; fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise expansion of the right contraction `g^{μρ} g_{ρν}`. -/
lemma contr_ginv_g_basis_repr {d : ℕ} (G : ℝT[d, .down, .down]) (Ginv : ℝT[d, .up, .up])
    {h : IsReindexing (Fin.append ![Color.up, Color.up] ![Color.down, Color.down] ∘
      Fin.succSuccAbove 1 2) ![(realLorentzTensor d).τ Color.down, Color.down] id}
    (b : ComponentIdx (S := realLorentzTensor d)
      ![(realLorentzTensor d).τ Color.down, Color.down]) :
    (Tensor.basis _).repr (permT id h {Ginv | μ ρ ⊗ G | ρ ν}ᵀ) b =
      ∑ ρ : Fin 1 ⊕ Fin d,
        (Tensor.basis _).repr Ginv ![b 0, ρ] * (Tensor.basis _).repr G ![ρ, b 1] := by
  simp only [permT_basis_repr_symm_apply, contrT_basis_repr_apply_eq_fin,
    prodT_basis_repr_apply, basisIdxCongr_const, Equiv.refl_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1
  · congr 1; ext i; fin_cases i <;> rfl
  · congr 1; ext i; fin_cases i <;> rfl

/-!

### A.2. Constructors and Minkowski specialization

A coordinate metric may be built from a single left-inverse contraction `g_{μρ} g^{ρν} = δ_μ^ν`,
from a constant symmetric inverse pair everywhere on `SpaceTime d`, or specialized directly to the
`(1 + d)`-dimensional Minkowski spacetime metric `η' d` and `η d`.

-/

set_option backward.isDefEq.respectTransparency false in
/-- Construct a coordinate metric from the covariant metric, its inverse, symmetry, and the
left-inverse contraction `g_{μρ} g^{ρν} = δ_μ^ν` on `domain`, which also determines the
right-inverse contraction `g^{μρ} g_{ρν} = δ^μ_ν`. -/
noncomputable def ofInvLeft {d : ℕ}
    (g : SpaceTime d → ℝT[d, .down, .down])
    (ginv : SpaceTime d → ℝT[d, .up, .up])
    (domain : Set (SpaceTime d))
    (symm : ∀ x, {g x | μ ν = g x | ν μ}ᵀ)
    (inv_left : ∀ x ∈ domain,
      permT id (IsReindexing.auto) {g x | μ ρ ⊗ ginv x | ρ ν}ᵀ =
        unitTensor (S := realLorentzTensor d) .up) : CoordinateMetric d where
  g := g
  ginv := ginv
  domain := domain
  symm := symm
  inv_left := inv_left
  inv_right := fun x hx => by
    let G : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
      Matrix.of fun i j => (Tensor.basis _).repr (g x) ![i, j]
    let Ginv : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
      Matrix.of fun i j => (Tensor.basis _).repr (ginv x) ![i, j]
    have hmul : G * Ginv = 1 := by
      ext i j
      have h := congrArg (fun t : (realLorentzTensor d).Tensor
          ![(realLorentzTensor d).τ Color.up, Color.up] =>
        (Tensor.basis _).repr t ![i, j]) (inv_left x hx)
      rw [contr_g_ginv_basis_repr, realLorentzTensor.unitTensor_repr_apply] at h
      simpa [G, Ginv, Matrix.mul_apply, Matrix.one_apply] using h
    have hmul' : Ginv * G = 1 := mul_eq_one_comm.2 hmul
    apply (Tensor.basis _).repr.injective
    ext b
    rw [contr_ginv_g_basis_repr, realLorentzTensor.unitTensor_repr_apply]
    simpa [G, Ginv, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hmul' (b 0)) (b 1)

/-- Constant symmetric invertible metric field defined everywhere on `SpaceTime d`. -/
noncomputable def const {d : ℕ} (G : ℝT[d, .down, .down]) (Ginv : ℝT[d, .up, .up])
    (hsymm : {G | μ ν = G | ν μ}ᵀ)
    (hinv : permT id (IsReindexing.auto) {G | μ ρ ⊗ Ginv | ρ ν}ᵀ =
      unitTensor (S := realLorentzTensor d) .up) : CoordinateMetric d :=
  ofInvLeft (fun _ => G) (fun _ => Ginv) Set.univ (fun _ => hsymm) (fun _ _ => hinv)

set_option backward.isDefEq.respectTransparency false in
/-- The `(1 + d)`-dimensional flat Minkowski spacetime metric field built directly from
`realLorentzTensor.coMetric d` (`η' d`) and `realLorentzTensor.contrMetric d` (`η d`) on
`SpaceTime d` with global regular domain `Set.univ`. -/
noncomputable def minkowski (d : ℕ := 3) : CoordinateMetric d :=
  const (η' d) (η d)
    (by
      apply (Tensor.basis _).repr.injective
      ext b
      simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
        realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix]
      rw [← Matrix.transpose_apply minkowskiMatrix (b 1) (b 0), minkowskiMatrix.eq_transpose]
      rfl)
    (by
      apply (Tensor.basis _).repr.injective
      ext b
      rw [contr_g_ginv_basis_repr, realLorentzTensor.unitTensor_repr_apply]
      simp only [realLorentzTensor.coMetric_repr_apply_eq_minkowskiMatrix,
        realLorentzTensor.contrMetric_repr_apply_eq_minkowskiMatrix]
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (minkowskiMatrix.sq (d := d)) (b 0)) (b 1))

/-!

### A.3. Inverse metric symmetry, differentiability, and contractions

On the regular domain of a coordinate metric, `ginvMatrix` agrees with `(gMatrix x)⁻¹`, `ginv` is
symmetric in tensor index notation, inherits componentwise differentiability from `g` at interior
points, and satisfies the Kronecker-delta contraction identities.

-/

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise metric-inverse contraction on the regular domain:
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_g_mul_ginv {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain)
    (μ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, C.gComp x μ ρ * C.ginvComp x ρ ν) = if μ = ν then 1 else 0 := by
  have h := congrArg (fun t : (realLorentzTensor d).Tensor
      ![(realLorentzTensor d).τ Color.up, Color.up] =>
    (Tensor.basis _).repr t ![μ, ν]) (C.inv_left x hx)
  rw [contr_g_ginv_basis_repr, realLorentzTensor.unitTensor_repr_apply] at h
  simpa [gComp, ginvComp] using h

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise inverse-metric contraction on the regular domain:
`∑ ρ, g^{μρ} g_{ρν} = δ^μ_ν`. -/
lemma sum_ginv_mul_g {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain)
    (μ ν : Fin 1 ⊕ Fin d) :
    (∑ ρ : Fin 1 ⊕ Fin d, C.ginvComp x μ ρ * C.gComp x ρ ν) = if μ = ν then 1 else 0 := by
  have h := congrArg (fun t : (realLorentzTensor d).Tensor
      ![(realLorentzTensor d).τ Color.down, Color.down] =>
    (Tensor.basis _).repr t ![μ, ν]) (C.inv_right x hx)
  rw [contr_ginv_g_basis_repr, realLorentzTensor.unitTensor_repr_apply] at h
  simpa [gComp, ginvComp] using h

/-- Matrix product `gMatrix x * ginvMatrix x = 1` on the regular domain. -/
lemma gMatrix_mul_ginvMatrix {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) : C.gMatrix x * C.ginvMatrix x = 1 := by
  ext μ ν
  simpa [gMatrix, ginvMatrix, Matrix.mul_apply, Matrix.one_apply] using C.sum_g_mul_ginv hx μ ν

/-- On the regular domain, the inverse metric matrix equals `(gMatrix x)⁻¹`. -/
lemma ginvMatrix_eq_inv {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain) :
    C.ginvMatrix x = (C.gMatrix x)⁻¹ :=
  (Matrix.inv_eq_right_inv (C.gMatrix_mul_ginvMatrix hx)).symm

/-- On the regular domain of a symmetric coordinate metric, the inverse metric components are also
symmetric: `g^{μν}(x) = g^{νμ}(x)`. -/
lemma ginvComp_symm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain)
    (μ ν : Fin 1 ⊕ Fin d) : C.ginvComp x μ ν = C.ginvComp x ν μ := by
  have ht : Matrix.transpose (C.gMatrix x) = C.gMatrix x := by
    ext a b
    exact C.gComp_symm x b a
  have htrans : Matrix.transpose (C.ginvMatrix x) * C.gMatrix x = 1 := by
    have h := congrArg Matrix.transpose (C.gMatrix_mul_ginvMatrix hx)
    rwa [Matrix.transpose_mul, Matrix.transpose_one, ht] at h
  have hsq : Matrix.transpose (C.ginvMatrix x) = C.ginvMatrix x := by
    calc Matrix.transpose (C.ginvMatrix x)
        = Matrix.transpose (C.ginvMatrix x) * (C.gMatrix x * C.ginvMatrix x) := by
          rw [C.gMatrix_mul_ginvMatrix hx, Matrix.mul_one]
      _ = (Matrix.transpose (C.ginvMatrix x) * C.gMatrix x) * C.ginvMatrix x := by
          rw [Matrix.mul_assoc]
      _ = C.ginvMatrix x := by rw [htrans, Matrix.one_mul]
  exact congrFun (congrFun hsq ν) μ

/-- On the regular domain of a symmetric coordinate metric, the inverse metric tensor is symmetric
in tensor index notation: `{C.ginv x | μ ν = C.ginv x | ν μ}ᵀ`. -/
lemma ginv_symm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d} (hx : x ∈ C.domain) :
    {C.ginv x | μ ν = C.ginv x | ν μ}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply]
  rw [C.ginv_basis_repr_apply, C.ginv_basis_repr_apply]
  exact C.ginvComp_symm hx (b 0) (b 1)

/-- For a coordinate metric whose components are differentiable at an interior point of its regular
domain, the inverse metric components are also differentiable at that point. -/
lemma ginvComp_differentiableAt {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgD : ∀ a b, DifferentiableAt ℝ (fun y => C.gComp y a b) x)
    (a b : Fin 1 ⊕ Fin d) :
    DifferentiableAt ℝ (fun y => C.ginvComp y a b) x := by
  have hdet_ne : (C.gMatrix x).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (C.gMatrix_mul_ginvMatrix (mem_of_mem_nhds hdom))).ne_zero
  have heq : (fun y => C.ginvComp y a b) =ᶠ[nhds x] fun y => (C.gMatrix y)⁻¹ a b :=
    Filter.Eventually.mono hdom fun y hy => congrFun (congrFun (C.ginvMatrix_eq_inv hy) a) b
  exact DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.matrix_inv hgD hdet_ne a b) heq

end CoordinateMetric

end GeneralRelativity
