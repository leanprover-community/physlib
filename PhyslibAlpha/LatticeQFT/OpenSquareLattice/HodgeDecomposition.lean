/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PhyslibAlpha.LatticeQFT.OpenSquareLattice.SpanningTree
/-!

# Discrete orthogonal Hodge decomposition on an open square lattice

Plaquette Laplacian, plaquette Green matrix, discrete orthogonal Hodge decomposition of real link
gauge fields, Pythagorean decomposition of the Gaussian link action, and spanning-tree phase
telescoping on an open square lattice.

## i. Overview

On a finite open square lattice `L : OpenSquareLattice`, every real link gauge field
`α : L.Link → ℝ` splits uniquely and orthogonally into an exact longitudinal gradient and a
co-exact transverse flux field:

`α = L.reducedSiteGradient lam + L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)`,

where `lam : L.ReducedSite → ℝ` vanishes at `L.baseSite`, `f = L.plaquetteCurl α` is the unwrapped
plaquette magnetic flux, `L.plaquetteCurlAdjoint` is the Euclidean adjoint of `L.plaquetteCurl`,
and `L.plaquetteGreen = L.plaquetteLaplacian⁻¹` is the inverse of the positive-definite plaquette
Laplacian `L.plaquetteLaplacian = L.plaquetteCurlMatrix * L.plaquetteCurlMatrixᵀ`.

This linear equivalence `L.hodgeEquiv` has three immediate consequences for two-dimensional U(1)
lattice gauge theory:

1. Exact Pythagorean factorization of the quadratic link action:
   `L.hodgeEquiv (lam, f) ⬝ᵥ L.hodgeEquiv (lam, f) = L.reducedSiteGradient lam ⬝ᵥ`
   `L.reducedSiteGradient lam + f ⬝ᵥ (L.plaquetteGreen *ᵥ f)`.
2. Exact divergence-free property of the transverse flux component:
   `L.linkDivergence (L.plaquetteCurlAdjoint f) s = 0` at every site `s`, and every U(1) plaquette
   Wilson loop `L.plaquetteWilsonLoop (L.hodgeEquiv (lam, f)) p = u1Exp (f p)` is independent of
   the longitudinal mode `lam`.
3. Additive spanning-tree phase telescoping:
   `L.treePhase (L.hodgeEquiv (lam, f)) = L.extendZero lam +`
   `L.treePhase (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f))`, separating the longitudinal
   endpoint factor from the flux-determined tree phase.

## ii. Key results

- `OpenSquareLattice.plaquetteCurlMatrix`, `OpenSquareLattice.plaquetteCurlAdjoint` : matrix of
  `L.plaquetteCurl` and its Euclidean adjoint.
- `OpenSquareLattice.dotProduct_siteGradient_plaquetteCurlAdjoint`,
  `OpenSquareLattice.linkDivergence_plaquetteCurlAdjoint` : orthogonality of exact gradients and
  co-exact link fields, and vanishing site divergence of co-exact link fields.
- `OpenSquareLattice.plaquetteLaplacian`, `OpenSquareLattice.plaquetteLaplacian_posDef` : the
  plaquette Laplacian and its symmetric positive-definiteness on the open square lattice.
- `OpenSquareLattice.plaquetteGreen`, `OpenSquareLattice.plaquetteGreen_posDef` : the symmetric
  positive-definite plaquette Green matrix `L.plaquetteLaplacian⁻¹`.
- `OpenSquareLattice.hodgeEquiv` : discrete orthogonal Hodge linear equivalence
  `(L.ReducedSite → ℝ) × (L.Plaquette → ℝ) ≃ₗ[ℝ] (L.Link → ℝ)`.
- `OpenSquareLattice.hodgeEquiv_dotProduct_self` : Pythagorean decomposition of the quadratic link
  action into longitudinal and plaquette-flux quadratic forms.
- `OpenSquareLattice.treePhase_hodgeEquiv` : additive telescoping of the comb spanning-tree phase
  under the Hodge decomposition.
- `OpenSquareLattice.plaquetteWilsonLoop_hodgeEquiv` : independence of U(1) plaquette Wilson loops
  from the longitudinal potential `lam`.
- `OpenSquareLattice.hodgeMatrix`, `OpenSquareLattice.hodgeMatrix_det_ne_zero` : coordinate Hodge
  transformation matrix on `L.Link → ℝ` and proof that its Jacobian determinant is nonzero.

## iii. Table of contents

- A. Plaquette curl matrix, adjoint, and exact/co-exact orthogonality
- B. Plaquette Laplacian and plaquette Green matrix
- C. Discrete orthogonal Hodge decomposition and gauge consequences

## iv. References

* L.-H. Lim, *Hodge Laplacians on Graphs*, SIAM Review 62(3) (2020), 685–715, Section 3.4,
  https://arxiv.org/pdf/1507.05379. [ref: lim_2020_hodge_laplacians]
* V. Sushch, *2D Discrete Hodge–Dirac Operator on the Torus*, Symmetry 14(8) (2022), 1556,
  Chapter 3, https://arxiv.org/pdf/2202.03923. [ref: sushch_2022_discrete_hodge]
-/

@[expose] public section

namespace LatticeQFT.OpenSquareLattice

noncomputable section

open scoped BigOperators Matrix

variable (L : OpenSquareLattice)

/-!

## A. Plaquette curl matrix, adjoint, and exact/co-exact orthogonality

The plaquette curl `L.plaquetteCurl` has coordinate matrix `L.plaquetteCurlMatrix` and Euclidean
adjoint `L.plaquetteCurlAdjoint`. Exact site gradients are orthogonal to co-exact link fields, and
co-exact link fields have zero discrete divergence at every site.

-/

/-- Coordinate matrix of the plaquette curl `L.plaquetteCurl` in the standard link and plaquette
bases. -/
def plaquetteCurlMatrix : Matrix L.Plaquette L.Link ℝ :=
  LinearMap.toMatrix' L.plaquetteCurl

/-- Euclidean adjoint of `L.plaquetteCurl`, mapping plaquette flux fields to co-exact link
fields. -/
def plaquetteCurlAdjoint : (L.Plaquette → ℝ) →ₗ[ℝ] (L.Link → ℝ) :=
  Matrix.mulVecLin L.plaquetteCurlMatrixᵀ

lemma plaquetteCurlMatrix_mulVec (α : L.Link → ℝ) :
    L.plaquetteCurlMatrix *ᵥ α = L.plaquetteCurl α := by
  simp [plaquetteCurlMatrix]

lemma plaquetteCurlAdjoint_apply (f : L.Plaquette → ℝ) :
    L.plaquetteCurlAdjoint f = L.plaquetteCurlMatrixᵀ *ᵥ f := rfl

/-- Adjointness of `L.plaquetteCurl` and `L.plaquetteCurlAdjoint` with respect to the Euclidean
dot products on plaquettes and links. -/
lemma dotProduct_plaquetteCurl_eq_dotProduct_plaquetteCurlAdjoint
    (α : L.Link → ℝ) (f : L.Plaquette → ℝ) :
    L.plaquetteCurl α ⬝ᵥ f = α ⬝ᵥ L.plaquetteCurlAdjoint f := by
  rw [← L.plaquetteCurlMatrix_mulVec, plaquetteCurlAdjoint_apply, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

/-- Exact site gradients and co-exact link fields are orthogonal on the open square lattice. -/
lemma dotProduct_siteGradient_plaquetteCurlAdjoint
    (lam : L.Site → ℝ) (f : L.Plaquette → ℝ) :
    L.siteGradient lam ⬝ᵥ L.plaquetteCurlAdjoint f = 0 := by
  rw [← L.dotProduct_plaquetteCurl_eq_dotProduct_plaquetteCurlAdjoint,
    L.plaquetteCurl_siteGradient, zero_dotProduct]

/-- Every co-exact link field `L.plaquetteCurlAdjoint f` is divergence-free at every site `s` of
the open square lattice. -/
lemma linkDivergence_plaquetteCurlAdjoint (f : L.Plaquette → ℝ) (s : L.Site) :
    L.linkDivergence (L.plaquetteCurlAdjoint f) s = 0 := by
  let δ : L.Site → ℝ := Pi.single s (1 : ℝ)
  have hparts := L.sum_mul_siteGradient_eq_sum_mul_linkDivergence
    (L.plaquetteCurlAdjoint f) δ
  have hlhs :
      (∑ ℓ : L.Link, L.plaquetteCurlAdjoint f ℓ * L.siteGradient δ ℓ) = 0 := by
    have hcomm :
        (∑ ℓ : L.Link, L.plaquetteCurlAdjoint f ℓ * L.siteGradient δ ℓ) =
          L.siteGradient δ ⬝ᵥ L.plaquetteCurlAdjoint f := by
      simp [dotProduct, mul_comm]
    rw [hcomm, L.dotProduct_siteGradient_plaquetteCurlAdjoint]
  have hrhs :
      (∑ t : L.Site, δ t * L.linkDivergence (L.plaquetteCurlAdjoint f) t) =
        L.linkDivergence (L.plaquetteCurlAdjoint f) s := by
    simp [δ, Pi.single_apply]
  linarith

/-- Because `L.plaquetteCurl` is surjective on an open square lattice, its adjoint
`L.plaquetteCurlAdjoint` is injective. -/
lemma plaquetteCurlAdjoint_injective : Function.Injective L.plaquetteCurlAdjoint := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨α, hα⟩ := L.plaquetteCurl_surjective f
  have hnorm : f ⬝ᵥ f = 0 := by
    rw [← hα, L.dotProduct_plaquetteCurl_eq_dotProduct_plaquetteCurlAdjoint, hα, hf,
      dotProduct_zero]
  ext p
  have hsum : ∑ q : L.Plaquette, (f q) ^ 2 = 0 := by
    simpa [dotProduct, sq] using hnorm
  have hsq : (f p) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg (f q)).mp hsum p (Finset.mem_univ p)
  exact sq_eq_zero_iff.mp hsq

/-!

## B. Plaquette Laplacian and plaquette Green matrix

The plaquette Laplacian `L.plaquetteLaplacian = L.plaquetteCurlMatrix * L.plaquetteCurlMatrixᵀ`
is symmetric positive definite on every finite open square lattice. Its inverse `L.plaquetteGreen`
is symmetric positive definite and gives the minimal-norm transverse link field for any plaquette
flux `f`.

-/

/-- The plaquette Laplacian matrix `L.plaquetteCurlMatrix * L.plaquetteCurlMatrixᵀ` acting on
plaquette flux fields. -/
def plaquetteLaplacian : Matrix L.Plaquette L.Plaquette ℝ :=
  L.plaquetteCurlMatrix * L.plaquetteCurlMatrixᵀ

lemma plaquetteLaplacian_transpose : L.plaquetteLaplacianᵀ = L.plaquetteLaplacian := by
  rw [plaquetteLaplacian, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Quadratic form of `L.plaquetteLaplacian`: pairing `f` with `L.plaquetteLaplacian *ᵥ f` equals
the squared Euclidean norm of `L.plaquetteCurlAdjoint f`. -/
lemma dotProduct_plaquetteLaplacian (f : L.Plaquette → ℝ) :
    f ⬝ᵥ (L.plaquetteLaplacian *ᵥ f) =
      L.plaquetteCurlAdjoint f ⬝ᵥ L.plaquetteCurlAdjoint f := by
  rw [plaquetteLaplacian, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, plaquetteCurlAdjoint_apply]

/-- The plaquette Laplacian `L.plaquetteLaplacian` is symmetric positive definite on any finite
open square lattice. -/
lemma plaquetteLaplacian_posDef : L.plaquetteLaplacian.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact L.plaquetteLaplacian_transpose
  · intro f hf
    rw [star_trivial, L.dotProduct_plaquetteLaplacian]
    have hne : L.plaquetteCurlAdjoint f ≠ 0 := fun h0 =>
      hf (L.plaquetteCurlAdjoint_injective (by simpa using h0))
    have hpos : ∃ ℓ : L.Link, 0 < (L.plaquetteCurlAdjoint f ℓ) ^ 2 := by
      by_contra hall
      push Not at hall
      apply hne
      ext ℓ
      exact sq_eq_zero_iff.mp (le_antisymm (hall ℓ) (sq_nonneg _))
    rcases hpos with ⟨ℓ₀, hℓ₀⟩
    simpa [dotProduct, sq] using
      Finset.sum_pos' (fun ℓ _ => sq_nonneg (L.plaquetteCurlAdjoint f ℓ))
        ⟨ℓ₀, Finset.mem_univ ℓ₀, hℓ₀⟩

/-- The plaquette Laplacian `L.plaquetteLaplacian` is invertible. -/
lemma plaquetteLaplacian_isUnit : IsUnit L.plaquetteLaplacian :=
  L.plaquetteLaplacian_posDef.isUnit

/-- The plaquette Green matrix `L.plaquetteLaplacian⁻¹` inverting the plaquette Laplacian on the
open square lattice. -/
def plaquetteGreen : Matrix L.Plaquette L.Plaquette ℝ :=
  L.plaquetteLaplacian⁻¹

lemma plaquetteLaplacian_mul_plaquetteGreen :
    L.plaquetteLaplacian * L.plaquetteGreen = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp L.plaquetteLaplacian_isUnit)

lemma plaquetteGreen_mul_plaquetteLaplacian :
    L.plaquetteGreen * L.plaquetteLaplacian = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp L.plaquetteLaplacian_isUnit)

lemma plaquetteGreen_transpose : L.plaquetteGreenᵀ = L.plaquetteGreen := by
  rw [plaquetteGreen, Matrix.transpose_nonsing_inv, L.plaquetteLaplacian_transpose]

/-- The plaquette Green matrix `L.plaquetteGreen` is symmetric positive definite. -/
lemma plaquetteGreen_posDef : L.plaquetteGreen.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact L.plaquetteGreen_transpose
  · intro f hf
    rw [star_trivial]
    set g : L.Plaquette → ℝ := L.plaquetteGreen *ᵥ f
    have hfg : L.plaquetteLaplacian *ᵥ g = f := by
      simp [g, Matrix.mulVec_mulVec, L.plaquetteLaplacian_mul_plaquetteGreen]
    have hg : g ≠ 0 := by
      intro hg0
      apply hf
      rw [← hfg, hg0, Matrix.mulVec_zero]
    have hpos := L.plaquetteLaplacian_posDef.dotProduct_mulVec_pos hg
    have heq : f ⬝ᵥ g = g ⬝ᵥ (L.plaquetteLaplacian *ᵥ g) := by
      rw [hfg, dotProduct_comm]
    simpa [g, star_trivial, heq] using hpos

/-- Taking `L.plaquetteCurl` of the transverse Hodge link field
`L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)` recovers `f`. -/
@[simp] lemma plaquetteCurl_plaquetteCurlAdjoint_plaquetteGreen (f : L.Plaquette → ℝ) :
    L.plaquetteCurl (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)) = f := by
  rw [← L.plaquetteCurlMatrix_mulVec, plaquetteCurlAdjoint_apply, Matrix.mulVec_mulVec,
    ← plaquetteLaplacian, Matrix.mulVec_mulVec, L.plaquetteLaplacian_mul_plaquetteGreen,
    Matrix.one_mulVec]

/-- The squared Euclidean norm of the transverse Hodge link field equals the Green quadratic form
`f ⬝ᵥ (L.plaquetteGreen *ᵥ f)`. -/
lemma plaquetteCurlAdjoint_plaquetteGreen_dotProduct_self (f : L.Plaquette → ℝ) :
    L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f) ⬝ᵥ
      L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f) =
        f ⬝ᵥ (L.plaquetteGreen *ᵥ f) := by
  rw [← L.dotProduct_plaquetteCurl_eq_dotProduct_plaquetteCurlAdjoint,
    L.plaquetteCurl_plaquetteCurlAdjoint_plaquetteGreen]

/-!

## C. Discrete orthogonal Hodge decomposition and gauge consequences

Every real link field `α : L.Link → ℝ` decomposes uniquely and orthogonally as
`L.hodgeEquiv (lam, f) = L.reducedSiteGradient lam +`
`L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)`.
The quadratic link action splits by Pythagoras, the comb spanning-tree phase telescopes additively,
U(1) plaquette Wilson loops depend only on `f`, and the coordinate Hodge matrix has nonzero
determinant.

-/

/-- Forward Hodge synthesis map sending a base-site-fixed potential `lam` and plaquette flux `f`
to the link field `L.reducedSiteGradient lam + L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)`. -/
def hodgeSynthesis :
    ((L.ReducedSite → ℝ) × (L.Plaquette → ℝ)) →ₗ[ℝ] (L.Link → ℝ) where
  toFun p := L.reducedSiteGradient p.1 + L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ p.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.mulVec_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.mulVec_smul,
      smul_add, RingHom.id_apply]

lemma hodgeSynthesis_apply (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ) :
    L.hodgeSynthesis (lam, f) =
      L.reducedSiteGradient lam + L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f) := rfl

/-- Inverse Hodge analysis map extracting the base-site-fixed longitudinal potential and the
plaquette flux `L.plaquetteCurl α` from a link field `α`. -/
def hodgeAnalysis :
    (L.Link → ℝ) →ₗ[ℝ] ((L.ReducedSite → ℝ) × (L.Plaquette → ℝ)) where
  toFun α :=
    (L.restrictReduced
      (L.treePhase (α - L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ L.plaquetteCurl α))),
      L.plaquetteCurl α)
  map_add' α₁ α₂ := by
    ext s
    · simp only [Prod.fst_add, Pi.add_apply, map_add, Matrix.mulVec_add, add_sub_add_comm]
    · simp only [Prod.snd_add, Pi.add_apply, map_add]
  map_smul' c α := by
    ext s
    · simp only [Prod.smul_fst, Pi.smul_apply, map_smul, Matrix.mulVec_smul,
        ← smul_sub, RingHom.id_apply]
    · simp only [Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply]

lemma hodgeAnalysis_apply (α : L.Link → ℝ) :
    L.hodgeAnalysis α =
      (L.restrictReduced
        (L.treePhase (α - L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ L.plaquetteCurl α))),
        L.plaquetteCurl α) := rfl

/-- Reconstructing a link field from its Hodge analysis returns the original link field. -/
lemma hodgeSynthesis_hodgeAnalysis (α : L.Link → ℝ) :
    L.hodgeSynthesis (L.hodgeAnalysis α) = α := by
  rw [hodgeAnalysis_apply, hodgeSynthesis_apply]
  set β : L.Link → ℝ := α - L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ L.plaquetteCurl α)
  have hβ_curl : L.plaquetteCurl β = 0 := by
    simp [β, map_sub]
  have hgrad : L.reducedSiteGradient (L.restrictReduced (L.treePhase β)) = β := by
    rw [reducedSiteGradient, LinearMap.comp_apply,
      L.extendZero_restrictReduced (L.treePhase_baseSite β),
      ← L.eq_siteGradient_treePhase_of_plaquetteCurl_eq_zero hβ_curl]
  rw [hgrad]
  simp [β]

/-- Applying `L.hodgeAnalysis` after `L.hodgeSynthesis` recovers the pair `p` of longitudinal
potential and plaquette flux uniquely. -/
lemma hodgeAnalysis_hodgeSynthesis (p : (L.ReducedSite → ℝ) × (L.Plaquette → ℝ)) :
    L.hodgeAnalysis (L.hodgeSynthesis p) = p := by
  rcases p with ⟨lam, f⟩
  have hf : L.plaquetteCurl (L.hodgeSynthesis (lam, f)) = f := by
    simp [hodgeSynthesis_apply, reducedSiteGradient, map_add, L.plaquetteCurl_siteGradient]
  ext s
  · rw [hodgeAnalysis_apply, hf]
    have hdiff :
        L.hodgeSynthesis (lam, f) - L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f) =
          L.reducedSiteGradient lam := by
      simp [hodgeSynthesis_apply]
    rw [hdiff, L.treePhase_reducedSiteGradient]
    simp [restrictReduced, extendZero, s.2]
  · exact congr_fun hf s

/-- The discrete orthogonal Hodge decomposition as a linear equivalence
`(L.ReducedSite → ℝ) × (L.Plaquette → ℝ) ≃ₗ[ℝ] (L.Link → ℝ)`. -/
def hodgeEquiv :
    ((L.ReducedSite → ℝ) × (L.Plaquette → ℝ)) ≃ₗ[ℝ] (L.Link → ℝ) :=
  LinearEquiv.ofLinearMap L.hodgeSynthesis L.hodgeAnalysis
    (LinearMap.ext L.hodgeSynthesis_hodgeAnalysis)
    (LinearMap.ext L.hodgeAnalysis_hodgeSynthesis)

lemma hodgeEquiv_apply (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ) :
    L.hodgeEquiv (lam, f) =
      L.reducedSiteGradient lam + L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f) := rfl

/-- Applying `L.plaquetteCurl` to `L.hodgeEquiv (lam, f)` recovers the plaquette flux `f`. -/
@[simp] lemma plaquetteCurl_hodgeEquiv (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ) :
    L.plaquetteCurl (L.hodgeEquiv (lam, f)) = f := by
  rw [hodgeEquiv_apply, map_add, reducedSiteGradient, LinearMap.comp_apply,
    L.plaquetteCurl_siteGradient, zero_add, L.plaquetteCurl_plaquetteCurlAdjoint_plaquetteGreen]

/-- For every plaquette `p`, the U(1) plaquette Wilson loop of `L.hodgeEquiv (lam, f)` equals
`u1Exp (f p)` and is independent of the longitudinal potential `lam`. -/
lemma plaquetteWilsonLoop_hodgeEquiv
    (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ) (p : L.Plaquette) :
    L.plaquetteWilsonLoop (L.hodgeEquiv (lam, f)) p = u1Exp (f p) := by
  rw [L.plaquetteWilsonLoop_eq_u1Exp_plaquetteCurl, L.plaquetteCurl_hodgeEquiv]

/-- The discrete site divergence of `L.hodgeEquiv (lam, f)` at every site `s` depends only on the
longitudinal gradient `L.reducedSiteGradient lam`. -/
lemma linkDivergence_hodgeEquiv
    (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ) (s : L.Site) :
    L.linkDivergence (L.hodgeEquiv (lam, f)) s =
      L.linkDivergence (L.reducedSiteGradient lam) s := by
  rw [hodgeEquiv_apply, L.linkDivergence_add, L.linkDivergence_plaquetteCurlAdjoint, add_zero]

/-- Pythagorean decomposition of the Gaussian link action:
`L.hodgeEquiv (lam, f) ⬝ᵥ L.hodgeEquiv (lam, f)` equals
`L.reducedSiteGradient lam ⬝ᵥ L.reducedSiteGradient lam + f ⬝ᵥ (L.plaquetteGreen *ᵥ f)`. -/
lemma hodgeEquiv_dotProduct_self (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ) :
    L.hodgeEquiv (lam, f) ⬝ᵥ L.hodgeEquiv (lam, f) =
      (L.reducedSiteGradient lam ⬝ᵥ L.reducedSiteGradient lam) +
        (f ⬝ᵥ (L.plaquetteGreen *ᵥ f)) := by
  rw [hodgeEquiv_apply, add_dotProduct, dotProduct_add, dotProduct_add]
  have horth1 :
      L.reducedSiteGradient lam ⬝ᵥ L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f) = 0 :=
    L.dotProduct_siteGradient_plaquetteCurlAdjoint (L.extendZero lam) (L.plaquetteGreen *ᵥ f)
  have horth2 :
      L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f) ⬝ᵥ L.reducedSiteGradient lam = 0 := by
    rw [dotProduct_comm]
    exact horth1
  rw [horth1, horth2, L.plaquetteCurlAdjoint_plaquetteGreen_dotProduct_self]
  ring

/-- Additive telescoping of the comb spanning-tree phase under the Hodge decomposition:
`L.treePhase (L.hodgeEquiv (lam, f))` splits into `L.extendZero lam` plus the flux-determined
transverse tree phase. -/
lemma treePhase_hodgeEquiv (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ) :
    L.treePhase (L.hodgeEquiv (lam, f)) =
      L.extendZero lam + L.treePhase (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)) := by
  rw [hodgeEquiv_apply, map_add, L.treePhase_reducedSiteGradient]

/-- Transport of `L.hodgeEquiv` along `L.treeSplitEquiv` to a linear automorphism of
`L.Link → ℝ`. -/
def hodgeLinkEquiv : (L.Link → ℝ) ≃ₗ[ℝ] (L.Link → ℝ) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ L.treeSplitEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow L.ReducedSite L.Plaquette ℝ ℝ)).trans L.hodgeEquiv

/-- Square coordinate matrix of the Hodge transformation `L.hodgeLinkEquiv` on `L.Link → ℝ`. -/
def hodgeMatrix : Matrix L.Link L.Link ℝ :=
  LinearMap.toMatrix' L.hodgeLinkEquiv.toLinearMap

/-- The Hodge coordinate transformation matrix `L.hodgeMatrix` has nonzero determinant. -/
lemma hodgeMatrix_det_ne_zero : L.hodgeMatrix.det ≠ 0 := by
  have hunit : IsUnit L.hodgeMatrix := by
    rw [hodgeMatrix]
    refine ⟨⟨LinearMap.toMatrix' L.hodgeLinkEquiv.toLinearMap,
      LinearMap.toMatrix' L.hodgeLinkEquiv.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

end

end LatticeQFT.OpenSquareLattice
