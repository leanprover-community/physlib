/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PhyslibAlpha.LatticeQFT.OpenSquareLattice.HodgeDecomposition
public import PhyslibAlpha.QFT.Euclidean.DiracTwoDimension.GammaMatrices
/-!

# Two-dimensional Euclidean Wilson–Dirac operator and flux-cut conjugation

Site phase rephasing, U(1) vector gauge covariance, the open-boundary two-dimensional Euclidean
lattice Wilson–Dirac operator, γ₅-Hermiticity, determinant invariance, and exact propagator
factorization under spanning-tree flux-cut sewing.

## i. Overview

On a finite open square lattice `L : OpenSquareLattice`, a real link gauge field `α : L.Link → ℝ`
couples to lattice fermions through U(1) link transporters `L.linkTransporter α ℓ` in
`GlobalGaugeGroup.U1`. Under a site phase transformation `ω : L.Site → ℝ`, link angles shift by
`α ↦ α - L.siteGradient ω` (corresponding to `LatticeQFT.WilsonLoop.changeBasis` on link
transporters) and a vector gauge-covariant lattice Dirac operator `D` transforms by similarity:
`D (α - L.siteGradient ω) = L.sitePhaseMatrix (-ω) * D α * L.sitePhaseMatrix ω`.

Using the two-dimensional Euclidean gamma matrices `Euclidean.DiracTwoDimension.gamma` and chiral
matrix `Euclidean.DiracTwoDimension.gamma5`, we construct the concrete open-boundary
Wilson–Dirac operator `L.wilsonDirac mass wilsonParameter α` and prove three core properties:

1. Exact U(1) vector gauge covariance (`L.wilsonDirac_isGaugeCovariant`).
2. γ₅-Hermiticity (`L.wilsonDirac_gamma5_hermitian`) and reality of the fermion determinant
   (`L.wilsonDirac_det_im_eq_zero`).
3. For any gauge-covariant lattice Dirac operator `D`, comb spanning-tree gauge fixing conjugates
   `D α` into the purely flux-determined cut-sewn operator `L.cutDirac D (L.plaquetteCurl α)`.
   Consequently, `(D α).det = (L.cutDirac D (L.plaquetteCurl α)).det` is strictly independent of
   the Hodge longitudinal mode `lam`, and the fermion propagator `(D (L.hodgeEquiv (lam, f)))⁻¹`
   factorizes into the path-independent endpoint phase
   `Complex.exp (-I * ((L.extendZero lam x : ℂ) - (L.extendZero lam y : ℂ)))` multiplying a kernel
   depending solely on the plaquette flux `f`.

## ii. Key results

- `OpenSquareLattice.u1Phase_u1Exp` : compatibility between `Euclidean.DiracTwoDimension.u1Phase`
  and `OpenSquareLattice.u1Exp`.
- `OpenSquareLattice.sitePhaseMatrix`, `OpenSquareLattice.IsGaugeCovariant` : unitary site
  rephasing matrix and vector gauge covariance of a lattice Dirac operator.
- `OpenSquareLattice.wilsonDirac`, `OpenSquareLattice.wilsonDirac_isGaugeCovariant` : concrete
  open-boundary 2D Euclidean Wilson–Dirac operator and its gauge covariance.
- `OpenSquareLattice.wilsonDirac_gamma5_hermitian`, `OpenSquareLattice.wilsonDirac_det_im_eq_zero` :
  γ₅-Hermiticity of `L.wilsonDirac` and reality of its determinant.
- `OpenSquareLattice.cutDirac`, `OpenSquareLattice.dirac_eq_conj_cut`,
  `OpenSquareLattice.det_eq_det_cut`, `OpenSquareLattice.det_hodgeEquiv_eq_det_cut` : spanning-tree
  conjugation to the cut-sewn operator and longitudinal independence of the fermion determinant.
- `OpenSquareLattice.propagator_eq_conj_cut`, `OpenSquareLattice.propagator_apply_hodgeEquiv` :
  exact propagator conjugation and longitudinal endpoint phase separation.
- `OpenSquareLattice.fermionBilinear_complete_square` : completing the square in a finite-lattice
  fermion bilinear form with external spinor sources.

## iii. Table of contents

- A. Site phase matrix and vector gauge covariance
- B. Two-dimensional Euclidean Wilson–Dirac operator and γ₅-Hermiticity
- C. Cut-sewn Dirac operator, determinant invariance, and propagator separation

## iv. References

* D. Tong, *Lectures on Gauge Theory*, Chapter 4, Section 4.3,
  https://davidtong.org/pdfs/teaching/gauge-theory/gauge4.pdf. [ref: tong_gauge_theory]
* R. Gupta, *Introduction to Lattice QCD*, Lectures at the LXVIII Les Houches Summer School (1998),
  Chapters 5 and 6, https://arxiv.org/pdf/hep-lat/9807028. [ref: gupta_1998_lattice_qcd]
-/

@[expose] public section

namespace LatticeQFT.OpenSquareLattice

noncomputable section

open Complex Matrix
open scoped BigOperators Kronecker Matrix

variable (L : OpenSquareLattice)

/-!

## A. Site phase matrix and vector gauge covariance

Every real site phase `ω : L.Site → ℝ` defines a site gauge transformation
`L.siteGaugeTransformation (-ω)` in `GlobalGaugeGroup.U1.toSubgroup`. Evaluating its U(1) complex
phase via `Euclidean.DiracTwoDimension.u1Phase` produces the unitary block-diagonal site phase
matrix `L.sitePhaseMatrix ω` acting identically on all spinor components at each site.

-/

/-- Extracting the complex phase via `Euclidean.DiracTwoDimension.u1Phase` from `u1Exp θ` recovers
`Complex.exp (I * θ)`. -/
@[simp] lemma u1Phase_u1Exp (θ : ℝ) :
    Euclidean.DiracTwoDimension.u1Phase (u1Exp θ) = Complex.exp (I * (θ : ℂ)) := by
  simp [Euclidean.DiracTwoDimension.u1Phase, u1Exp]

lemma u1Phase_linkTransporter (α : L.Link → ℝ) (ℓ : L.Link) :
    Euclidean.DiracTwoDimension.u1Phase (L.linkTransporter α ℓ) =
      Complex.exp (I * (α ℓ : ℂ)) := by
  simp [linkTransporter]

lemma u1Phase_linkTransporter_inv (α : L.Link → ℝ) (ℓ : L.Link) :
    Euclidean.DiracTwoDimension.u1Phase (L.linkTransporter α ℓ)⁻¹ =
      Complex.exp (-I * (α ℓ : ℂ)) := by
  rw [linkTransporter, ← u1Exp_neg, u1Phase_u1Exp]
  congr 1
  simp

lemma u1Phase_siteGaugeTransformation (ω : L.Site → ℝ) (s : L.Site) :
    Euclidean.DiracTwoDimension.u1Phase (L.siteGaugeTransformation ω s) =
      Complex.exp (I * (ω s : ℂ)) := by
  simp [siteGaugeTransformation]

/-- Block-diagonal unitary site-rephasing matrix on `L.Site × S` multiplying every spinor component
at site `s` by `Euclidean.DiracTwoDimension.u1Phase (L.siteGaugeTransformation (-ω) s)`. -/
def sitePhaseMatrix {S : Type*} [DecidableEq S] (ω : L.Site → ℝ) :
    Matrix (L.Site × S) (L.Site × S) ℂ :=
  Matrix.diagonal fun p : L.Site × S =>
    Euclidean.DiracTwoDimension.u1Phase (L.siteGaugeTransformation (-ω) p.1)

@[simp] lemma sitePhaseMatrix_apply_eq {S : Type*} [DecidableEq S]
    (ω : L.Site → ℝ) (p : L.Site × S) :
    L.sitePhaseMatrix (S := S) ω p p = Complex.exp (-I * (ω p.1 : ℂ)) := by
  simp [sitePhaseMatrix, u1Phase_siteGaugeTransformation]

@[simp] lemma sitePhaseMatrix_apply_ne {S : Type*} [DecidableEq S]
    (ω : L.Site → ℝ) {p q : L.Site × S} (h : p ≠ q) :
    L.sitePhaseMatrix (S := S) ω p q = 0 := by
  simp [sitePhaseMatrix, Matrix.diagonal_apply_ne _ h]

/-- Multiplication law for site phase matrices:
`L.sitePhaseMatrix ω₁ * L.sitePhaseMatrix ω₂ = L.sitePhaseMatrix (ω₁ + ω₂)`. -/
lemma sitePhaseMatrix_mul {S : Type*} [Fintype S] [DecidableEq S]
    (ω₁ ω₂ : L.Site → ℝ) :
    L.sitePhaseMatrix (S := S) ω₁ * L.sitePhaseMatrix ω₂ = L.sitePhaseMatrix (ω₁ + ω₂) := by
  rw [sitePhaseMatrix, sitePhaseMatrix, sitePhaseMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext ⟨s, a⟩
  rw [← Euclidean.DiracTwoDimension.u1Phase_mul]
  congr 1
  simp only [siteGaugeTransformation, Pi.neg_apply, Pi.add_apply, ← u1Exp_add]
  congr 1
  ring

@[simp] lemma sitePhaseMatrix_zero {S : Type*} [DecidableEq S] :
    L.sitePhaseMatrix (S := S) 0 = 1 := by
  ext p q
  by_cases h : p = q
  · subst h
    simp [sitePhaseMatrix_apply_eq]
  · simp [sitePhaseMatrix_apply_ne L 0 h, Matrix.one_apply_ne h]

@[simp] lemma sitePhaseMatrix_mul_neg {S : Type*} [Fintype S] [DecidableEq S]
    (ω : L.Site → ℝ) :
    L.sitePhaseMatrix (S := S) ω * L.sitePhaseMatrix (-ω) = 1 := by
  rw [sitePhaseMatrix_mul, add_neg_cancel, sitePhaseMatrix_zero]

@[simp] lemma sitePhaseMatrix_neg_mul {S : Type*} [Fintype S] [DecidableEq S]
    (ω : L.Site → ℝ) :
    L.sitePhaseMatrix (S := S) (-ω) * L.sitePhaseMatrix ω = 1 := by
  rw [sitePhaseMatrix_mul, neg_add_cancel, sitePhaseMatrix_zero]

/-- The site phase matrix `L.sitePhaseMatrix ω` is invertible with inverse
`L.sitePhaseMatrix (-ω)`. -/
lemma sitePhaseMatrix_isUnit {S : Type*} [Fintype S] [DecidableEq S] (ω : L.Site → ℝ) :
    IsUnit (L.sitePhaseMatrix (S := S) ω) :=
  ⟨⟨L.sitePhaseMatrix ω, L.sitePhaseMatrix (-ω),
    L.sitePhaseMatrix_mul_neg ω, L.sitePhaseMatrix_neg_mul ω⟩, rfl⟩

lemma det_sitePhaseMatrix_mul_neg {S : Type*} [Fintype S] [DecidableEq S] (ω : L.Site → ℝ) :
    (L.sitePhaseMatrix (S := S) ω).det * (L.sitePhaseMatrix (S := S) (-ω)).det = 1 := by
  rw [← Matrix.det_mul, L.sitePhaseMatrix_mul_neg, Matrix.det_one]

/-- Entrywise formula for conjugating a site-spinor matrix `A` by `L.sitePhaseMatrix ω`:
entry `((x, a), (y, b))` is multiplied by `exp (-I * ω x)` on the left and `exp (I * ω y)` on the
right. -/
lemma sitePhaseMatrix_conj_apply {S : Type*} [Fintype S] [DecidableEq S]
    (ω : L.Site → ℝ) (A : Matrix (L.Site × S) (L.Site × S) ℂ)
    (x y : L.Site) (a b : S) :
    (L.sitePhaseMatrix (S := S) ω * A * L.sitePhaseMatrix (S := S) (-ω)) (x, a) (y, b) =
      Complex.exp (-I * (ω x : ℂ)) * A (x, a) (y, b) * Complex.exp (I * (ω y : ℂ)) := by
  simp only [sitePhaseMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
    u1Phase_siteGaugeTransformation, Pi.neg_apply, neg_neg, Complex.ofReal_neg, mul_neg, neg_mul]

/-- A link-dependent lattice Dirac operator `D` on `L.Site × S` is U(1) vector gauge covariant if
shifting link angles by `α ↦ α - L.siteGradient ω` conjugates `D` by `L.sitePhaseMatrix (-ω)` on
the left and `L.sitePhaseMatrix ω` on the right. -/
def IsGaugeCovariant {S : Type*} [Fintype S] [DecidableEq S]
    (D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ) : Prop :=
  ∀ (α : L.Link → ℝ) (ω : L.Site → ℝ),
    D (α - L.siteGradient ω) = L.sitePhaseMatrix (-ω) * D α * L.sitePhaseMatrix ω

/-- Forward conjugation form of vector gauge covariance:
`D α = L.sitePhaseMatrix ω * D (α - L.siteGradient ω) * L.sitePhaseMatrix (-ω)`. -/
lemma IsGaugeCovariant.eq_conj {L : OpenSquareLattice} {S : Type*} [Fintype S] [DecidableEq S]
    {D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ}
    (hD : L.IsGaugeCovariant D) (α : L.Link → ℝ) (ω : L.Site → ℝ) :
    D α = L.sitePhaseMatrix ω * D (α - L.siteGradient ω) * L.sitePhaseMatrix (-ω) := by
  rw [hD α ω]
  simp only [Matrix.mul_assoc, L.sitePhaseMatrix_mul_neg, Matrix.mul_one]
  rw [← Matrix.mul_assoc (L.sitePhaseMatrix ω), L.sitePhaseMatrix_mul_neg, Matrix.one_mul]

/-!

## B. Two-dimensional Euclidean Wilson–Dirac operator and γ₅-Hermiticity

Using the two-dimensional Euclidean gamma matrices `Euclidean.DiracTwoDimension.gamma` in the
chiral basis (`Euclidean.DiracTwoDimension.endomorphismEquivMatrix`) and the U(1) link transporters
`L.linkTransporter α ℓ`, we define the open-boundary lattice Wilson–Dirac operator
`L.wilsonDirac mass wilsonParameter α` and prove its U(1) gauge covariance, γ₅-Hermiticity, and
real determinant.

-/

/-- Single directed nearest-neighbor hopping block from site `t` to site `s` with scalar link
amplitude `c` and two-by-two spinor matrix `K`, formed as the Kronecker product of the site
elementary matrix `Matrix.single s t c` with `K`. -/
def hopMatrix (s t : L.Site) (c : ℂ) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (L.Site × Fin 2) (L.Site × Fin 2) ℂ :=
  Matrix.single s t c ⊗ₖ K

/-- Forward spinor hopping matrix in lattice direction `μ` with parameter `wilsonParameter`,
subtracting `(wilsonParameter : ℂ) • 1` from
`Euclidean.DiracTwoDimension.endomorphismEquivMatrix (Euclidean.DiracTwoDimension.gamma μ)` and
scaling by `1 / 2`. -/
def wilsonForwardSpinMatrix (wilsonParameter : ℝ) (μ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) •
    (Euclidean.DiracTwoDimension.endomorphismEquivMatrix (Euclidean.DiracTwoDimension.gamma μ) -
      (wilsonParameter : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Backward spinor hopping matrix in lattice direction `μ` with parameter `wilsonParameter`,
subtracting `(wilsonParameter : ℂ) • 1` from
`-Euclidean.DiracTwoDimension.endomorphismEquivMatrix (Euclidean.DiracTwoDimension.gamma μ)` and
scaling by `1 / 2`. -/
def wilsonBackwardSpinMatrix (wilsonParameter : ℝ) (μ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) •
    (-Euclidean.DiracTwoDimension.endomorphismEquivMatrix (Euclidean.DiracTwoDimension.gamma μ) -
      (wilsonParameter : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Open-boundary two-dimensional Euclidean lattice Wilson–Dirac operator with bare mass `mass`,
Wilson parameter `wilsonParameter`, and U(1) link transporters `L.linkTransporter α ℓ`. -/
def wilsonDirac (mass wilsonParameter : ℝ) (α : L.Link → ℝ) :
    Matrix (L.Site × Fin 2) (L.Site × Fin 2) ℂ :=
  ((mass + 2 * wilsonParameter : ℝ) : ℂ) • (1 : Matrix (L.Site × Fin 2) (L.Site × Fin 2) ℂ) +
    ∑ ℓ : L.Link,
      (L.hopMatrix (L.linkSource ℓ) (L.linkTarget ℓ)
          (Euclidean.DiracTwoDimension.u1Phase (L.linkTransporter α ℓ))
          (wilsonForwardSpinMatrix wilsonParameter (L.linkDirection ℓ)) +
       L.hopMatrix (L.linkTarget ℓ) (L.linkSource ℓ)
          (Euclidean.DiracTwoDimension.u1Phase (L.linkTransporter α ℓ)⁻¹)
          (wilsonBackwardSpinMatrix wilsonParameter (L.linkDirection ℓ)))

private lemma sitePhaseMatrix_conj_hopMatrix (ω : L.Site → ℝ)
    (s t : L.Site) (u : GlobalGaugeGroup.U1.toSubgroup) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    L.sitePhaseMatrix (-ω) * L.hopMatrix s t (Euclidean.DiracTwoDimension.u1Phase u) K *
        L.sitePhaseMatrix ω =
      L.hopMatrix s t
        (Euclidean.DiracTwoDimension.u1Phase
          (WilsonLoop.changeBasis (L.siteGaugeTransformation (-ω) s) u
            (L.siteGaugeTransformation (-ω) t))) K := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [sitePhaseMatrix, hopMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.kronecker_apply, Matrix.single, Matrix.of_apply, neg_neg]
  by_cases h : s = x ∧ t = y
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, WilsonLoop.changeBasis,
      Euclidean.DiracTwoDimension.u1Phase_mul, siteGaugeTransformation, Pi.neg_apply,
      ← u1Exp_neg, neg_neg]
    ring
  · simp [h]

/-- The open-boundary two-dimensional Euclidean lattice Wilson–Dirac operator `L.wilsonDirac` is
U(1) vector gauge covariant: shifting link angles by `-L.siteGradient ω` acts on each link
transporter via `WilsonLoop.changeBasis` and conjugates the Dirac matrix by
`L.sitePhaseMatrix (-ω) · L.sitePhaseMatrix ω`. -/
lemma wilsonDirac_isGaugeCovariant (mass wilsonParameter : ℝ) :
    L.IsGaugeCovariant (L.wilsonDirac mass wilsonParameter) := by
  intro α ω
  rw [wilsonDirac, wilsonDirac, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, L.sitePhaseMatrix_neg_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul,
    L.sitePhaseMatrix_conj_hopMatrix, L.sitePhaseMatrix_conj_hopMatrix]
  congr 1
  · congr 1
    rw [L.linkTransporter_changeBasis_neg]
  · congr 1
    congr 1
    have hinv :
        WilsonLoop.changeBasis (L.siteGaugeTransformation (-ω) (L.linkTarget ℓ))
            (L.linkTransporter α ℓ)⁻¹ (L.siteGaugeTransformation (-ω) (L.linkSource ℓ)) =
          (WilsonLoop.changeBasis (L.siteGaugeTransformation (-ω) (L.linkSource ℓ))
            (L.linkTransporter α ℓ) (L.siteGaugeTransformation (-ω) (L.linkTarget ℓ)))⁻¹ := by
      simp only [WilsonLoop.changeBasis]
      group
    rw [hinv, L.linkTransporter_changeBasis_neg]

/-- Block-diagonal chiral matrix acting by `Euclidean.DiracTwoDimension.gamma5` on the spinor
indices at every site of the open square lattice. -/
def gamma5SiteMatrix : Matrix (L.Site × Fin 2) (L.Site × Fin 2) ℂ :=
  (1 : Matrix L.Site L.Site ℂ) ⊗ₖ
    Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5

private lemma gamma5_toMatrix_mul_self :
    Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 *
        Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 =
      1 := by
  rw [← map_mul, Euclidean.DiracTwoDimension.gamma5_mul_self, map_one]

private lemma gamma5_conj_gamma_toMatrix (μ : Fin 2) :
    Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 *
        Euclidean.DiracTwoDimension.endomorphismEquivMatrix (Euclidean.DiracTwoDimension.gamma μ) *
        Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 =
      -Euclidean.DiracTwoDimension.endomorphismEquivMatrix
        (Euclidean.DiracTwoDimension.gamma μ) := by
  rw [← map_mul, ← map_mul, Euclidean.DiracTwoDimension.gamma5_mul_gamma, neg_mul, mul_assoc,
    Euclidean.DiracTwoDimension.gamma5_mul_self, mul_one, map_neg]

/-- `L.gamma5SiteMatrix` squares to the identity matrix on `L.Site × Fin 2`. -/
lemma gamma5SiteMatrix_mul_self : L.gamma5SiteMatrix * L.gamma5SiteMatrix = 1 := by
  rw [gamma5SiteMatrix, ← Matrix.mul_kronecker_mul, Matrix.mul_one, gamma5_toMatrix_mul_self,
    Matrix.one_kronecker_one]

private lemma hopMatrix_conjTranspose (s t : L.Site) (c : ℂ) (K : Matrix (Fin 2) (Fin 2) ℂ) :
    (L.hopMatrix s t c K)ᴴ = L.hopMatrix t s (star c) Kᴴ := by
  rw [hopMatrix, hopMatrix, Matrix.conjTranspose_kronecker]
  congr 1
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
  by_cases h : t = x ∧ s = y
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬(s = y ∧ t = x) := fun ⟨hs, ht⟩ => h ⟨ht, hs⟩
    simp [h, h']

private lemma gamma5SiteMatrix_conj_hopMatrix (s t : L.Site) (c : ℂ)
    (K : Matrix (Fin 2) (Fin 2) ℂ) :
    L.gamma5SiteMatrix * L.hopMatrix s t c K * L.gamma5SiteMatrix =
      L.hopMatrix s t c
        (Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 *
          K * Euclidean.DiracTwoDimension.endomorphismEquivMatrix
            Euclidean.DiracTwoDimension.gamma5) := by
  rw [gamma5SiteMatrix, hopMatrix, hopMatrix, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma wilsonForwardSpinMatrix_conjTranspose (wilsonParameter : ℝ) (μ : Fin 2) :
    (wilsonForwardSpinMatrix wilsonParameter μ)ᴴ = wilsonForwardSpinMatrix wilsonParameter μ := by
  simp only [wilsonForwardSpinMatrix, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Euclidean.DiracTwoDimension.gamma_toMatrix_conjTranspose]
  simp

private lemma wilsonBackwardSpinMatrix_conjTranspose (wilsonParameter : ℝ) (μ : Fin 2) :
    (wilsonBackwardSpinMatrix wilsonParameter μ)ᴴ = wilsonBackwardSpinMatrix wilsonParameter μ := by
  simp only [wilsonBackwardSpinMatrix, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
    Euclidean.DiracTwoDimension.gamma_toMatrix_conjTranspose]
  simp

private lemma gamma5_conj_wilsonForwardSpinMatrix (wilsonParameter : ℝ) (μ : Fin 2) :
    Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 *
        wilsonForwardSpinMatrix wilsonParameter μ *
        Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 =
      wilsonBackwardSpinMatrix wilsonParameter μ := by
  rw [wilsonForwardSpinMatrix, wilsonBackwardSpinMatrix]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    gamma5_conj_gamma_toMatrix, gamma5_toMatrix_mul_self]

private lemma gamma5_conj_wilsonBackwardSpinMatrix (wilsonParameter : ℝ) (μ : Fin 2) :
    Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 *
        wilsonBackwardSpinMatrix wilsonParameter μ *
        Euclidean.DiracTwoDimension.endomorphismEquivMatrix Euclidean.DiracTwoDimension.gamma5 =
      wilsonForwardSpinMatrix wilsonParameter μ := by
  rw [wilsonForwardSpinMatrix, wilsonBackwardSpinMatrix]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_one, gamma5_conj_gamma_toMatrix, gamma5_toMatrix_mul_self, neg_neg]

private lemma star_u1Phase_linkTransporter (α : L.Link → ℝ) (ℓ : L.Link) :
    star (Euclidean.DiracTwoDimension.u1Phase (L.linkTransporter α ℓ)) =
      Euclidean.DiracTwoDimension.u1Phase (L.linkTransporter α ℓ)⁻¹ := by
  rw [L.u1Phase_linkTransporter, L.u1Phase_linkTransporter_inv, RCLike.star_def,
    ← Complex.exp_conj]
  congr 1
  simp

private lemma star_u1Phase_linkTransporter_inv (α : L.Link → ℝ) (ℓ : L.Link) :
    star (Euclidean.DiracTwoDimension.u1Phase (L.linkTransporter α ℓ)⁻¹) =
      Euclidean.DiracTwoDimension.u1Phase (L.linkTransporter α ℓ) := by
  rw [← L.star_u1Phase_linkTransporter, star_star]

/-- γ₅-Hermiticity of the two-dimensional Euclidean lattice Wilson–Dirac operator:
`L.gamma5SiteMatrix * (L.wilsonDirac mass wilsonParameter α)ᴴ * L.gamma5SiteMatrix` equals
`L.wilsonDirac mass wilsonParameter α`. -/
lemma wilsonDirac_gamma5_hermitian (mass wilsonParameter : ℝ) (α : L.Link → ℝ) :
    L.gamma5SiteMatrix * (L.wilsonDirac mass wilsonParameter α)ᴴ * L.gamma5SiteMatrix =
      L.wilsonDirac mass wilsonParameter α := by
  rw [wilsonDirac, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, L.gamma5SiteMatrix_mul_self]
  congr 1
  · simp
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Matrix.conjTranspose_add, L.hopMatrix_conjTranspose, L.hopMatrix_conjTranspose,
      Matrix.mul_add, Matrix.add_mul, L.gamma5SiteMatrix_conj_hopMatrix,
      L.gamma5SiteMatrix_conj_hopMatrix, wilsonForwardSpinMatrix_conjTranspose,
      wilsonBackwardSpinMatrix_conjTranspose, gamma5_conj_wilsonForwardSpinMatrix,
      gamma5_conj_wilsonBackwardSpinMatrix, L.star_u1Phase_linkTransporter,
      L.star_u1Phase_linkTransporter_inv, add_comm]

/-- By γ₅-Hermiticity, the determinant of `L.wilsonDirac mass wilsonParameter α` equals its complex
conjugate. -/
lemma wilsonDirac_det_conj (mass wilsonParameter : ℝ) (α : L.Link → ℝ) :
    star (L.wilsonDirac mass wilsonParameter α).det =
      (L.wilsonDirac mass wilsonParameter α).det := by
  have hdet5 : L.gamma5SiteMatrix.det * L.gamma5SiteMatrix.det = 1 := by
    rw [← Matrix.det_mul, L.gamma5SiteMatrix_mul_self, Matrix.det_one]
  calc
    star (L.wilsonDirac mass wilsonParameter α).det
        = (L.wilsonDirac mass wilsonParameter α)ᴴ.det := (Matrix.det_conjTranspose _).symm
    _ = (L.gamma5SiteMatrix.det * L.gamma5SiteMatrix.det) *
          (L.wilsonDirac mass wilsonParameter α)ᴴ.det := by rw [hdet5, one_mul]
    _ = (L.gamma5SiteMatrix * (L.wilsonDirac mass wilsonParameter α)ᴴ *
          L.gamma5SiteMatrix).det := by
          rw [Matrix.det_mul, Matrix.det_mul]
          ring
    _ = (L.wilsonDirac mass wilsonParameter α).det := by
          rw [L.wilsonDirac_gamma5_hermitian]

/-- The determinant of the two-dimensional Euclidean Wilson–Dirac operator
`L.wilsonDirac mass wilsonParameter α` is purely real. -/
lemma wilsonDirac_det_im_eq_zero (mass wilsonParameter : ℝ) (α : L.Link → ℝ) :
    (L.wilsonDirac mass wilsonParameter α).det.im = 0 := by
  have h := congrArg Complex.im (L.wilsonDirac_det_conj mass wilsonParameter α)
  simp only [RCLike.star_def, Complex.conj_im] at h
  linarith

/-!

## C. Cut-sewn Dirac operator, determinant invariance, and propagator separation

Evaluating any U(1) gauge-covariant lattice Dirac operator `D` on the spanning-tree-fixed
configuration `L.cutLinkOfFlux f` yields the cut-sewn operator `L.cutDirac D f`. Conjugating by
`L.sitePhaseMatrix (L.treePhase α)` proves that `(D α).det` depends only on `L.plaquetteCurl α`
and that the fermion propagator separates cleanly into longitudinal endpoint phases and a purely
flux-dependent kernel.

-/

/-- The cut-sewn lattice Dirac operator `L.cutDirac D f := D (L.cutLinkOfFlux f)`, whose link
transporters equal `1` on every comb-tree link and the enclosed plaquette flux phase on every
co-tree seam link. -/
def cutDirac {S : Type*}
    (D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ)
    (f : L.Plaquette → ℝ) :
    Matrix (L.Site × S) (L.Site × S) ℂ :=
  D (L.cutLinkOfFlux f)

/-- Exact spanning-tree conjugation of any gauge-covariant lattice Dirac operator `D`:
`D α` is conjugate by `L.sitePhaseMatrix (L.treePhase α)` to `L.cutDirac D (L.plaquetteCurl α)`. -/
lemma dirac_eq_conj_cut {S : Type*} [Fintype S] [DecidableEq S]
    {D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ}
    (hD : L.IsGaugeCovariant D) (α : L.Link → ℝ) :
    D α = L.sitePhaseMatrix (L.treePhase α) *
      L.cutDirac D (L.plaquetteCurl α) * L.sitePhaseMatrix (-L.treePhase α) := by
  rw [cutDirac, ← L.sub_siteGradient_treePhase_eq_cutLinkOfFlux α]
  exact hD.eq_conj α (L.treePhase α)

/-- Exact determinant invariance under spanning-tree flux-cut sewing: `(D α).det` equals
`(L.cutDirac D (L.plaquetteCurl α)).det`. -/
lemma det_eq_det_cut {S : Type*} [Fintype S] [DecidableEq S]
    {D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ}
    (hD : L.IsGaugeCovariant D) (α : L.Link → ℝ) :
    (D α).det = (L.cutDirac D (L.plaquetteCurl α)).det := by
  rw [L.dirac_eq_conj_cut hD α, Matrix.det_mul, Matrix.det_mul]
  calc
    (L.sitePhaseMatrix (L.treePhase α)).det * (L.cutDirac D (L.plaquetteCurl α)).det *
        (L.sitePhaseMatrix (-L.treePhase α)).det
        = ((L.sitePhaseMatrix (L.treePhase α)).det * (L.sitePhaseMatrix (-L.treePhase α)).det) *
            (L.cutDirac D (L.plaquetteCurl α)).det := by ring
    _ = (L.cutDirac D (L.plaquetteCurl α)).det := by
          rw [L.det_sitePhaseMatrix_mul_neg, one_mul]

/-- In Hodge variables `L.hodgeEquiv (lam, f)`, the fermion determinant
`(D (L.hodgeEquiv (lam, f))).det` equals `(L.cutDirac D f).det` and is independent of the
longitudinal potential `lam`. -/
lemma det_hodgeEquiv_eq_det_cut {S : Type*} [Fintype S] [DecidableEq S]
    {D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ}
    (hD : L.IsGaugeCovariant D) (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ) :
    (D (L.hodgeEquiv (lam, f))).det = (L.cutDirac D f).det := by
  rw [L.det_eq_det_cut hD, L.plaquetteCurl_hodgeEquiv]

/-- Exact propagator conjugation: whenever `L.cutDirac D (L.plaquetteCurl α)` is invertible,
`(D α)⁻¹` is conjugate by `L.sitePhaseMatrix (L.treePhase α)` to
`(L.cutDirac D (L.plaquetteCurl α))⁻¹`. -/
lemma propagator_eq_conj_cut {S : Type*} [Fintype S] [DecidableEq S]
    {D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ}
    (hD : L.IsGaugeCovariant D) (α : L.Link → ℝ)
    (hinv : IsUnit (L.cutDirac D (L.plaquetteCurl α))) :
    (D α)⁻¹ = L.sitePhaseMatrix (L.treePhase α) *
      (L.cutDirac D (L.plaquetteCurl α))⁻¹ * L.sitePhaseMatrix (-L.treePhase α) := by
  have hdet_cut : IsUnit (L.cutDirac D (L.plaquetteCurl α)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hinv
  have hmul :
      D α * (L.sitePhaseMatrix (L.treePhase α) *
        (L.cutDirac D (L.plaquetteCurl α))⁻¹ * L.sitePhaseMatrix (-L.treePhase α)) = 1 := by
    rw [L.dirac_eq_conj_cut hD α]
    calc
      L.sitePhaseMatrix (L.treePhase α) * L.cutDirac D (L.plaquetteCurl α) *
          L.sitePhaseMatrix (-L.treePhase α) *
          (L.sitePhaseMatrix (L.treePhase α) * (L.cutDirac D (L.plaquetteCurl α))⁻¹ *
            L.sitePhaseMatrix (-L.treePhase α))
          = L.sitePhaseMatrix (L.treePhase α) *
              (L.cutDirac D (L.plaquetteCurl α) *
                ((L.sitePhaseMatrix (-L.treePhase α) * L.sitePhaseMatrix (L.treePhase α)) *
                  (L.cutDirac D (L.plaquetteCurl α))⁻¹)) *
              L.sitePhaseMatrix (-L.treePhase α) := by
              simp only [Matrix.mul_assoc]
      _ = L.sitePhaseMatrix (L.treePhase α) *
            (L.cutDirac D (L.plaquetteCurl α) * (L.cutDirac D (L.plaquetteCurl α))⁻¹) *
            L.sitePhaseMatrix (-L.treePhase α) := by
            rw [L.sitePhaseMatrix_neg_mul, Matrix.one_mul]
      _ = L.sitePhaseMatrix (L.treePhase α) * 1 * L.sitePhaseMatrix (-L.treePhase α) := by
            rw [Matrix.mul_nonsing_inv _ hdet_cut]
      _ = 1 := by rw [Matrix.mul_one, L.sitePhaseMatrix_mul_neg]
  exact Matrix.inv_eq_right_inv hmul

/-- Entrywise propagator formula under spanning-tree conjugation:
`(D α)⁻¹ (x, a) (y, b)` equals `exp (-I * L.treePhase α x)` times
`(L.cutDirac D (L.plaquetteCurl α))⁻¹ (x, a) (y, b)` times `exp (I * L.treePhase α y)`. -/
lemma propagator_apply_eq_conj_cut {S : Type*} [Fintype S] [DecidableEq S]
    {D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ}
    (hD : L.IsGaugeCovariant D) (α : L.Link → ℝ)
    (hinv : IsUnit (L.cutDirac D (L.plaquetteCurl α))) (x y : L.Site) (a b : S) :
    (D α)⁻¹ (x, a) (y, b) =
      Complex.exp (-I * (L.treePhase α x : ℂ)) *
        (L.cutDirac D (L.plaquetteCurl α))⁻¹ (x, a) (y, b) *
        Complex.exp (I * (L.treePhase α y : ℂ)) := by
  rw [L.propagator_eq_conj_cut hD α hinv, L.sitePhaseMatrix_conj_apply]

/-- Exact longitudinal phase separation of the lattice fermion propagator in Hodge variables
`L.hodgeEquiv (lam, f)`: the endpoint phase `exp (-I * (L.extendZero lam x - L.extendZero lam y))`
factors out cleanly from the purely flux-dependent propagator. -/
lemma propagator_apply_hodgeEquiv {S : Type*} [Fintype S] [DecidableEq S]
    {D : (L.Link → ℝ) → Matrix (L.Site × S) (L.Site × S) ℂ}
    (hD : L.IsGaugeCovariant D) (lam : L.ReducedSite → ℝ) (f : L.Plaquette → ℝ)
    (hinv : IsUnit (L.cutDirac D f)) (x y : L.Site) (a b : S) :
    (D (L.hodgeEquiv (lam, f)))⁻¹ (x, a) (y, b) =
      Complex.exp (-I * ((L.extendZero lam x : ℂ) - (L.extendZero lam y : ℂ))) *
        (Complex.exp (-I * (L.treePhase (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)) x : ℂ)) *
          (L.cutDirac D f)⁻¹ (x, a) (y, b) *
          Complex.exp
            (I * (L.treePhase (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)) y : ℂ))) := by
  have hd1 : L.plaquetteCurl (L.hodgeEquiv (lam, f)) = f := L.plaquetteCurl_hodgeEquiv lam f
  have hinv' : IsUnit (L.cutDirac D (L.plaquetteCurl (L.hodgeEquiv (lam, f)))) := by rwa [hd1]
  rw [L.propagator_apply_eq_conj_cut hD (L.hodgeEquiv (lam, f)) hinv' x y a b, hd1,
    L.treePhase_hodgeEquiv]
  simp only [Pi.add_apply, Complex.ofReal_add]
  have h1 : Complex.exp (-I * ((L.extendZero lam x : ℂ) +
        (L.treePhase (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)) x : ℂ))) =
      Complex.exp (-I * (L.extendZero lam x : ℂ)) *
        Complex.exp
          (-I * (L.treePhase (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)) x : ℂ)) := by
    rw [mul_add, Complex.exp_add]
  have h2 : Complex.exp (I * ((L.extendZero lam y : ℂ) +
        (L.treePhase (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)) y : ℂ))) =
      Complex.exp (I * (L.extendZero lam y : ℂ)) *
        Complex.exp
          (I * (L.treePhase (L.plaquetteCurlAdjoint (L.plaquetteGreen *ᵥ f)) y : ℂ)) := by
    rw [mul_add, Complex.exp_add]
  have h3 : Complex.exp (-I * ((L.extendZero lam x : ℂ) - (L.extendZero lam y : ℂ))) =
      Complex.exp (-I * (L.extendZero lam x : ℂ)) *
        Complex.exp (I * (L.extendZero lam y : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h1, h2, h3]
  ring

/-- Completing the square for a lattice fermion action with external spinor sources `etabar`, `eta`
and an invertible lattice Dirac operator `diracOp` on `L.Site × S`. -/
lemma fermionBilinear_complete_square {S : Type*} [Fintype S] [DecidableEq S]
    {diracOp : Matrix (L.Site × S) (L.Site × S) ℂ} (hinv : IsUnit diracOp)
    (psiBar psi etabar eta : L.Site × S → ℂ) :
    -(psiBar ⬝ᵥ (diracOp *ᵥ psi)) + (etabar ⬝ᵥ psi) + (psiBar ⬝ᵥ eta) =
      -((psiBar - etabar ᵥ* diracOp⁻¹) ⬝ᵥ (diracOp *ᵥ (psi - diracOp⁻¹ *ᵥ eta))) +
        (etabar ⬝ᵥ (diracOp⁻¹ *ᵥ eta)) := by
  have hdet : IsUnit diracOp.det := (Matrix.isUnit_iff_isUnit_det _).mp hinv
  have hR : diracOp * diracOp⁻¹ = 1 := Matrix.mul_nonsing_inv diracOp hdet
  have hL : diracOp⁻¹ * diracOp = 1 := Matrix.nonsing_inv_mul diracOp hdet
  have h1 : diracOp *ᵥ (psi - diracOp⁻¹ *ᵥ eta) = diracOp *ᵥ psi - eta := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have h2 : (etabar ᵥ* diracOp⁻¹) ⬝ᵥ (diracOp *ᵥ psi) = etabar ⬝ᵥ psi := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hL, Matrix.vecMul_one]
  have h3 : (etabar ᵥ* diracOp⁻¹) ⬝ᵥ eta = etabar ⬝ᵥ (diracOp⁻¹ *ᵥ eta) :=
    (Matrix.dotProduct_mulVec etabar diracOp⁻¹ eta).symm
  rw [h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, h3]
  ring

end

end LatticeQFT.OpenSquareLattice
