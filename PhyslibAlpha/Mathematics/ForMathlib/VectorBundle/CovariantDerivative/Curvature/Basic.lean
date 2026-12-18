/-
Copyright (c) 2026 Myeongjin Kang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
The PhyslibAlpha port is released under Apache 2.0 as described in LICENSE.
The original MIT notice and permission terms follow.
Authors: Myeongjin Kang, Matteo Cipollina

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.VectorBundle.CovariantDerivative.Local
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiffMFDeriv

/-!
# Curvature of a covariant derivative

The curvature of a covariant derivative `∇` on a vector bundle `V` is the commutator
`R(X, Y)σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ`.

## i. Overview

It is alternating in the two direction fields.
At a point it is additive and linear over functions in each argument: in the directions for
differentiable fields and functions, in the section for a `C²` section and a `C²` function. This
makes it a tensor, `CovariantDerivative.curvatureTensor`.

* `CovariantDerivative.curvature X Y σ`: `∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ`.

**Conventions**

* `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]` is the sign of Kobayashi–Nomizu (Chapter III,
  Theorem 5.1) and of Lang (Chapter IX, §1). It is the negative of O'Neill's curvature
  `R_{XY} = ∇_[X, Y] - [∇_X, ∇_Y]` (Lemma 3.35): `R = -R^{O'Neill}`, so O'Neill's formulas for
  `R` and its components change sign (his Remark 3.55).
* Ricci, scalar and sectional curvature are O'Neill's, with his signs. Ricci curvature
  `Ric(u, v) = tr (w ↦ R(w, u)v)` (`CovariantDerivative.ricci`) is his `Ric` (Definition 3.51,
  Lemma 3.52), scalar curvature (`CovariantDerivative.scalarCurvature`) is his `S`
  (Definition 3.53), and sectional curvature `⟪R(v, w)w, v⟫ / Q(v, w)`
  (`CovariantDerivative.sectionalCurvature`) is his `K` (Lemma 3.39). The Einstein tensor
  `Ric - (scal / 2) g` is his `G` (Definition 12.1). Constant curvature `K` reads
  `R(u, v)w = K (⟪v, w⟫ u - ⟪u, w⟫ v)` (his Corollary 3.43, with the sign of `R` changed), and
  the round unit `n`-sphere has `K = 1` and `scal = n (n - 1)`
  (`PseudoRiemannian.hasConstantCurvature_pseudoLeviCivitaConnection_sphere`,
  `PseudoRiemannian.scalarCurvature_pseudoLeviCivitaConnection_sphere`).
* The Laplacian is `Δf = div (grad f)` (`PseudoRiemannian.laplacian`, from
  `CovariantDerivative.divergence` and `PseudoRiemannian.gradient`), O'Neill's Definition 3.50.
  The geometer's Laplacian is its negative.
* A Lorentzian metric has coindex `1`: signature `(+, -, …, -)`, "mostly minus"
  (`PseudoRiemannian.IsLorentzian`). O'Neill uses the signature `(-, +, …, +)`; his statements
  transfer to these by `g ↦ -g`.

**Implementation notes**

The commutator needs no metric and no regularity, over any nontrivially normed field. Its
tensoriality is proved for a `C¹` connection on a `C²` bundle over a finite-dimensional Hausdorff
`C²` manifold with corners, where O'Neill and Kobayashi–Nomizu work on smooth manifolds without
boundary.

## ii. Key results

* `CovariantDerivative.curvature_swap`, `CovariantDerivative.curvature_self`: alternation.
* `CovariantDerivative.curvature_smul_left`, `CovariantDerivative.curvature_add_left`,
  `CovariantDerivative.curvature_smul_right`, `CovariantDerivative.curvature_add_right`,
  `CovariantDerivative.curvature_add_section`, `CovariantDerivative.curvature_smul_section`:
  tensoriality at a point.

## iii. Table of contents

- A. Curvature of a covariant derivative

## iv. References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3.
* Shoshichi Kobayashi and Katsumi Nomizu, *Foundations of Differential Geometry*, Volume I,
  Interscience (1963), Chapter III.
* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter IX.
-/

/-!
## A. Curvature of a covariant derivative
-/

public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology


namespace CovariantDerivative

section Algebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V]
  (cov : CovariantDerivative I F V)

@[expose] public section

/-- The commutator of covariant derivatives, corrected by the Lie bracket:
`R(X, Y)σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ`, the negative of O'Neill's `R_{XY}`
(Lemma 3.35). -/
noncomputable def curvature (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    Π x : M, V x :=
  fun x ↦ cov (fun y ↦ cov σ y (Y y)) x (X x) -
    cov (fun y ↦ cov σ y (X y)) x (Y x) - cov σ x (VectorField.mlieBracket I X Y x)

end

lemma curvature_apply (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) :
    cov.curvature X Y σ x = cov (fun y ↦ cov σ y (Y y)) x (X x) -
      cov (fun y ↦ cov σ y (X y)) x (Y x) - cov σ x (VectorField.mlieBracket I X Y x) :=
  rfl

/-- Alternation is algebraic and requires no regularity of the inputs. -/
lemma curvature_swap (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    cov.curvature X Y σ = -cov.curvature Y X σ := by
  funext x
  rw [Pi.neg_apply, curvature_apply, curvature_apply, VectorField.mlieBracket_swap_apply,
    map_neg]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]

lemma curvature_swap_apply (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) :
    cov.curvature X Y σ x = -cov.curvature Y X σ x := by
  rw [curvature_swap]
  rfl

@[simp]
lemma curvature_self (X : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    cov.curvature X X σ = 0 := by
  funext x
  simp [curvature]

end Algebra

section Tensoriality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]
  {X X' Y Y' : Π x : M, TangentSpace I x} {σ σ' : Π x : M, V x} {f : M → ℝ} {x : M}

/-- Applying the derivative of a `C²` section to a differentiable vector field is differentiable. -/
lemma mdifferentiableAt_apply (hσ : CMDiffAt 2 (T% σ) x)
    (hX : MDiffAt (T% X) x) : MDiffAt (T% (fun y ↦ cov σ y (X y))) x := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  have hcov := cov.contMDiffAt (n := 1) hσ
    (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  exact MDifferentiableAt.clm_bundle_apply (b := id)
    (hcov.mdifferentiableAt one_ne_zero) hX

/-- Derivatives of a scalar coefficient cancel against the corresponding Lie bracket term. -/
lemma curvature_smul_left (hf : MDiffAt f x) (hX : MDiffAt (T% X) x)
    (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature (f • X) Y σ x = f x • cov.curvature X Y σ x := by
  have hsection : (fun y ↦ cov σ y ((f • X) y)) = f • fun y ↦ cov σ y (X y) := by
    funext y
    simp
  rw [curvature_apply, curvature_apply, hsection,
    cov.isCovariantDerivativeOnUniv.leibniz (cov.mdifferentiableAt_apply hσ hX) hf,
    VectorField.mlieBracket_smul_left hf hX]
  simp only [Pi.smul_apply', map_smul, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    neg_smul, map_add, map_neg]
  module

lemma curvature_add_left (hX : MDiffAt (T% X) x) (hX' : MDiffAt (T% X') x)
    (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature (X + X') Y σ x = cov.curvature X Y σ x + cov.curvature X' Y σ x := by
  have hsection : (fun y ↦ cov σ y ((X + X') y)) =
      (fun y ↦ cov σ y (X y)) + fun y ↦ cov σ y (X' y) := by
    funext y
    simp
  rw [curvature_apply, curvature_apply, curvature_apply, hsection,
    cov.isCovariantDerivativeOnUniv.add (cov.mdifferentiableAt_apply hσ hX)
      (cov.mdifferentiableAt_apply hσ hX'), VectorField.mlieBracket_add_left hX hX']
  simp only [Pi.add_apply, map_add, add_apply]
  module

lemma curvature_smul_right (hf : MDiffAt f x) (hY : MDiffAt (T% Y) x)
    (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature X (f • Y) σ x = f x • cov.curvature X Y σ x := by
  rw [curvature_swap_apply, curvature_smul_left cov hf hY hσ,
    curvature_swap_apply cov Y X]
  simp

lemma curvature_add_right (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x)
    (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature X (Y + Y') σ x = cov.curvature X Y σ x + cov.curvature X Y' σ x := by
  rw [curvature_swap_apply, curvature_add_left cov hY hY' hσ,
    curvature_swap_apply cov Y X, curvature_swap_apply cov Y' X]
  simp only [neg_add_rev, neg_neg, add_comm]

/-- The commutator is additive in the differentiated section on `C²` germs. -/
lemma curvature_add_section (hσ : CMDiffAt 2 (T% σ) x) (hσ' : CMDiffAt 2 (T% σ') x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.curvature X Y (σ + σ') x = cov.curvature X Y σ x + cov.curvature X Y σ' x := by
  have eventually_mdiff (τ : Π y : M, V y) (hτ : CMDiffAt 2 (T% τ) x) :
      ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y := by
    obtain ⟨u, hu, hτu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hτ
    filter_upwards [interior_mem_nhds.mpr hu] with y hy
    exact (((hτu.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt two_ne_zero
  have hinner (W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
      cov (fun y ↦ cov (σ + σ') y (W y)) x =
        cov (fun y ↦ cov σ y (W y)) x + cov (fun y ↦ cov σ' y (W y)) x := by
    rw [← cov.isCovariantDerivativeOnUniv.add (cov.mdifferentiableAt_apply hσ hW)
      (cov.mdifferentiableAt_apply hσ' hW)]
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply (hσ.add_section hσ') hW)
      (mdifferentiableAt_add_section (cov.mdifferentiableAt_apply hσ hW)
        (cov.mdifferentiableAt_apply hσ' hW)) univ_mem
    filter_upwards [eventually_mdiff σ hσ, eventually_mdiff σ' hσ'] with y hy hy'
    rw [cov.isCovariantDerivativeOnUniv.add hy hy']
    rfl
  rw [curvature_apply, curvature_apply, curvature_apply, hinner Y hY, hinner X hX,
    cov.isCovariantDerivativeOnUniv.add (hσ.mdifferentiableAt two_ne_zero)
      (hσ'.mdifferentiableAt two_ne_zero)]
  simp only [add_apply]
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]

/-- The second derivatives of a scalar coefficient cancel by the bracket derivation identity. -/
lemma curvature_smul_section (hf : CMDiffAt 2 f x) (hσ : CMDiffAt 2 (T% σ) x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.curvature X Y (f • σ) x = f x • cov.curvature X Y σ x := by
  have hfd : ∀ᶠ y in 𝓝 x, MDiffAt f y := by
    obtain ⟨u, hu, hfu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hf
    filter_upwards [interior_mem_nhds.mpr hu] with y hy
    exact (((hfu.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt two_ne_zero
  have hσd : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y := by
    obtain ⟨u, hu, hσu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hσ
    filter_upwards [interior_mem_nhds.mpr hu] with y hy
    exact (((hσu.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt two_ne_zero
  have hfx := hf.mdifferentiableAt two_ne_zero
  have hσx := hσ.mdifferentiableAt two_ne_zero
  have hinner (W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
      cov (fun y ↦ cov (f • σ) y (W y)) x =
        f x • cov (fun y ↦ cov σ y (W y)) x + (d% f x).smulRight (cov σ x (W x)) +
        (d% f x (W x) • cov σ x +
          (d% (fun y ↦ d% f y (W y)) x).smulRight (σ x)) := by
    have hD := cov.mdifferentiableAt_apply hσ hW
    have hg := hf.mdifferentiableAt_mvfderiv hW
    calc
      _ = cov (f • (fun y ↦ cov σ y (W y)) +
          (fun y ↦ d% f y (W y)) • σ) x := by
        apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (cov.mdifferentiableAt_apply (hf.smul_section hσ) hW)
          (mdifferentiableAt_add_section (hfx.smul_section hD) (hg.smul_section hσx))
          univ_mem
        filter_upwards [hfd, hσd] with y hfy hσy
        rw [cov.isCovariantDerivativeOnUniv.leibniz hσy hfy]
        rfl
      _ = _ := by
        rw [cov.isCovariantDerivativeOnUniv.add (hfx.smul_section hD)
          (hg.smul_section hσx), cov.isCovariantDerivativeOnUniv.leibniz hD hfx,
          cov.isCovariantDerivativeOnUniv.leibniz hσx hg]
  rw [curvature_apply, curvature_apply, hinner Y hY, hinner X hX,
    cov.isCovariantDerivativeOnUniv.leibniz hσx hfx]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [VectorField.mvfderiv_mlieBracket hf hX hY]
  module

end Tensoriality

end CovariantDerivative
