/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
import PhyslibAlpha.Relativity.General.Riemann.Basic
import Mathlib.Tactic.Ring

/-!

# Covariant coordinate Riemann curvature

Lowering the first index of the coordinate Riemann tensor with the metric and deriving its full
covariant symmetry relations from metric regularity.

## i. Overview

Curvature is most useful with all four indices down: the metric lowers the mixed components
`R^α_{σμν}` to the covariant `R_{ρσμν} = g_{ρα} R^α_{σμν}`, the form that enters geodesic
deviation, gravitational wave equations and the algebraic classification of spacetimes. The
covariant tensor automatically inherits antisymmetry in the last index pair and the first
(algebraic) Bianchi identity. For a `C²` metric evaluated in the interior of
the regular domain, Schwarz mixed-derivative symmetry of `∂_μ ∂_ν g_{ασ}` yields first-pair
antisymmetry `R_{ρσμν} = -R_{σρμν}`, and the cyclic Bianchi identity then implies pair-exchange
symmetry `R_{ρσμν} = R_{μνρσ}`. For a locally constant metric, the covariant curvature tensor
vanishes identically.

## ii. Key results

- `CoordinateMetric.covariantRiemann` : covariant `(0, 4)` coordinate Riemann tensor obtained by
  contracting `g_{ρα}` with `R^α_{σμν}`.
- `CoordinateMetric.covariantRiemann_skew_first`, `CoordinateMetric.covariantRiemann_pair_symm` :
  first-pair antisymmetry and pair-exchange symmetry for regular `C²` metrics.
- `CoordinateMetric.covariantRiemannComp_eq_gComp_mul_of_diagonal`,
  `CoordinateMetric.sum_ginvComp_mul_covariantRiemannComp_of_diagonal` : lowering and raising
  collapse to the diagonal term for a diagonal metric.
- `CoordinateMetric.riemannComp_eq_sum_ginvComp_covariantRiemannComp` : raising the first index
  of the curvature with the inverse metric, `R^ρ_{σμν} = ∑ λ, g^{ρλ} R_{λσμν}`.
- `CoordinateMetric.covariantRiemann_first_bianchi` : first (algebraic) Bianchi identity.
- `CoordinateMetric.covariantRiemann_const` : vanishing covariant curvature tensor for a locally
  constant metric.

## iii. Table of contents

- A. Covariant coordinate Riemann curvature
  - A.1. First-pair antisymmetry and pair symmetry

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. Covariant coordinate Riemann curvature

Contracting the mixed curvature tensor `R^α_{σμν}` against `g_{ρα}` produces the covariant
`(0, 4)` curvature tensor `R_{ρσμν}`, directly inheriting last-pair antisymmetry and the first
Bianchi identity.

-/

/-- Covariant `(0, 4)` coordinate Riemann curvature tensor obtained by lowering the first index
with the metric: `R_{ρσμν} = g_{ρα} R^α_{σμν}`. -/
noncomputable def covariantRiemann {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    ℝT[d, .down, .down, .down, .down] :=
  permT id (IsReindexing.auto) {C.g x | ρ α ⊗ C.riemann x | α σ μ ν}ᵀ

/-- Standard-basis component formula for the covariant coordinate Riemann curvature:
`R_{ρσμν} = ∑ a, g_{ρa} R^a_{σμν}`. -/
noncomputable def covariantRiemannComp {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ a, C.gComp x ρ a * C.riemannComp x a σ μ ν

/-- Explicit contraction formula for `covariantRiemannComp`. -/
lemma covariantRiemannComp_formula {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.covariantRiemannComp x ρ σ μ ν = ∑ a, C.gComp x ρ a * C.riemannComp x a σ μ ν :=
  rfl

/-- For a diagonal metric the lowering sum keeps only its own index, so the covariant
component is `g_{ρρ} R^ρ_{σμν}`. -/
lemma covariantRiemannComp_eq_gComp_mul_of_diagonal {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d)
    (hdiag : ∀ i j, i ≠ j → C.gComp x i j = 0) :
    C.covariantRiemannComp x ρ σ μ ν = C.gComp x ρ ρ * C.riemannComp x ρ σ μ ν := by
  rw [covariantRiemannComp_formula, Finset.sum_eq_single ρ]
  · intro b _ hb
    rw [hdiag ρ b (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ ρ) h

/-- Contracting the covariant components against four inverse-metric slots of a diagonal
metric keeps only the diagonal term. -/
lemma sum_ginvComp_mul_covariantRiemannComp_of_diagonal {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (a b c e : Fin 1 ⊕ Fin d)
    (hdiag : ∀ i j, i ≠ j → C.ginvComp x i j = 0) :
    (∑ α : Fin 1 ⊕ Fin d, ∑ β : Fin 1 ⊕ Fin d, ∑ γ : Fin 1 ⊕ Fin d,
        ∑ δ : Fin 1 ⊕ Fin d,
          C.ginvComp x a α * C.ginvComp x b β * C.ginvComp x c γ * C.ginvComp x e δ *
            C.covariantRiemannComp x α β γ δ) =
      C.ginvComp x a a * C.ginvComp x b b * C.ginvComp x c c * C.ginvComp x e e *
        C.covariantRiemannComp x a b c e := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single e]
        · intro f _ hf
          rw [hdiag e f (Ne.symm hf)]
          simp
        · intro h
          exact absurd (Finset.mem_univ e) h
      · intro f _ hf
        rw [hdiag c f (Ne.symm hf)]
        simp
      · intro h
        exact absurd (Finset.mem_univ c) h
    · intro f _ hf
      rw [hdiag b f (Ne.symm hf)]
      simp
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro f _ hf
    rw [hdiag a f (Ne.symm hf)]
    simp
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Raising the first index of the covariant curvature with the inverse metric recovers the mixed
components: `R^ρ_{σμν} = ∑ λ, g^{ρλ} R_{λσμν}`. -/
lemma riemannComp_eq_sum_ginvComp_covariantRiemannComp {d : ℕ} (C : CoordinateMetric d)
    {x : SpaceTime d} (hx : x ∈ C.domain) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.riemannComp x ρ σ μ ν =
      ∑ l, C.ginvComp x ρ l * C.covariantRiemannComp x l σ μ ν := by
  simp only [covariantRiemannComp_formula]
  exact (C.contract_ginvComp_gComp hx ρ (fun a => C.riemannComp x a σ μ ν)).symm

/-- Standard-basis components of `covariantRiemann` equal `covariantRiemannComp`. -/
@[simp]
lemma covariantRiemann_basis_repr_apply {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (b : ComponentIdx (S := realLorentzTensor d) ![.down, .down, .down, .down]) :
    (Tensor.basis _).repr (C.covariantRiemann x) b =
      C.covariantRiemannComp x (b 0) (b 1) (b 2) (b 3) := by
  simp only [covariantRiemann, covariantRiemannComp, permT_basis_repr_symm_apply,
    contrT_basis_repr_apply_eq_fin, prodT_basis_repr_apply, basisIdxCongr_const, Equiv.refl_apply,
    C.g_basis_repr_apply, C.riemann_basis_repr_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rfl

/-- Antisymmetry of the covariant coordinate Riemann components in the last index pair,
`R_{ρσμν} = -R_{ρσνμ}`. -/
lemma covariantRiemannComp_skew_last {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.covariantRiemannComp x ρ σ μ ν = -C.covariantRiemannComp x ρ σ ν μ := by
  rw [covariantRiemannComp_formula, covariantRiemannComp_formula, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [C.riemannComp_skew_last]
  ring

/-- Antisymmetry of the covariant coordinate Riemann tensor in its last index pair,
`R_{ρσμν} = -R_{ρσνμ}`. -/
lemma covariantRiemann_skew_last {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    {C.covariantRiemann x | ρ σ μ ν = -(C.covariantRiemann x | ρ σ ν μ)}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, map_neg, FunLike.coe_neg, Pi.neg_apply,
    basisIdxCongr_const, Equiv.refl_apply, covariantRiemann_basis_repr_apply]
  exact C.covariantRiemannComp_skew_last x (b 0) (b 1) (b 2) (b 3)

/-- Algebraic first Bianchi identity for the covariant coordinate Riemann components,
`R_{ασμν} + R_{αμνσ} + R_{ανσμ} = 0`. -/
lemma covariantRiemannComp_first_bianchi {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (α σ μ ν : Fin 1 ⊕ Fin d) :
    C.covariantRiemannComp x α σ μ ν + C.covariantRiemannComp x α μ ν σ +
      C.covariantRiemannComp x α ν σ μ = 0 := by
  rw [covariantRiemannComp_formula, covariantRiemannComp_formula, covariantRiemannComp_formula,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hb := C.riemannComp_first_bianchi x a σ μ ν
  rw [← mul_add, ← mul_add, hb, mul_zero]

/-- Algebraic first Bianchi identity for the covariant coordinate Riemann tensor,
`R_{ρσμν} + R_{ρμνσ} + R_{ρνσμ} = 0`. -/
lemma covariantRiemann_first_bianchi {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    {C.covariantRiemann x | ρ σ μ ν + C.covariantRiemann x | ρ μ ν σ +
      C.covariantRiemann x | ρ ν σ μ}ᵀ = 0 := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [map_add, FunLike.coe_add, Pi.add_apply, map_zero, FunLike.coe_zero, Pi.zero_apply,
    permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    covariantRiemann_basis_repr_apply]
  repeat rw [IsReindexing.inv_cycle_last_three_eq]
  rw [← add_assoc]
  exact C.covariantRiemannComp_first_bianchi x (b 0) (b 1) (b 2) (b 3)

/-- A locally constant metric has vanishing covariant curvature components. -/
lemma covariantRiemannComp_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.covariantRiemannComp x ρ σ μ ν = 0 := by
  rw [covariantRiemannComp_formula]
  simp [C.riemannComp_const x hg]

/-- A locally constant metric has vanishing covariant curvature tensor. -/
lemma covariantRiemann_const {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.covariantRiemann x = 0 := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp [C.covariantRiemannComp_const x hg]

/-!

### A.1. First-pair antisymmetry and pair symmetry

Differentiating the metric-compatibility relation once more expresses `∂_p ∂_q g_{ασ}` in terms of
Christoffel derivatives and quadratic products; the symmetric quadratic cross-terms cancel in
`∂_μ ∂_ν g_{ασ} - ∂_ν ∂_μ g_{ασ} = R_{ασμν} + R_{σαμν}`, so Schwarz symmetry yields first-pair
antisymmetry and pair-exchange symmetry follows from the algebraic first Bianchi identity.

-/

/-- Swap the order of a double finite sum after moving the weight `w` to the outer sum. -/
private lemma sum_swap {d : ℕ} (w : (Fin 1 ⊕ Fin d) → ℝ)
    (A B : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ) :
    (∑ β, ∑ γ, A β γ * B γ β * w γ) = ∑ β, w β * ∑ γ, B β γ * A γ β := by
  rw [Finset.sum_comm (β := ℝ)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by ring

/-- Swap the order of a double finite sum whose weight is a symmetric metric component. -/
private lemma sum_cross {d : ℕ} {C : CoordinateMetric d} {x : SpaceTime d}
    (A B : (Fin 1 ⊕ Fin d) → ℝ) :
    (∑ β, ∑ γ, A β * B γ * C.gComp x β γ) =
      ∑ β, ∑ γ, B β * A γ * C.gComp x γ β := by
  rw [Finset.sum_comm (β := ℝ)]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by
    rw [C.gComp_symm x γ β]; ring

/-- The symmetric sum `R_{ασμν} + R_{σαμν}` equals the commutator
`∂_μ ∂_ν g_{ασ} - ∂_ν ∂_μ g_{ασ}` of second spacetime partial derivatives of the metric. -/
lemma covariantRiemannComp_add_swap_eq_comm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (α σ μ ν : Fin 1 ⊕ Fin d) :
    C.covariantRiemannComp x α σ μ ν + C.covariantRiemannComp x σ α μ ν =
      ∂_ μ (∂_ ν (fun z => C.gComp z α σ)) x -
        ∂_ ν (∂_ μ (fun z => C.gComp z α σ)) x := by
  rw [C.deriv_deriv_g hdom hgC2 α σ μ ν,
    C.deriv_deriv_g hdom hgC2 α σ ν μ,
    sum_cross (fun β => C.christoffel x β ν α) (fun γ => C.christoffel x γ μ σ),
    sum_cross (fun β => C.christoffel x β μ α) (fun γ => C.christoffel x γ ν σ)]
  have hs_sym : ∀ γ, C.gComp x γ σ = C.gComp x σ γ := fun γ => C.gComp_symm x γ σ
  simp_rw [hs_sym]
  rw [sum_swap (fun β => C.gComp x σ β) (fun β γ => C.christoffel x β ν α)
    (fun γ β => C.christoffel x γ μ β),
    sum_swap (fun β => C.gComp x σ β) (fun β γ => C.christoffel x β μ α)
    (fun γ β => C.christoffel x γ ν β),
    sum_swap (fun β => C.gComp x α β) (fun β γ => C.christoffel x β ν σ)
    (fun γ β => C.christoffel x γ μ β),
    sum_swap (fun β => C.gComp x α β) (fun β γ => C.christoffel x β μ σ)
    (fun γ β => C.christoffel x γ ν β)]
  rw [covariantRiemannComp_formula, covariantRiemannComp_formula]
  simp_rw [C.riemannComp_formula, Finset.sum_sub_distrib, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (C.gComp x _ _)]
  ring

/-- Antisymmetry of the covariant coordinate Riemann components in their first index pair
(`R_{ασμν} = -R_{σαμν}`), derived from Schwarz mixed-derivative symmetry on a `C²` metric field
in the interior of the regular domain. -/
lemma covariantRiemannComp_skew_first {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (α σ μ ν : Fin 1 ⊕ Fin d) :
    C.covariantRiemannComp x α σ μ ν = -C.covariantRiemannComp x σ α μ ν := by
  have hcomm : ∂_ μ (∂_ ν (fun z => C.gComp z α σ)) x -
      ∂_ ν (∂_ μ (fun z => C.gComp z α σ)) x = 0 := by
    rw [SpaceTime.deriv_commute_apply μ ν (hgC2 α σ)]; ring
  have hadd := C.covariantRiemannComp_add_swap_eq_comm hdom hgC2 α σ μ ν
  rw [hcomm] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

/-- Antisymmetry of the covariant coordinate Riemann tensor in its first index pair,
`R_{ρσμν} = -R_{σρμν}`, for a regular `C²` metric. -/
lemma covariantRiemann_skew_first {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    {C.covariantRiemann x | ρ σ μ ν = -(C.covariantRiemann x | σ ρ μ ν)}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, map_neg, FunLike.coe_neg, Pi.neg_apply,
    basisIdxCongr_const, Equiv.refl_apply, covariantRiemann_basis_repr_apply]
  exact C.covariantRiemannComp_skew_first hdom hgC2 (b 0) (b 1) (b 2) (b 3)

/-- Pair-exchange symmetry `R_{ρσμν} = R_{μνρσ}` of the covariant coordinate Riemann tensor for a
regular `C²` metric. -/
lemma covariantRiemann_pair_symm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    {C.covariantRiemann x | ρ σ μ ν = C.covariantRiemann x | μ ν ρ σ}ᵀ :=
  RiemannTensor.pair_symm_of_skew (C.covariantRiemann x)
    (C.covariantRiemann_skew_first hdom hgC2)
    (C.covariantRiemann_skew_last x)
    (C.covariantRiemann_first_bianchi x)

/-- Pair-exchange symmetry of the covariant curvature in components: `R_{ρσμν} = R_{μνρσ}` for a
regular `C²` metric. -/
lemma covariantRiemannComp_pair_symm {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.covariantRiemannComp x ρ σ μ ν = C.covariantRiemannComp x μ ν ρ σ := by
  have h := RiemannTensor.basis_repr_pair_symm (C.covariantRiemann x)
    (C.covariantRiemann_pair_symm hdom hgC2) ρ σ μ ν
  simpa [C.covariantRiemann_basis_repr_apply] using h

end CoordinateMetric

end GeneralRelativity
