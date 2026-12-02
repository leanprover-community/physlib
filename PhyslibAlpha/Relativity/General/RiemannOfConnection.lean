/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Riemann curvature from connection coefficients

The mixed-index `(1, 3)` Riemann curvature tensor in `realLorentzTensor d` evaluated directly from
connection coefficients and their coordinate partial derivatives.

## i. Overview

In the commutator convention `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ`, the Riemann tensor of a linear
connection with coefficients `Γ^ρ_{νσ}` and partial derivatives `∂_μ Γ^ρ_{νσ}` has components
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`, assembled
into a mixed real Lorentz tensor `riemannOfConnection Γ dΓ : ℝT[d, .up, .down, .down, .down]`.
Antisymmetry in the last pair and the algebraic first Bianchi identity are stated in tensor index
notation.

## ii. Key results

- `riemannOfConnectionComp` : explicit component formula `R^ρ_{σμν}` indexed by `Fin 1 ⊕ Fin d`.
- `riemannOfConnection` : mixed-index `(1, 3)` Riemann curvature tensor
  `ℝT[d, .up, .down, .down, .down]` of an arbitrary linear connection.
- `riemannOfConnection_basis_repr_apply` : standard-basis components of `riemannOfConnection`.
- `riemannOfConnectionComp_congr` : congruence in the connection coefficients and required partial
  derivatives.
- `riemannOfConnection_skew_last` : antisymmetry in the last two curvature indices in tensor index
  notation.
- `riemannOfConnection_first_bianchi` : first (algebraic) Bianchi identity for torsion-free
  connection data in tensor index notation.
- `riemannOfConnection_zero` : vanishing curvature tensor for vanishing connection data.

## iii. Table of contents

- A. Curvature from explicit connection coefficients

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.5 &
  Ch. 13, Sec. 13.5. [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=82). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. Curvature from explicit connection coefficients

For a general affine connection `Γ^ρ_{νσ}` supplied with coordinate partial derivatives
`∂_μ Γ^ρ_{νσ}`, the mixed-index Riemann curvature tensor is assembled directly as a
`ℝT[d, .up, .down, .down, .down]` tensor without referring to a metric.

-/

/-- Component formula for the mixed-index Riemann curvature tensor of an arbitrary linear
connection `Γ^ρ_{νσ}` with coordinate partial derivatives `∂_α Γ^ρ_{νσ}`:
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemannOfConnectionComp {d : ℕ}
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  dΓ μ ρ ν σ - dΓ ν ρ μ σ
    + ∑ l, (Γ ρ μ l * Γ l ν σ - Γ ρ ν l * Γ l μ σ)

/-- The mixed-index `(1, 3)` Riemann curvature tensor of an arbitrary linear connection `Γ^ρ_{νσ}`
with coordinate partial derivatives `∂_α Γ^ρ_{νσ}`, represented in
`ℝT[d, .up, .down, .down, .down]`. Unlike `CoordinateMetric.riemann`, this metric-free expression
evaluates curvature directly from explicit connection coefficients and precomputed analytic
derivatives without differentiating a metric. -/
noncomputable def riemannOfConnection {d : ℕ}
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ) :
    ℝT[d, .up, .down, .down, .down] :=
  Tensor.ofComponents (S := realLorentzTensor d) ![.up, .down, .down, .down]
    fun b => riemannOfConnectionComp Γ dΓ (b 0) (b 1) (b 2) (b 3)

/-- Explicit component formula for `riemannOfConnectionComp`. -/
lemma riemannOfConnectionComp_formula {d : ℕ}
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    riemannOfConnectionComp Γ dΓ ρ σ μ ν =
      dΓ μ ρ ν σ - dΓ ν ρ μ σ
        + ∑ l, (Γ ρ μ l * Γ l ν σ - Γ ρ ν l * Γ l μ σ) :=
  rfl

/-- Standard-basis components of `riemannOfConnection`. -/
@[simp]
lemma riemannOfConnection_basis_repr_apply {d : ℕ}
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (b : ComponentIdx (S := realLorentzTensor d) ![.up, .down, .down, .down]) :
    (Tensor.basis _).repr (riemannOfConnection Γ dΓ) b =
      riemannOfConnectionComp Γ dΓ (b 0) (b 1) (b 2) (b 3) := by
  change Tensor.componentMap _ (Tensor.ofComponents _ _) b = _
  rw [Tensor.componentMap_ofComponents]

/-- `riemannOfConnectionComp` depends only on the connection coefficients and the two partial
derivatives `∂_μ Γ^ρ_{νσ}` and `∂_ν Γ^ρ_{μσ}`. -/
lemma riemannOfConnectionComp_congr {d : ℕ}
    {Γ Γ' : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ}
    {dΓ dΓ' : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ}
    (ρ σ μ ν : Fin 1 ⊕ Fin d)
    (hΓ : ∀ a b c, Γ a b c = Γ' a b c)
    (hd1 : dΓ μ ρ ν σ = dΓ' μ ρ ν σ) (hd2 : dΓ ν ρ μ σ = dΓ' ν ρ μ σ) :
    riemannOfConnectionComp Γ dΓ ρ σ μ ν = riemannOfConnectionComp Γ' dΓ' ρ σ μ ν := by
  rw [riemannOfConnectionComp_formula, riemannOfConnectionComp_formula, hd1, hd2]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hΓ ρ μ l, hΓ l ν σ, hΓ ρ ν l, hΓ l μ σ]

/-- Antisymmetry of `riemannOfConnectionComp` in its last two curvature indices:
`R^ρ_{σμν} = -R^ρ_{σνμ}`. -/
lemma riemannOfConnectionComp_skew_last {d : ℕ}
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    riemannOfConnectionComp Γ dΓ ρ σ μ ν = -riemannOfConnectionComp Γ dΓ ρ σ ν μ := by
  have hsum : (∑ l, (Γ ρ μ l * Γ l ν σ - Γ ρ ν l * Γ l μ σ)) =
      -(∑ l, (Γ ρ ν l * Γ l μ σ - Γ ρ μ l * Γ l ν σ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [riemannOfConnectionComp_formula, riemannOfConnectionComp_formula, hsum]
  ring

private lemma inv_perm_eq {n : ℕ} {c₁ c₂ : Fin n → Color} (f g : Fin n → Fin n)
    (hinj : ∀ a b : Fin n, f a = f b → a = b)
    (hfg : ∀ i : Fin n, f (g i) = i) {hf : IsReindexing c₁ c₂ f} (i : Fin n) :
    IsReindexing.inv f hf i = g i :=
  hinj _ _ (by rw [IsReindexing.inv_apply_apply f hf, hfg])

/-- Antisymmetry of `riemannOfConnection` in its last two curvature indices in tensor index
notation: `{riemannOfConnection Γ dΓ | ρ σ μ ν = -(riemannOfConnection Γ dΓ | ρ σ ν μ)}ᵀ`. -/
lemma riemannOfConnection_skew_last {d : ℕ}
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ) :
    {riemannOfConnection Γ dΓ | ρ σ μ ν = -(riemannOfConnection Γ dΓ | ρ σ ν μ)}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
    basisIdxCongr_const, Equiv.refl_apply, riemannOfConnection_basis_repr_apply]
  exact riemannOfConnectionComp_skew_last Γ dΓ (b 0) (b 1) (b 2) (b 3)

/-- First (algebraic) Bianchi identity `R^ρ_{σμν} + R^ρ_{μνσ} + R^ρ_{νσμ} = 0` for any
torsion-free connection whose coefficients and partial derivatives are symmetric in their lower two
indices. -/
lemma riemannOfConnectionComp_first_bianchi {d : ℕ}
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (ρ σ μ ν : Fin 1 ⊕ Fin d)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hdΓ : ∀ a k i j, dΓ a k i j = dΓ a k j i) :
    riemannOfConnectionComp Γ dΓ ρ σ μ ν + riemannOfConnectionComp Γ dΓ ρ μ ν σ +
      riemannOfConnectionComp Γ dΓ ρ ν σ μ = 0 := by
  rw [riemannOfConnectionComp_formula, riemannOfConnectionComp_formula,
    riemannOfConnectionComp_formula]
  rw [hdΓ ν ρ μ σ, hdΓ σ ρ ν μ, hdΓ μ ρ σ ν]
  have hsum :
      (∑ l, (Γ ρ μ l * Γ l ν σ - Γ ρ ν l * Γ l μ σ)) +
      (∑ l, (Γ ρ ν l * Γ l σ μ - Γ ρ σ l * Γ l ν μ)) +
      (∑ l, (Γ ρ σ l * Γ l μ ν - Γ ρ μ l * Γ l σ ν)) = 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hΓ l ν σ, hΓ l μ σ, hΓ l ν μ]
    ring
  linarith [hsum]

private lemma inv_cycle3 {c₁ c₂ : Fin 4 → Color} {hf : IsReindexing c₁ c₂ ![0, 3, 1, 2]}
    (i : Fin 4) : IsReindexing.inv ![0, 3, 1, 2] hf i = ![0, 2, 3, 1] i :=
  inv_perm_eq ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide) i

/-- First (algebraic) Bianchi identity in tensor index notation for any torsion-free connection:
`{riemannOfConnection Γ dΓ | ρ σ μ ν + riemannOfConnection Γ dΓ | ρ μ ν σ +
riemannOfConnection Γ dΓ | ρ ν σ μ}ᵀ = 0`. -/
lemma riemannOfConnection_first_bianchi {d : ℕ}
    (Γ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (dΓ : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hdΓ : ∀ a k i j, dΓ a k i j = dΓ a k j i) :
    {riemannOfConnection Γ dΓ | ρ σ μ ν + riemannOfConnection Γ dΓ | ρ μ ν σ +
      riemannOfConnection Γ dΓ | ρ ν σ μ}ᵀ = 0 := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [map_add, Finsupp.coe_add, Pi.add_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    permT_basis_repr_symm_apply, basisIdxCongr_const, Equiv.refl_apply,
    riemannOfConnection_basis_repr_apply]
  repeat rw [inv_cycle3]
  change riemannOfConnectionComp Γ dΓ (b 0) (b 1) (b 2) (b 3) +
    (riemannOfConnectionComp Γ dΓ (b 0) (b 2) (b 3) (b 1) +
      riemannOfConnectionComp Γ dΓ (b 0) (b 3) (b 1) (b 2)) = 0
  have hb := riemannOfConnectionComp_first_bianchi Γ dΓ (b 0) (b 1) (b 2) (b 3) hΓ hdΓ
  linarith [hb]

/-- Vanishing curvature components when both the connection coefficients and their partial
derivatives vanish. -/
@[simp]
lemma riemannOfConnectionComp_zero {d : ℕ} (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    riemannOfConnectionComp (fun _ _ _ => 0) (fun _ _ _ _ => 0) ρ σ μ ν = 0 := by
  rw [riemannOfConnectionComp_formula]
  simp

/-- Vanishing curvature tensor when both the connection coefficients and their partial derivatives
vanish. -/
@[simp]
lemma riemannOfConnection_zero {d : ℕ} :
    riemannOfConnection (d := d) (fun _ _ _ => 0) (fun _ _ _ _ => 0) = 0 := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp

end GeneralRelativity
