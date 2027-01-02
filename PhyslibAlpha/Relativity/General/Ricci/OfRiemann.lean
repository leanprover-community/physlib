/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Relativity.General.Riemann.Basic
public import PhyslibAlpha.Relativity.General.Ricci.Basic
public import Physlib.Relativity.Tensors.Reindexing

/-!

# Ricci tensor from the Riemann tensor

Contraction of the covariant Riemann tensor against an inverse metric to form the Ricci components.

## i. Overview

The Ricci tensor is the trace of the Riemann tensor, `Ric_{σν} = g^{kl} R_{kσlν}`. Written this
way it needs only the covariant curvature of `Riemann/Basic.lean` and the contravariant metric
components. The contraction is symmetric because the Riemann tensor is symmetric under exchange
of its index pairs and the inverse metric is symmetric; it reduces to a single sum when the inverse
metric is diagonal, and it vanishes for the flat Riemann tensor.

## ii. Key results

- `ricciOfRiemannComp` : Ricci components `Ric_{σν} = ∑ k l, g^{kl} R_{kσlν}`.
- `ricciOfRiemannComp_symm` : symmetry `Ric_{σν} = Ric_{νσ}` for a symmetric inverse metric.
- `ricciOfRiemannComp_eq_diag` : reduction to one sum for a diagonal inverse metric.
- `ricciOfRiemannComp_flat` : the flat Riemann tensor gives a vanishing Ricci tensor.
- `ricciTensorOfRiemannTensor_swap` : the rank-two swap `![1, 0]` of the tensor, the component
  symmetry `Ric_{σν} = Ric_{νσ}`.
- `ricciTensorOfRiemann` : the Ricci tensor packaged as a `RicciTensor`, with
  `ricciTensorOfRiemann_comp` identifying its components with `ricciOfRiemannComp` and
  `ricciTensorOfRiemann_tensor` its underlying tensor with `ricciTensorOfRiemannTensor`.

## iii. Table of contents

- A. Contraction of the Riemann tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. Contraction of the Riemann tensor

Contracting the first and third indices of `R_{ρσμν}` against the contravariant metric gives the
Ricci components `Ric_{σν}`.

-/

/-- Ricci components `Ric_{σν} = ∑ k l, g^{kl} R_{kσlν}` from the covariant Riemann tensor and the
contravariant metric components. -/
noncomputable def ricciOfRiemannComp {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (R : RiemannTensor d) (σ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ k, ∑ l, ginv k l * R.component k σ l ν

/-- The Ricci components as the double sum `∑ k l, g^{kl} R_{kσlν}` against the inverse metric. -/
lemma ricciOfRiemannComp_def {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (R : RiemannTensor d) (σ ν : Fin 1 ⊕ Fin d) :
    ricciOfRiemannComp ginv R σ ν = ∑ k, ∑ l, ginv k l * R.component k σ l ν := rfl

/-- The Riemann contraction is symmetric in its two free indices when the inverse metric is
symmetric: `Ric_{σν} = Ric_{νσ}`. -/
lemma ricciOfRiemannComp_symm {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) (σ ν : Fin 1 ⊕ Fin d) :
    ricciOfRiemannComp ginv R σ ν = ricciOfRiemannComp ginv R ν σ := by
  simp only [ricciOfRiemannComp_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hginv l k, R.component_pair_symm l σ k ν]

/-- The all-covariant Ricci tensor of a Riemann tensor and an inverse metric, with components
`Ric_{σν} = ∑ k l, g^{kl} R_{kσlν}`. -/
noncomputable def ricciTensorOfRiemannTensor {d : ℕ}
    (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (R : RiemannTensor d) :
    ℝT[d, .down, .down] :=
  ∑ b : ComponentIdx (S := realLorentzTensor d) ![Color.down, Color.down],
    ricciOfRiemannComp ginv R (b 0) (b 1) •
      Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down] b

/-- The components of the all-covariant Ricci tensor are the Ricci components
`ricciOfRiemannComp`. -/
lemma ricciTensorOfRiemannTensor_basis_repr {d : ℕ}
    (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (R : RiemannTensor d)
    (b : ComponentIdx (S := realLorentzTensor d) ![Color.down, Color.down]) :
    (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr
        (ricciTensorOfRiemannTensor ginv R) b = ricciOfRiemannComp ginv R (b 0) (b 1) := by
  rw [ricciTensorOfRiemannTensor,
    (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr_sum_self]

/-- The Ricci components are symmetric, `Ric_{σν} = Ric_{νσ}`: exchanging the two lower indices
leaves the all-covariant Ricci tensor unchanged. -/
lemma ricciTensorOfRiemannTensor_swap {d : ℕ}
    (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) :
    ricciTensorOfRiemannTensor ginv R =
      permT ![1, 0]
        (IsReindexing.swap_of_eq (c := ![Color.down, Color.down])
          (c1 := ![Color.down, Color.down]) rfl rfl)
        (ricciTensorOfRiemannTensor ginv R) := by
  apply (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr.injective
  ext b
  rw [permT_basis_repr_symm_apply (σ := ![1, 0])
      (h := IsReindexing.swap_of_eq (c := ![Color.down, Color.down])
        (c1 := ![Color.down, Color.down]) rfl rfl),
    ricciTensorOfRiemannTensor_basis_repr, ricciTensorOfRiemannTensor_basis_repr]
  simp only [basisIdxCongr_const, Equiv.refl_apply]
  rw [IsReindexing.inv_swap_two_eq, IsReindexing.inv_swap_two_eq]
  simpa using (ricciOfRiemannComp_symm ginv hginv R (b 1) (b 0)).symm

/-- The Ricci tensor of a symmetric inverse metric contracted with a Riemann tensor, carrying the
symmetry `Ric_{σν} = Ric_{νσ}` as a field. -/
noncomputable def ricciTensorOfRiemann {d : ℕ}
    (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) : RicciTensor d where
  tensor := ricciTensorOfRiemannTensor ginv R
  symm := ricciTensorOfRiemannTensor_swap ginv hginv R

/-- The components of `ricciTensorOfRiemann` are the Ricci components `ricciOfRiemannComp`. -/
lemma ricciTensorOfRiemann_comp {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) (σ ν : Fin 1 ⊕ Fin d) :
    (ricciTensorOfRiemann ginv hginv R).comp σ ν = ricciOfRiemannComp ginv R σ ν := by
  simpa [RicciTensor.comp, ricciTensorOfRiemann] using
    ricciTensorOfRiemannTensor_basis_repr ginv R ![σ, ν]

/-- The underlying tensor of the packaged Ricci tensor is `ricciTensorOfRiemannTensor`; its
symmetry is the only extra information the packaging adds. -/
lemma ricciTensorOfRiemann_tensor {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) :
    (ricciTensorOfRiemann ginv hginv R).tensor = ricciTensorOfRiemannTensor ginv R := rfl

/-- For a diagonal inverse metric (`g^{kl} = 0` for `k ≠ l`) the contraction reduces to the single
sum `∑ k, g^{kk} R_{kσkν}`. -/
lemma ricciOfRiemannComp_eq_diag {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hdiag : ∀ k l, k ≠ l → ginv k l = 0) (R : RiemannTensor d)
    (σ ν : Fin 1 ⊕ Fin d) :
    ricciOfRiemannComp ginv R σ ν = ∑ k, ginv k k * R.component k σ k ν := by
  simp only [ricciOfRiemannComp_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · intro l _ hlk
    rw [hdiag k l hlk.symm, zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The flat Riemann tensor gives a vanishing Ricci tensor. -/
@[simp]
lemma ricciOfRiemannComp_flat {d : ℕ} (ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (σ ν : Fin 1 ⊕ Fin d) : ricciOfRiemannComp ginv (RiemannTensor.flat d) σ ν = 0 := by
  simp [ricciOfRiemannComp_def]

end GeneralRelativity
