/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Einstein.Basic
public import PhyslibAlpha.Relativity.General.Ricci.Scalar
public import Physlib.Relativity.Tensors.Reindexing

/-!

# Einstein tensor from the Riemann tensor

Trace reversal of the Ricci tensor of a Riemann tensor and an inverse metric.

## i. Overview

The Einstein tensor is the trace-reversed Ricci tensor, `G_{σν} = Ric_{σν} - (1/2) R g_{σν}`, where
`R = g^{kl} Ric_{kl}` is the Ricci scalar of `Ricci/Scalar.lean`. Written this way it needs only the
Ricci components contracted from the covariant curvature, together with the metric and its
inverse, so no new curvature data enters. The trace reversal is symmetric because the Ricci tensor
and the metric are, and it vanishes for the flat Riemann tensor, whose Ricci tensor and scalar both
vanish.

## ii. Key results

- `einsteinOfRiemannComp` : Einstein components `G_{σν} = Ric_{σν} - (1/2) R g_{σν}`.
- `einsteinOfRiemannComp_symm` : symmetry `G_{σν} = G_{νσ}` for symmetric metric data.
- `einsteinOfRiemannComp_flat` : the flat Riemann tensor gives a vanishing Einstein tensor.
- `einsteinTensorOfRiemannTensor_swap` : the rank-two swap `![1, 0]` of the tensor, the component
  symmetry `G_{σν} = G_{νσ}`.
- `einsteinTensorOfRiemann` : the Einstein tensor packaged as an `EinsteinTensor`, with
  `einsteinTensorOfRiemann_comp` identifying its components with `einsteinOfRiemannComp` and
  `einsteinTensorOfRiemann_tensor` its underlying tensor with `einsteinTensorOfRiemannTensor`.

## iii. Table of contents

- A. Trace reversal of the Ricci tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 4, The Field Equations
  (https://arxiv.org/pdf/gr-qc/9712019#page=110). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor

/-!

## A. Trace reversal of the Ricci tensor

Both the Ricci components and the Ricci scalar are traces of the covariant curvature, so the
Einstein components are traces of that curvature minus half their own trace times the metric.

-/

/-- Einstein components `G_{σν} = ∑ k l, g^{kl} R_{kσlν} - (1/2) (∑ k l, g^{kl} Ric_{kl}) g_{σν}`
from the covariant Riemann tensor, the metric and its inverse. -/
noncomputable def einsteinOfRiemannComp {d : ℕ}
    (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (R : RiemannTensor d)
    (σ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ricciOfRiemannComp ginv R σ ν - (1 / 2) * ricciScalarOfRiemann ginv R * g σ ν

/-- The Einstein components as the trace-reversed Ricci components
`G_{σν} = Ric_{σν} - (1/2) R g_{σν}`. -/
lemma einsteinOfRiemannComp_def {d : ℕ}
    (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (R : RiemannTensor d)
    (σ ν : Fin 1 ⊕ Fin d) :
    einsteinOfRiemannComp g ginv R σ ν =
      ricciOfRiemannComp ginv R σ ν - (1 / 2) * ricciScalarOfRiemann ginv R * g σ ν := rfl

/-- The Einstein components are symmetric in their two free indices when the metric data are
symmetric: `G_{σν} = G_{νσ}`. -/
lemma einsteinOfRiemannComp_symm {d : ℕ}
    (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hg : ∀ μ ν, g μ ν = g ν μ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) (σ ν : Fin 1 ⊕ Fin d) :
    einsteinOfRiemannComp g ginv R σ ν = einsteinOfRiemannComp g ginv R ν σ := by
  simp only [einsteinOfRiemannComp_def]
  rw [ricciOfRiemannComp_symm ginv hginv R σ ν, hg σ ν]

/-- The all-covariant Einstein tensor of a Riemann tensor and the metric data, with components
`G_{σν} = Ric_{σν} - (1/2) R g_{σν}`. -/
noncomputable def einsteinTensorOfRiemannTensor {d : ℕ}
    (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (R : RiemannTensor d) :
    ℝT[d, .down, .down] :=
  ∑ b : ComponentIdx (S := realLorentzTensor d) ![Color.down, Color.down],
    einsteinOfRiemannComp g ginv R (b 0) (b 1) •
      Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down] b

/-- The components of the all-covariant Einstein tensor are the Einstein components
`einsteinOfRiemannComp`. -/
lemma einsteinTensorOfRiemannTensor_basis_repr {d : ℕ}
    (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (R : RiemannTensor d)
    (b : ComponentIdx (S := realLorentzTensor d) ![Color.down, Color.down]) :
    (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr
        (einsteinTensorOfRiemannTensor g ginv R) b =
      einsteinOfRiemannComp g ginv R (b 0) (b 1) := by
  rw [einsteinTensorOfRiemannTensor,
    (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr_sum_self]

/-- The Einstein components are symmetric, `G_{σν} = G_{νσ}`: exchanging the two lower indices
leaves the all-covariant Einstein tensor unchanged. -/
lemma einsteinTensorOfRiemannTensor_swap {d : ℕ}
    (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hg : ∀ μ ν, g μ ν = g ν μ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) :
    einsteinTensorOfRiemannTensor g ginv R =
      permT ![1, 0]
        (IsReindexing.swap_of_eq (c := ![Color.down, Color.down])
          (c1 := ![Color.down, Color.down]) rfl rfl)
        (einsteinTensorOfRiemannTensor g ginv R) := by
  apply (Tensor.basis (S := realLorentzTensor d) ![Color.down, Color.down]).repr.injective
  ext b
  rw [permT_basis_repr_symm_apply (σ := ![1, 0])
      (h := IsReindexing.swap_of_eq (c := ![Color.down, Color.down])
        (c1 := ![Color.down, Color.down]) rfl rfl),
    einsteinTensorOfRiemannTensor_basis_repr, einsteinTensorOfRiemannTensor_basis_repr]
  simp only [basisIdxCongr_const, Equiv.refl_apply]
  rw [IsReindexing.inv_swap_two_eq, IsReindexing.inv_swap_two_eq]
  simpa using (einsteinOfRiemannComp_symm g ginv hg hginv R (b 1) (b 0)).symm

/-- The Einstein tensor of symmetric metric data contracted with a Riemann tensor, carrying the
symmetry `G_{σν} = G_{νσ}` as a field. -/
noncomputable def einsteinTensorOfRiemann {d : ℕ}
    (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hg : ∀ μ ν, g μ ν = g ν μ)
    (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) : EinsteinTensor d where
  tensor := einsteinTensorOfRiemannTensor g ginv R
  symm := einsteinTensorOfRiemannTensor_swap g ginv hg hginv R

/-- The components of `einsteinTensorOfRiemann` are the Einstein components
`einsteinOfRiemannComp`. -/
lemma einsteinTensorOfRiemann_comp {d : ℕ} (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hg : ∀ μ ν, g μ ν = g ν μ) (hginv : ∀ k l, ginv k l = ginv l k)
    (R : RiemannTensor d) (σ ν : Fin 1 ⊕ Fin d) :
    (einsteinTensorOfRiemann g ginv hg hginv R).comp σ ν =
      einsteinOfRiemannComp g ginv R σ ν := by
  simpa [EinsteinTensor.comp, einsteinTensorOfRiemann] using
    einsteinTensorOfRiemannTensor_basis_repr g ginv R ![σ, ν]

/-- The underlying tensor of the packaged Einstein tensor is
`einsteinTensorOfRiemannTensor`; its symmetry is the only extra information the packaging adds. -/
lemma einsteinTensorOfRiemann_tensor {d : ℕ}
    (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hg : ∀ μ ν, g μ ν = g ν μ) (hginv : ∀ k l, ginv k l = ginv l k) (R : RiemannTensor d) :
    (einsteinTensorOfRiemann g ginv hg hginv R).tensor =
      einsteinTensorOfRiemannTensor g ginv R := rfl

/-- The flat Riemann tensor gives a vanishing Einstein tensor. -/
@[simp]
lemma einsteinOfRiemannComp_flat {d : ℕ} (g ginv : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (σ ν : Fin 1 ⊕ Fin d) : einsteinOfRiemannComp g ginv (RiemannTensor.flat d) σ ν = 0 := by
  simp [einsteinOfRiemannComp_def]

end GeneralRelativity
