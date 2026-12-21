/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev, Joseph Tooby-Smith
-/
module

public import Physlib.Relativity.Tensors.ComplexTensor.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
/-!

# Complex Lorentz tensors with Gaussian integer components

Exact component arithmetic for complex Lorentz tensors.

## i. Overview

In the standard bases, the Weyl metrics and Pauli matrices have Gaussian-integer components.
Computing products, contractions and changes of index variance with integer arithmetic
allows tensor identities involving them to be verified exactly.

## ii. Key results

- `ofGaussianInt` constructs a complex Lorentz tensor from Gaussian-integer components.
- `prodT_ofGaussianInt_ofGaussianInt`, `contrT_ofGaussianInt` and `permT_ofGaussianInt`
  describe the product, contraction and permutation in components.
- `crossToSlot_ofGaussianInt` describes contraction into a specified index slot.
- `toDualMapAtIndex_ofGaussianInt` describes raising and lowering an index in components.

## iii. Table of contents

- A. Gaussian integer components
- B. Tensor products, contractions and permutations
- C. Contraction into an index slot

## iv. References

* None.
-/

@[expose] public section

open Module
open CategoryTheory
open MonoidalCategory

namespace complexLorentzTensor

open TensorSpecies
open Tensor

/-!

## A. Gaussian integer components

-/

/-- A complex Lorentz tensor from a map
  `(Π j, complexLorentzTensor.basisIdx (c j)) → GaussianInt`. All complex Lorentz tensors
  with Gaussian integer coefficients with respect to the basis are of this form. -/
noncomputable def ofGaussianInt {n : ℕ} {c : Fin n → complexLorentzTensor.Color} :
    ((ComponentIdx (S := complexLorentzTensor) c) → GaussianInt) →ₛₗ[GaussianInt.toComplex]
      ℂT(c) where
  toFun f := ofComponents c (fun b => GaussianInt.toComplex (f b))
  map_add' f g := by
    rw [← map_add]
    congr 1
    funext b
    simp
  map_smul' r f := by
    rw [← LinearMap.map_smul]
    congr 1
    funext b
    simp

@[simp]
lemma ofGaussianInt_basis_repr_apply {n : ℕ} {c : Fin n → complexLorentzTensor.Color}
    (f : (ComponentIdx c) → GaussianInt)
    (b :(ComponentIdx c)) :
  (Tensor.basis c).repr (ofGaussianInt f) b = GaussianInt.toComplex (f b) := by
  rw [← componentMap_eq_repr]
  simp [ofGaussianInt]

lemma basis_eq_ofGaussianInt {n : ℕ} {c : Fin n → complexLorentzTensor.Color}
    (b : (ComponentIdx c)) :
    Tensor.basis c b
    = ofGaussianInt (fun b' => if b = b' then 1 else 0) := by
  apply (Tensor.basis c).repr.injective
  ext b'
  rw [Basis.repr_self, ofGaussianInt_basis_repr_apply]
  simp [Finsupp.single_apply, eq_comm]

lemma contr_basis_gaussianInt {c : complexLorentzTensor.Color}
    (i : complexLorentzTensor.basisIdx c)
    (j : complexLorentzTensor.basisIdx (complexLorentzTensor.τ c)) :
      ((complexLorentzTensor.contr c)
      (complexLorentzTensor.basis c i ⊗ₜ
      complexLorentzTensor.basis (complexLorentzTensor.τ c) j))
      = GaussianInt.toComplex (if i = basisIdxTauEquiv c j then 1 else 0) := by
  refine (HasContrDualBases.contr_basis_eq_ite (S := complexLorentzTensor) c i j).trans ?_
  rw [contrDualIdxEquiv_eq_basisIdxTauEquiv]
  split <;> simp

open TensorSpecies
open Tensor

/-!

## B. Tensor products, contractions and permutations

-/

lemma prodT_ofGaussianInt_ofGaussianInt {n n1 : ℕ} {c : Fin n → complexLorentzTensor.Color}
    (f : (ComponentIdx c) → GaussianInt)
    {c1 : Fin n1 → complexLorentzTensor.Color}
    (f1 : (ComponentIdx c1) → GaussianInt) :
    (prodT (ofGaussianInt f) (ofGaussianInt f1)) =
    ((ofGaussianInt (fun b => f (ComponentIdx.prod b).1 *
      f1 (ComponentIdx.prod b).2))) := by
  apply (Tensor.basis _).repr.injective
  ext b
  rw [prodT_basis_repr_apply]
  simp only [ofGaussianInt_basis_repr_apply, map_mul]

lemma contrT_ofGaussianInt_eq_sum_dropPairSection {n : ℕ}
    {c : Fin (n + 1 + 1) → complexLorentzTensor.Color}
    {i j : Fin (n + 1 + 1)} {h : i ≠ j ∧ complexLorentzTensor.τ (c i) = c j }
    (f : (ComponentIdx c) → GaussianInt) :
  (contrT n i j h (ofGaussianInt f)) = ((ofGaussianInt (fun b =>
    (∑ x : ComponentIdx.DropPairSection b,
      f x.1 * if x.1 i = basisIdxTauEquiv (c i) (basisIdxCongr h.2.symm (x.1 j))
        then 1 else 0)))) := by
  apply (Tensor.basis _).repr.injective
  ext b
  rw [contrT_basis_repr_apply]
  conv_lhs =>
    enter [2, x]
    rw [contr_basis_gaussianInt]
    simp only [Nat.succ_eq_add_one, Finset.univ_eq_attach,
    ofGaussianInt_basis_repr_apply, mul_one,
    mul_zero, Function.comp_apply]
    rw [← GaussianInt.toComplex.map_mul]
  rw [← map_sum GaussianInt.toComplex]
  rw [ofGaussianInt_basis_repr_apply]

open ComponentIdx
lemma contrT_ofGaussianInt {n : ℕ} {c : Fin (n + 1 + 1) → complexLorentzTensor.Color}
    {i j : Fin (n + 1 + 1)} {h : i ≠ j ∧ complexLorentzTensor.τ (c i) = c j }
    (f : (ComponentIdx c) → GaussianInt) :
  (contrT n i j h (ofGaussianInt f)) = ((ofGaussianInt (fun b =>
    (∑ x : complexLorentzTensor.basisIdx (c i),
      f (DropPairSection.ofFinEquiv h.1 b
        (x, basisIdxCongr h.2 ((basisIdxTauEquiv (c i)).symm x))))))) := by
  rw [contrT_ofGaussianInt_eq_sum_dropPairSection]
  congr
  funext b
  rw [← (DropPairSection.ofFinEquiv h.1 b).sum_comp]
  rw [Fintype.sum_prod_type]
  congr
  funext x
  rw [Finset.sum_eq_single (basisIdxCongr h.2 ((basisIdxTauEquiv (c i)).symm x))]
  · simp
  · intro y _ hy
    rw [ite_eq_right]
    · simp
    · simp only [DropPairSection.ofFinEquiv_apply_fst, DropPairSection.ofFinEquiv_apply_snd]
      intro hxy
      apply hy
      rw [hxy]
      simp
  · simp

lemma permT_ofGaussianInt {n m : ℕ} {c : Fin n → complexLorentzTensor.Color}
    {c1 : Fin m → complexLorentzTensor.Color}
    {σ : Fin m → Fin n} (h : IsReindexing c c1 σ)
    (f : ComponentIdx c → GaussianInt) :
    (permT σ h ((ofGaussianInt f))) =
    ((ofGaussianInt (fun b => f (fun i => basisIdxCongr
      (IsReindexing.inv_perserve_color h i) (b (h.inv σ i)))))) := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, ofGaussianInt_basis_repr_apply]

/-!

## C. Contraction into an index slot

-/

/-- Contract a Gaussian-integer tensor against a rank-two tensor with Gaussian-integer
components at the specified slot. -/
lemma crossToSlot_ofGaussianInt {n : ℕ} {c : Fin (n + 1) → Color} {cm : Fin 2 → Color}
    (i : Fin (n + 1)) (j : Fin 2) (h : complexLorentzTensor.τ (c i) = cm j)
    (m : ComponentIdx cm → GaussianInt) (t : ComponentIdx c → GaussianInt) :
    crossToSlot i j h (ofGaussianInt m) (ofGaussianInt t) =
      ofGaussianInt (fun b => ∑ x : basisIdx (c i),
        t (ComponentIdx.insert i
          (x, fun a => basisIdxCongr (by simp [Function.update_of_ne]) (b (i.succAbove a)))) *
        m (ComponentIdx.insert j
          (basisIdxCongr h ((basisIdxTauEquiv (c i)).symm x),
            fun a => basisIdxCongr (by fin_cases a; simp) (b i)))) := by
  apply (Tensor.basis _).repr.injective
  ext b
  rw [crossToSlot_basis_repr_eq_sum_dual]
  simp only [contrDualIdxEquiv_eq_basisIdxTauEquiv, ofGaussianInt_basis_repr_apply, map_sum,
    map_mul]

/-- The components after raising or lowering one index, when the corresponding metric has
Gaussian-integer components. -/
lemma toDualMapAtIndex_ofGaussianInt {n : ℕ} {c : Fin (n + 1) → Color}
    (i : Fin (n + 1)) (m : ComponentIdx ![complexLorentzTensor.τ (c i),
      complexLorentzTensor.τ (c i)] → GaussianInt)
    (hm : metricTensor (S := complexLorentzTensor) (complexLorentzTensor.τ (c i)) =
      ofGaussianInt m)
    (t : ComponentIdx c → GaussianInt) :
    toDualMapAtIndex i (ofGaussianInt t) =
      ofGaussianInt (fun b => ∑ x : basisIdx (c i),
        t (ComponentIdx.insert i
          (x, fun a => basisIdxCongr (by simp [Function.update_of_ne]) (b (i.succAbove a)))) *
        m (ComponentIdx.insert 0
          ((basisIdxTauEquiv (c i)).symm x,
            fun a => basisIdxCongr (by fin_cases a; simp) (b i)))) := by
  rw [toDualMapAtIndex, hm]
  exact crossToSlot_ofGaussianInt i 0 rfl m t

end complexLorentzTensor
