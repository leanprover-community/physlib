/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.Mathematics.ForMathlib.ContinuousCompletelyPositiveMap
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.Hamiltonian

/-!

# The Lindblad generator

The Lindblad (GKSL) generator of a bounded Hamiltonian and finitely many bounded jump operators, in
the Heisenberg picture.

## i. Overview

A bounded Hamiltonian `H` and bounded jump operators `L k` give the Heisenberg-picture Lindblad
generator `𝓛(a) = ⁅a, G⁆ + ∑ k, (L k⋆ a L k - ½ (L k⋆ L k a + a L k⋆ L k))`, where `⁅a, G⁆` with
`G = (i/ℏ) H` generates `UnitaryOneParameterGroup.hamiltonianFlow`. It annihilates the identity.
With the drift `K = G - ½ ∑ k, L k⋆ L k` it splits as `𝓛(a) = K⋆ a + a K + ∑ k, L k⋆ a L k`,
where the last part is completely positive. If `u` and `v` are eigenvectors of the Hamiltonian
and of all jump operators and their adjoints, `𝓛` maps `|u⟩⟨v|` to a multiple of itself, with
real part `-½ ∑ k, ‖α k - β k‖ ^ 2` for the eigenvalues `α k`, `β k` of `L k` on `u`, `v`.

## ii. Key results

- `finiteNoiseJump` : the completely positive jump part `a ↦ ∑ k, L k⋆ a L k`.
- `lindbladDissipator` : the dissipative part `a ↦ ∑ k, (L k⋆ a L k - ½ {L k⋆ L k, a})`.
- `lindbladGenerator` : the Lindblad generator `𝓛`.
- `lindbladGenerator_one` : `𝓛(1) = 0`.
- `lindbladGenerator_eq` : `𝓛(a) = K⋆ a + a K + ∑ k, L k⋆ a L k`.
- `lindbladGenerator_rankOne` : on `|u⟩⟨v|` for joint eigenvectors `u`, `v` of the Hamiltonian
  and the jump operators, `𝓛` acts by the scalar `lindbladEigenvalue`.
- `re_lindbladEigenvalue` : its real part is `-½ ∑ k, ‖α k - β k‖ ^ 2`.

## iii. Table of contents

- A. The jump part and the dissipator
- B. The Lindblad generator
- C. The drift decomposition
- D. Joint eigenvectors and dephasing

## iv. References

- G. Lindblad, *On the generators of quantum dynamical semigroups*, Communications in
  Mathematical Physics 48 (1976) 119–130. [ref: Lindblad1976]

-/

@[expose] public section

open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace PhyslibAlpha.ProbabilisticTheory

open UnitaryOneParameterGroup ContinuousLinearMap

variable {ι : Type*} [Fintype ι]

/-! ## A. The jump part and the dissipator -/

/-- The jump part `a ↦ ∑ k, L k⋆ a L k` of the Lindblad generator. -/
noncomputable def finiteNoiseJump (L : ι → H →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ∑ k, mulLeftRight ℂ (H →L[ℂ] H) (star (L k)) (L k)

lemma finiteNoiseJump_apply (L : ι → H →L[ℂ] H) (a : H →L[ℂ] H) :
    finiteNoiseJump L a = ∑ k, star (L k) * a * L k := by
  simp [finiteNoiseJump, sum_apply, mulLeftRight_apply]

lemma finiteNoiseJump_isCompletelyPositive (L : ι → H →L[ℂ] H) :
    (finiteNoiseJump L).IsCompletelyPositive :=
  IsCompletelyPositive.sum fun _ _ => isCompletelyPositive_mulLeftRight_star _

/-- The dissipative part `a ↦ ∑ k, (L k⋆ a L k - ½ (L k⋆ L k a + a L k⋆ L k))` of the
Heisenberg-picture Lindblad generator. -/
noncomputable def lindbladDissipator (L : ι → H →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  finiteNoiseJump L - (2⁻¹ : ℂ) • (mul ℂ (H →L[ℂ] H) (∑ k, star (L k) * L k) +
    (mul ℂ (H →L[ℂ] H)).flip (∑ k, star (L k) * L k))

lemma lindbladDissipator_apply (L : ι → H →L[ℂ] H) (a : H →L[ℂ] H) :
    lindbladDissipator L a = ∑ k, star (L k) * a * L k -
      (2⁻¹ : ℂ) • ((∑ k, star (L k) * L k) * a + a * ∑ k, star (L k) * L k) := by
  simp [lindbladDissipator, finiteNoiseJump_apply, Finset.sum_mul, Finset.mul_sum]

/-- The dissipator annihilates the identity. -/
@[simp]
lemma lindbladDissipator_one (L : ι → H →L[ℂ] H) : lindbladDissipator L 1 = 0 := by
  rw [lindbladDissipator_apply, mul_one, one_mul, ← two_smul ℂ, smul_smul]
  simp

/-- Without jump operators the dissipator vanishes. -/
lemma lindbladDissipator_eq_zero {L : ι → H →L[ℂ] H} (hL : ∀ k, L k = 0) :
    lindbladDissipator L = 0 := by
  simp [lindbladDissipator, finiteNoiseJump, hL]

/-! ## B. The Lindblad generator -/

/-- The Heisenberg-picture Lindblad generator `𝓛(a) = ⁅a, G⁆ + lindbladDissipator L a` of the
Hamiltonian `Hm` and the jump operators `L`. -/
noncomputable def lindbladGenerator (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H))
    (L : ι → H →L[ℂ] H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  (mul ℂ (H →L[ℂ] H)).flip (G ℏ Hm) - mul ℂ (H →L[ℂ] H) (G ℏ Hm) + lindbladDissipator L

lemma lindbladGenerator_apply (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H)) (L : ι → H →L[ℂ] H)
    (a : H →L[ℂ] H) :
    lindbladGenerator ℏ Hm L a = ⁅a, G ℏ Hm⁆ + lindbladDissipator L a := by
  simp [lindbladGenerator, Ring.lie_def]

/-- The Lindblad generator annihilates the identity. -/
@[simp]
lemma lindbladGenerator_one (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H)) (L : ι → H →L[ℂ] H) :
    lindbladGenerator ℏ Hm L 1 = 0 := by
  simp [lindbladGenerator_apply, Ring.lie_def]

/-! ## C. The drift decomposition -/

/-- The drift `K = G - ½ ∑ k, L k⋆ L k`, with `𝓛(a) = K⋆ a + a K + finiteNoiseJump L a`. -/
noncomputable def lindbladDrift (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H)) (L : ι → H →L[ℂ] H) :
    H →L[ℂ] H :=
  G ℏ Hm - (2⁻¹ : ℂ) • ∑ k, star (L k) * L k

/-- The generator is `a ↦ K⋆ a + a K + ∑ k, L k⋆ a L k` for the drift `K`. -/
lemma lindbladGenerator_eq (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H)) (L : ι → H →L[ℂ] H) :
    lindbladGenerator ℏ Hm L = mul ℂ (H →L[ℂ] H) (star (lindbladDrift ℏ Hm L)) +
      (mul ℂ (H →L[ℂ] H)).flip (lindbladDrift ℏ Hm L) + finiteNoiseJump L := by
  ext1 a
  simp only [lindbladGenerator_apply, lindbladDissipator_apply, lindbladDrift,
    finiteNoiseJump_apply,
    add_apply, mul_apply', flip_apply, star_sub, star_smul, star_sum, star_mul, star_star,
    star_G, Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, neg_mul,
    RCLike.star_def, map_inv₀, map_ofNat]
  module

/-! ## D. Joint eigenvectors and dephasing -/

/-- The scalar by which the Lindblad generator acts on `|u⟩⟨v|`, when `u` and `v` are
eigenvectors of the Hamiltonian with energies `eu`, `ev` and of the jump operators `L k` with
eigenvalues `α k`, `β k`. -/
noncomputable def lindbladEigenvalue (ℏ eu ev : ℝ) (α β : ι → ℂ) : ℂ :=
  Complex.I / ℏ * (ev - eu) + ∑ k, (starRingEnd ℂ (α k) * β k -
    2⁻¹ * (starRingEnd ℂ (α k) * α k + starRingEnd ℂ (β k) * β k))

/-- The coherence between `u` and `v` decays at the rate `½ ∑ k, ‖α k - β k‖ ^ 2`. -/
lemma re_lindbladEigenvalue (ℏ eu ev : ℝ) (α β : ι → ℂ) :
    (lindbladEigenvalue ℏ eu ev α β).re = -2⁻¹ * ∑ k, ‖α k - β k‖ ^ 2 := by
  simp only [lindbladEigenvalue, Complex.add_re, Complex.re_sum, Finset.mul_sum]
  rw [show (Complex.I / ℏ * (ev - eu)).re = 0 by simp [Complex.div_re]]
  simp only [zero_add, Complex.sq_norm, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, div_self_mul_self',
    Complex.add_re, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, Complex.add_im,
    Complex.mul_im, zero_mul, sub_zero, Complex.sub_im]
  ring

@[simp]
lemma lindbladEigenvalue_self (ℏ e : ℝ) (α : ι → ℂ) : lindbladEigenvalue ℏ e e α α = 0 := by
  simp only [lindbladEigenvalue, sub_self, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun k _ => by ring

/-- On `|u⟩⟨v|` for joint eigenvectors `u`, `v` of the Hamiltonian and of the jump operators and
their adjoints, the Lindblad generator acts by multiplication with `lindbladEigenvalue`. -/
lemma lindbladGenerator_rankOne (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H)) (L : ι → H →L[ℂ] H)
    {u v : H} {eu ev : ℝ} {α β : ι → ℂ}
    (hu : (Hm : H →L[ℂ] H) u = (eu : ℂ) • u) (hv : (Hm : H →L[ℂ] H) v = (ev : ℂ) • v)
    (hLu : ∀ k, L k u = α k • u) (hLv : ∀ k, L k v = β k • v)
    (hLu' : ∀ k, star (L k) u = starRingEnd ℂ (α k) • u)
    (hLv' : ∀ k, star (L k) v = starRingEnd ℂ (β k) • v) :
    lindbladGenerator ℏ Hm L (InnerProductSpace.rankOne ℂ u v) =
      lindbladEigenvalue ℏ eu ev α β • InnerProductSpace.rankOne ℂ u v := by
  have hS (w : H) (γ : ι → ℂ) (hw : ∀ k, L k w = γ k • w)
      (hw' : ∀ k, star (L k) w = starRingEnd ℂ (γ k) • w) :
      (∑ k, star (L k) * L k) w = (∑ k, starRingEnd ℂ (γ k) * γ k) • w := by
    simp [sum_apply, hw, hw', smul_smul, Finset.sum_smul, mul_comm]
  have hGu : G ℏ Hm u = (Complex.I / ℏ * eu) • u := by rw [G, smul_apply, hu, smul_smul]
  have hGv : star (G ℏ Hm) v = -(Complex.I / ℏ * ev) • v := by
    rw [star_G, neg_apply, G, smul_apply, hv, smul_smul, neg_smul]
  have h1 : InnerProductSpace.rankOne ℂ u v * G ℏ Hm =
      starRingEnd ℂ (-(Complex.I / ℏ * ev)) • InnerProductSpace.rankOne ℂ u v := by
    rw [mul_def, InnerProductSpace.rankOne_comp, ← star_eq_adjoint, hGv, map_smulₛₗ]
  have h2 : G ℏ Hm * InnerProductSpace.rankOne ℂ u v =
      (Complex.I / ℏ * eu) • InnerProductSpace.rankOne ℂ u v := by
    rw [mul_def, InnerProductSpace.comp_rankOne, hGu, map_smul, smul_apply]
  have h3 (k : ι) : star (L k) * InnerProductSpace.rankOne ℂ u v * L k =
      (starRingEnd ℂ (α k) * β k) • InnerProductSpace.rankOne ℂ u v := by
    rw [mul_def, mul_def, InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp,
      ← star_eq_adjoint, hLu', hLv', map_smulₛₗ, map_smul, smul_apply, smul_smul,
      Complex.conj_conj, mul_comm (β k)]
  have h4 : (∑ k, star (L k) * L k) * InnerProductSpace.rankOne ℂ u v =
      (∑ k, starRingEnd ℂ (α k) * α k) • InnerProductSpace.rankOne ℂ u v := by
    rw [mul_def, InnerProductSpace.comp_rankOne, hS u α hLu hLu', map_smul, smul_apply]
  have h5 : InnerProductSpace.rankOne ℂ u v * (∑ k, star (L k) * L k) =
      (∑ k, starRingEnd ℂ (β k) * β k) • InnerProductSpace.rankOne ℂ u v := by
    rw [mul_def, InnerProductSpace.rankOne_comp, ← star_eq_adjoint,
      show star (∑ k, star (L k) * L k) = ∑ k, star (L k) * L k by simp [star_sum, star_mul],
      hS v β hLv hLv', map_smulₛₗ]
    simp [map_sum, mul_comm]
  rw [lindbladGenerator_apply, lindbladDissipator_apply, Ring.lie_def, h1, h2,
    Finset.sum_congr rfl fun k _ => h3 k, h4, h5, lindbladEigenvalue, ← Finset.sum_smul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  module

end PhyslibAlpha.ProbabilisticTheory
