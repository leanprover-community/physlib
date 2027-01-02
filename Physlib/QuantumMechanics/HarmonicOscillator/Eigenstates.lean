/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philippe Kevorkian, Gregory J. Loges
-/
module

public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Physlib.Mathematics.InnerProductSpace.Gaussian
public import Physlib.QuantumMechanics.HarmonicOscillator.NumberOperator
public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Eigenfunction
public import Physlib.QuantumMechanics.Operators.SpectralTheory.EssentiallySelfAdjoint
/-!

# Energy eigenstates of the quantum harmonic oscillator

## i. Overview

The quantum harmonic oscillator in `d` dimensions is exactly solvable - the energy eigenvalues
and eigenfunction can be computed analytically.

The ground-state wavefunction is a normalized Gaussian with covariance controlled
by the harmonic oscillator's characteristic lengths. A general state is then obtained by acting
on the ground state with the raising operators and is labelled by `d` integer quantum numbers.
Their wavefunctions are given by products of (physicist's) Hermite polynomials multiplying
the ground-state Gaussian. The ladder operators of `LadderOperators.lean` act on them by shifting
one quantum number, `aᵢ† ψₙ = √(nᵢ + 1) ψₙ₊ₑᵢ` and `aᵢ ψₙ = √nᵢ ψₙ₋ₑᵢ`, so that `Nᵢ ψₙ = nᵢ ψₙ` and
`H ψₙ = Eₙ ψₙ` with `Eₙ = ∑ᵢ ℏ ωᵢ (nᵢ + ½)` for the Hamiltonian of `Basic.lean`, which acts on
Schwartz maps as `∑ᵢ ℏ ωᵢ (Nᵢ + ½)` (`hamiltonian_apply_schwartz`).

Because the Hermite polynomials span all coordinate polynomials, any `L²` state orthogonal to every
Cartesian eigenstate `ψₙ` has vanishing Fourier transform after multiplication by the ground-state
Gaussian, and hence vanishes identically. The eigenstates therefore form a `HilbertBasis` of
`Q.HS` (`eigenstateBasis`). It follows immediately that both the number operators and the
Hamiltonian are essentially self-adjoint, that the spectrum and point spectrum of the self-adjoint
Hamiltonian `Q.hamiltonian.closure` coincide with `Complex.ofReal '' Set.range Q.eigenEnergy`, and
that the ground state `ψ₀` is non-degenerate.

When the potential is isotropic another description of the energy eigenstates is possible;
energy eigenspaces carry SO(d) representations and eigenfunctions can be written in terms of
hyperspherical harmonics. In such cases the energies only depend on the radial quantum number.

## ii. Key results

- `raising_eigenfunction`, `lowering_eigenfunction`: `aᵢ† ψₙ = √(nᵢ + 1) ψₙ₊ₑᵢ`,
  `aᵢ ψₙ = √nᵢ ψₙ₋ₑᵢ`; `lowering_eigenfunction_zero`: `aᵢ ψ₀ = 0`.
- `number_eigenfunction`: `Nᵢ ψₙ = nᵢ ψₙ`.
- `sum_number_eigenfunction`, `hamiltonian_eigenstate`: `H ψₙ = Eₙ ψₙ`.
- `eigenstates_orthonormal'`, `eigenstate_span_topologicalClosure`, `eigenstateBasis`: the
  Cartesian eigenstates form an orthonormal `HilbertBasis` of `Q.HS`.
- `numberOperator_isEssentiallySelfAdjoint`, `hamiltonian_isEssentiallySelfAdjoint`: the number
  operators and the Hamiltonian are essentially self-adjoint.
- `pointSpectrum_hamiltonian_closure`, `spectrum_hamiltonian_closure`: the point spectrum and full
  spectrum of `Q.hamiltonian.closure` equal `Complex.ofReal '' Set.range Q.eigenEnergy`.
- `mem_ker_hamiltonian_closure_sub_ground_iff`, `groundState_nondegenerate`: the ground-state
  eigenspace of `Q.hamiltonian.closure` is one-dimensional and spanned by `Q.eigenstate 0`.

## iii. Table of contents

- A. Cartesian basis
  - A.1. Energy eigenvalues
  - A.2. Eigenfunctions
  - A.3. Eigenstates
- B. The ladder operators on the eigenfunctions
- C. The eigenvalue equation
- D. Completeness and Hilbert basis
  - D.1. Real-valuedness and ground-state positivity
  - D.2. Orthogonality against multivariate polynomials
  - D.3. Vanishing Fourier transform and completeness
- E. Essential self-adjointness, spectrum, and ground-state non-degeneracy
  - E.1. Essential self-adjointness of number operators and Hamiltonian
  - E.2. Closedness of the eigenvalue set and exact spectrum
  - E.3. Non-degeneracy of the ground state

## iv. References

* None.
-/
@[expose] public section

TODO "Determine the energy eigenstates of the isotropic quantum harmonic oscillator
  in the 'spherical basis' in terms of spherical harmonics."

noncomputable section
namespace QuantumMechanics
namespace HarmonicOscillator

open Complex Constants Finset InnerProductSpace Polynomial SchwartzMap Space SpaceDHilbertSpace
open scoped Nat Real ComplexConjugate

variable {d : ℕ} (Q : HarmonicOscillator d) (n n' : Fin d → ℕ) (x : Space d)

/-!
## A. Cartesian basis
-/

/-!
## A.1. Energy eigenvalues
-/

/-- The energy eigenvalues, `∑ i, ℏ ωᵢ (nᵢ + ½)`. -/
def eigenEnergy : ℝ := ∑ i, ℏ * Q.ω i * (n i + 1 / 2)

lemma eigenEnergy_eq : Q.eigenEnergy n = ∑ i, ℏ * Q.ω i * (n i + 1 / 2) := rfl

lemma eigenEnergy_strictMono : StrictMono Q.eigenEnergy := by
  intro n n' h
  obtain ⟨h, i, hi⟩ := Pi.lt_def.mp h
  exact sum_lt_sum (fun i _ ↦ by simp [h i]) ⟨i, mem_univ i, by simp [hi]⟩

/-!
### A.2. Eigenfunctions
-/

/-- The `i`th normalization constant for `Q.eigenfunction n`, `1 / √(2 ^ nᵢ * nᵢ! * √π * ξᵢ)`. -/
def eigenCoeff (i : Fin d) : ℝ := 1 / √(2 ^ n i * (n i)! * √π * Q.ξ i)

lemma eigenCoeff_eq (i : Fin d) : Q.eigenCoeff n i = 1 / √(2 ^ n i * (n i)! * √π * Q.ξ i) := rfl

/-- `√(nᵢ + 1) c(n + eᵢ)ᵢ = c(n)ᵢ / √2`. -/
lemma eigenCoeff_update_succ (i : Fin d) (n : Fin d → ℕ) :
    √((n i : ℝ) + 1) * Q.eigenCoeff (Function.update n i (n i + 1)) i
      = (√2)⁻¹ * Q.eigenCoeff n i := by
  simp only [eigenCoeff_eq, Function.update_self]
  have hpos : 0 < (2 : ℝ) ^ n i * (n i)! * √π * Q.ξ i :=
    mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (by positivity)) (Q.ξ_pos i)
  have h1 : (2 : ℝ) ^ (n i + 1) * ((n i + 1)! : ℝ) * √π * Q.ξ i
      = (2 * ((n i : ℝ) + 1)) * (2 ^ n i * (n i)! * √π * Q.ξ i) := by
    push_cast [Nat.factorial_succ]
    ring
  rw [h1, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * ((n i : ℝ) + 1)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 := Real.sqrt_pos.mpr hpos
  have h3 : 0 < √((n i : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h4 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp

/-- `√nᵢ c(n - eᵢ)ᵢ = 2 nᵢ c(n)ᵢ / √2` (both sides vanish when `nᵢ = 0`). -/
lemma eigenCoeff_update_pred (i : Fin d) (n : Fin d → ℕ) :
    √(n i : ℝ) * Q.eigenCoeff (Function.update n i (n i - 1)) i
      = (√2)⁻¹ * (2 * n i) * Q.eigenCoeff n i := by
  rcases Nat.eq_zero_or_pos (n i) with h0 | hpos
  · simp [h0]
  · obtain ⟨m, hm⟩ : ∃ m, n i = m + 1 := ⟨n i - 1, by omega⟩
    simp only [eigenCoeff_eq, Function.update_self, hm, Nat.add_sub_cancel]
    have hp : 0 < (2 : ℝ) ^ m * (m)! * √π * Q.ξ i :=
      mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (by positivity)) (Q.ξ_pos i)
    have h1 : (2 : ℝ) ^ (m + 1) * ((m + 1)! : ℝ) * √π * Q.ξ i
        = (2 * ((m : ℝ) + 1)) * (2 ^ m * (m)! * √π * Q.ξ i) := by
      push_cast [Nat.factorial_succ]
      ring
    rw [h1, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 := Real.sqrt_pos.mpr hp
    have h3 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have h4 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    push_cast
    field_simp
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]

/-- The eigenfunction labelled by the integer quantum numbers `n : Fin d → ℕ`, defined as a product
  of (physicist's) Hermite polynomials multiplying a Gaussian with covariance controlled
  by the characteristic lengths, `Q.ξ`. -/
def eigenfunction : 𝓢(Space d, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ Q.ξEquiv.symm <| smulLeftCLM ℂ
    (fun x ↦ ∏ i, Q.eigenCoeff n i * physHermite (n i) (x i)) (stdGaussian (Space d) ℂ)

lemma eigenfunction_eq :
    Q.eigenfunction n = compCLMOfContinuousLinearEquiv ℂ Q.ξEquiv.symm (smulLeftCLM ℂ
      (fun x ↦ ∏ i, Q.eigenCoeff n i * physHermite (n i) (x i)) (stdGaussian (Space d) ℂ)) := rfl

lemma eigenfunction_apply :
    Q.eigenfunction n x =
      ∏ i, Q.eigenCoeff n i *
        physHermite (n i) (x i / Q.ξ i) * cexp (-2⁻¹ * (x i / Q.ξ i) ^ 2) := by
  rw [eigenfunction_eq, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    smulLeftCLM_apply_apply (by fun_prop)]
  simp [div_eq_mul_inv, prod_mul_distrib, exp_neg, norm_sq_eq, mul_sum, mul_comm, exp_sum]

/-- The one-dimensional harmonic oscillator of mass `m` and angular frequency `ωⱼ`, along the
  `j`th axis. `Q.eigenfunction n` is the product over `j` of the `nⱼ`th eigenfunctions of these
  oscillators (`eigenfunction_eq_prod_oneDim`). -/
def oneDim (j : Fin d) : OneDimension.HarmonicOscillator where
  m := Q.m
  ω := Q.ω j
  hω := Q.hω j
  hm := Q.hm

/-- The length scale of `Q.oneDim j` is `ξⱼ`. -/
lemma oneDim_ξ (j : Fin d) : (Q.oneDim j).ξ = Q.ξ j := by
  rw [ξ_eq]
  show √(ℏ / (Q.m * Q.ω j)) = _
  rw [Real.sqrt_div' _ (mul_nonneg Q.hm.le (Q.hω j).le), Real.sqrt_mul Q.hm.le]

/-- The `nⱼ`th eigenfunction of `Q.oneDim j` is `y ↦ c(n)ⱼ Hₙⱼ(y / ξⱼ) exp(-½ (y / ξⱼ)²)`. -/
lemma oneDim_eigenfunction_apply (j : Fin d) (y : ℝ) :
    (Q.oneDim j).eigenfunction (n j) y =
      (Q.eigenCoeff n j : ℂ) * (physHermite (n j) (y / Q.ξ j) : ℂ) *
        cexp (-2⁻¹ * ((y : ℂ) / (Q.ξ j : ℂ)) ^ 2) := by
  have hs : √(2 ^ n j * (n j)! * √π * Q.ξ j) = √(2 ^ n j * (n j)!) * √(√π * Q.ξ j) := by
    rw [mul_assoc (2 ^ n j * (n j)! : ℝ), Real.sqrt_mul (by positivity)]
  rw [OneDimension.HarmonicOscillator.eigenfunction_eq, Q.oneDim_ξ, eigenCoeff_eq, hs]
  push_cast
  ring_nf

/-- The eigenfunction is the product of the eigenfunctions of the one-dimensional oscillators. -/
lemma eigenfunction_eq_prod_oneDim :
    Q.eigenfunction n x = ∏ j, (Q.oneDim j).eigenfunction (n j) (x j) := by
  rw [eigenfunction_apply]
  exact Finset.prod_congr rfl fun j _ => (Q.oneDim_eigenfunction_apply n j (x j)).symm

/-- The derivative of the `nⱼ`th eigenfunction of `Q.oneDim j`,
  `c(n)ⱼ ((2 nⱼ/ξⱼ) Hₙⱼ₋₁(y/ξⱼ) - (y/ξⱼ²) Hₙⱼ(y/ξⱼ)) exp(-½ (y/ξⱼ)²)`. -/
lemma deriv_oneDim_eigenfunction (j : Fin d) (y : ℝ) :
    _root_.deriv ((Q.oneDim j).eigenfunction (n j)) y
      = (Q.eigenCoeff n j : ℂ) *
        (((2 * n j / Q.ξ j : ℝ) : ℂ) * (physHermite (n j - 1) (y / Q.ξ j) : ℂ)
          - ((y / Q.ξ j ^ 2 : ℝ) : ℂ) * (physHermite (n j) (y / Q.ξ j) : ℂ)) *
        cexp (-2⁻¹ * ((y : ℂ) / (Q.ξ j : ℂ)) ^ 2) := by
  have h1 : HasDerivAt (fun y : ℝ => y / Q.ξ j) (1 / Q.ξ j) y :=
    ((hasDerivAt_id y).div_const (Q.ξ j)).congr_deriv (by simp)
  have hH : HasDerivAt (fun y : ℝ => (physHermite (n j) (y / Q.ξ j) : ℂ))
      ((2 * n j * physHermite (n j - 1) (y / Q.ξ j) / Q.ξ j : ℝ) : ℂ) y := by
    have h2 := ((physHermite_differentiable (n j)).differentiableAt.hasDerivAt
      (x := y / Q.ξ j)).comp y h1
    rw [deriv_physHermite] at h2
    refine h2.ofReal_comp.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.natCast_apply]
    push_cast
    ring
  have hE : HasDerivAt (fun y : ℝ => cexp (-2⁻¹ * ((y : ℂ) / (Q.ξ j : ℂ)) ^ 2))
      (cexp (-2⁻¹ * ((y : ℂ) / (Q.ξ j : ℂ)) ^ 2) * (-(y / Q.ξ j ^ 2 : ℝ) : ℂ)) y := by
    have h2 := ((((hasDerivAt_id y).ofReal_comp.div_const (Q.ξ j : ℂ)).pow 2).const_mul
      (-2⁻¹ : ℂ)).cexp
    refine h2.congr_deriv ?_
    simp only [Pi.pow_apply, id]
    push_cast
    ring
  have := (hH.const_mul (Q.eigenCoeff n j : ℂ)).mul hE
  rw [show (Q.oneDim j).eigenfunction (n j) = fun y : ℝ => (Q.eigenCoeff n j : ℂ) *
      (physHermite (n j) (y / Q.ξ j) : ℂ) * cexp (-2⁻¹ * ((y : ℂ) / (Q.ξ j : ℂ)) ^ 2) from
    funext (Q.oneDim_eigenfunction_apply n j)]
  rw [show (fun y : ℝ => (Q.eigenCoeff n j : ℂ) * (physHermite (n j) (y / Q.ξ j) : ℂ)
        * cexp (-2⁻¹ * ((y : ℂ) / (Q.ξ j : ℂ)) ^ 2))
      = (fun y : ℝ => (Q.eigenCoeff n j : ℂ) * (physHermite (n j) (y / Q.ξ j) : ℂ)) *
        fun y : ℝ => cexp (-2⁻¹ * ((y : ℂ) / (Q.ξ j : ℂ)) ^ 2) from rfl, this.deriv]
  push_cast
  ring

/-- The eigenfunction with the `i`th quantum number changed to `k`, factor `i` set apart. -/
lemma eigenfunction_update_apply (i : Fin d) (k : ℕ) :
    Q.eigenfunction (Function.update n i k) x =
      (Q.oneDim i).eigenfunction (Function.update n i k i) (x i) *
        ∏ j ∈ univ.erase i, (Q.oneDim j).eigenfunction (n j) (x j) := by
  rw [eigenfunction_eq_prod_oneDim, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The `i`th spatial derivative of the eigenfunction, factor `i` differentiated. -/
lemma deriv_eigenfunction_apply (i : Fin d) :
    ∂[i] (Q.eigenfunction n) x =
      _root_.deriv ((Q.oneDim i).eigenfunction (n i)) (x i) *
        ∏ j ∈ univ.erase i, (Q.oneDim j).eigenfunction (n j) (x j) := by
  have h : (⇑(Q.eigenfunction n) : Space d → ℂ) =
      fun x => ∏ j, (Q.oneDim j).eigenfunction (n j) (x j) := by
    funext x
    exact Q.eigenfunction_eq_prod_oneDim n x
  rw [h, Space.deriv_prod_coord _ fun j y => (Q.oneDim j).eigenfunction_differentiableAt y (n j)]

/-!
### A.3. Eigenstates
-/

/-- `Q.eigenfunction n` as an element of the Schwartz submodule of the Hilbert space. -/
def eigenstate : SchwartzSubmodule d := schwartzEquiv _ (Q.eigenfunction n)

lemma eigenstate_eq : Q.eigenstate n = schwartzEquiv _ (Q.eigenfunction n) := rfl

/-- The energy eigenstates are orthonormal. -/
@[simp]
lemma eigenstates_orthonormal : ⟪(Q.eigenstate n : Q.HS), Q.eigenstate n'⟫_ℂ = δ[n,n'] := by
  have hmp : MeasureTheory.MeasurePreserving (equivPi d).symm :=
    Space.basis.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin d))
  have h1 (i : Fin d) : ∫ t : ℝ, starRingEnd ℂ ((Q.oneDim i).eigenfunction (n i) t) *
      (Q.oneDim i).eigenfunction (n' i) t = if n i = n' i then 1 else 0 := by
    rw [← OneDimension.HilbertSpace.inner_mk_mk]
    exact orthonormal_iff_ite.mp (Q.oneDim i).eigenfunction_orthonormal (n i) (n' i)
  rw [← Submodule.coe_inner, eigenstate, eigenstate, SchwartzSubmodule.schwartzEquiv_inner]
  simp_rw [eigenfunction_eq_prod_oneDim, map_prod, ← Finset.prod_mul_distrib]
  rw [← hmp.integral_comp (equivPi d).symm.toHomeomorph.measurableEmbedding]
  refine (MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun i t =>
    starRingEnd ℂ ((Q.oneDim i).eigenfunction (n i) t) *
      (Q.oneDim i).eigenfunction (n' i) t)).trans ?_
  simp only [h1, Finset.prod_boole, KroneckerDelta.kroneckerDelta, funext_iff]
  split_ifs <;> simp_all

/-!

## B. The ladder operators on the eigenfunctions

-/

/-- `aᵢ† ψₙ = √(nᵢ + 1) ψₙ₊ₑᵢ`: the raising operator raises the `i`th quantum number by one. -/
lemma raising_eigenfunction (i : Fin d) (n : Fin d → ℕ) :
    Q.raisingCLM i (Q.eigenfunction n) =
      ((Real.sqrt (n i + 1) : ℝ) : ℂ) • Q.eigenfunction (Function.update n i (n i + 1)) := by
  ext x
  simp only [raisingCLM_eq, _root_.smul_apply, _root_.sub_apply, positionCLM_apply,
    momentumCLM_apply, smul_eq_mul]
  rw [Q.deriv_eigenfunction_apply, Q.eigenfunction_update_apply,
    Q.eigenfunction_eq_prod_oneDim n x, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i),
    Q.deriv_oneDim_eigenfunction]
  set P : ℂ := ∏ j ∈ univ.erase i, (Q.oneDim j).eigenfunction (n j) (x j) with hP
  rw [Q.oneDim_eigenfunction_apply (Function.update n i (n i + 1)) i,
    Q.oneDim_eigenfunction_apply n i]
  simp only [Function.update_self]
  have hcc := congrArg (Complex.ofReal) (Q.eigenCoeff_update_succ i n)
  have hHc := congrArg (Complex.ofReal) (physHermite_succ_apply' (n i) (x i / Q.ξ i))
  push_cast at hcc hHc ⊢
  rw [hHc]
  have hξ := Q.ξ_ofReal_ne_zero i
  have hℏ := ℏ_ofReal_ne_zero
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcc' : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt ((n i : ℝ) + 1) : ℝ) : ℂ)
      * (Q.eigenCoeff (Function.update n i (n i + 1)) i : ℂ)) = (Q.eigenCoeff n i : ℂ) := by
    rw [hcc, mul_inv_cancel_left₀ hs]
  field_simp
  linear_combination ((Q.eigenCoeff n i : ℂ) * P * (2 * ((Q.ξ i : ℝ) : ℂ) * ((n i : ℕ) : ℂ)
      * ((physHermite (n i - 1) (x i / Q.ξ i) : ℝ) : ℂ)
      - ((x i : ℝ) : ℂ) * ((physHermite (n i) (x i / Q.ξ i) : ℝ) : ℂ))) * I_sq
    + (-2 * P * (((x i : ℝ) : ℂ) * ((physHermite (n i) (x i / Q.ξ i) : ℝ) : ℂ)
      - ((Q.ξ i : ℝ) : ℂ) * ((n i : ℕ) : ℂ)
        * ((physHermite (n i - 1) (x i / Q.ξ i) : ℝ) : ℂ))) * hcc'

/-- `aᵢ ψₙ = √nᵢ ψₙ₋ₑᵢ`: the lowering operator lowers the `i`th quantum number by one (and
  annihilates the eigenfunction when `nᵢ = 0`, since `√0 = 0`). -/
lemma lowering_eigenfunction (i : Fin d) (n : Fin d → ℕ) :
    Q.loweringCLM i (Q.eigenfunction n) =
      ((Real.sqrt (n i) : ℝ) : ℂ) • Q.eigenfunction (Function.update n i (n i - 1)) := by
  ext x
  simp only [loweringCLM_eq, _root_.smul_apply, _root_.add_apply, positionCLM_apply,
    momentumCLM_apply, smul_eq_mul]
  rw [Q.deriv_eigenfunction_apply, Q.eigenfunction_update_apply,
    Q.eigenfunction_eq_prod_oneDim n x, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i),
    Q.deriv_oneDim_eigenfunction]
  set P : ℂ := ∏ j ∈ univ.erase i, (Q.oneDim j).eigenfunction (n j) (x j) with hP
  rw [Q.oneDim_eigenfunction_apply (Function.update n i (n i - 1)) i,
    Q.oneDim_eigenfunction_apply n i]
  simp only [Function.update_self]
  have hcc := congrArg (Complex.ofReal) (Q.eigenCoeff_update_pred i n)
  push_cast at hcc ⊢
  have hξ := Q.ξ_ofReal_ne_zero i
  have hℏ := ℏ_ofReal_ne_zero
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcc' : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt (n i : ℝ) : ℝ) : ℂ)
      * (Q.eigenCoeff (Function.update n i (n i - 1)) i : ℂ))
      = 2 * ((n i : ℕ) : ℂ) * (Q.eigenCoeff n i : ℂ) := by
    rw [hcc]
    field_simp
  field_simp
  linear_combination (-((Q.eigenCoeff n i : ℂ) * P * (2 * ((Q.ξ i : ℝ) : ℂ) * ((n i : ℕ) : ℂ)
      * ((physHermite (n i - 1) (x i / Q.ξ i) : ℝ) : ℂ)
      - ((x i : ℝ) : ℂ) * ((physHermite (n i) (x i / Q.ξ i) : ℝ) : ℂ)))) * I_sq
    + (-(((Q.ξ i : ℝ) : ℂ) * P * ((physHermite (n i - 1) (x i / Q.ξ i) : ℝ) : ℂ))) * hcc'

/-- The ground state is annihilated by every lowering operator. -/
lemma lowering_eigenfunction_zero (i : Fin d) : Q.loweringCLM i (Q.eigenfunction 0) = 0 := by
  rw [lowering_eigenfunction]
  simp

/-- `Nᵢ ψₙ = nᵢ ψₙ`: the eigenfunctions are eigenfunctions of the number operators. -/
lemma number_eigenfunction (i : Fin d) (n : Fin d → ℕ) :
    Q.numberCLM i (Q.eigenfunction n) = ((n i : ℕ) : ℂ) • Q.eigenfunction n := by
  rw [numberCLM_eq, ContinuousLinearMap.comp_apply, lowering_eigenfunction, map_smul,
    raising_eigenfunction, smul_smul, Function.update_self, Function.update_idem]
  rcases Nat.eq_zero_or_pos (n i) with h0 | hpos
  · simp [h0]
  · rw [Nat.sub_add_cancel hpos, Function.update_eq_self]
    congr 1
    rw [show (((n i - 1 : ℕ) : ℝ) + 1) = ((n i : ℕ) : ℝ) by exact_mod_cast Nat.sub_add_cancel hpos,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    rfl

/-!

## C. The eigenvalue equation

-/

/-- `∑ᵢ ℏ ωᵢ (Nᵢ + ½) ψₙ = Eₙ ψₙ`: the eigenvalue equation for the Hamiltonian written with the
  number operators. -/
lemma sum_number_eigenfunction :
    (∑ j, ((ℏ * Q.ω j : ℝ) : ℂ) •
      (Q.numberCLM j + (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ 𝓢(Space d, ℂ))) (Q.eigenfunction n) =
      (Q.eigenEnergy n : ℂ) • Q.eigenfunction n := by
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    _root_.add_apply, ContinuousLinearMap.id_apply, number_eigenfunction, eigenEnergy_eq]
  simp only [← add_smul, smul_smul, ← Finset.sum_smul, ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- The eigenstates lie in the domain of the Hamiltonian. -/
lemma eigenstate_mem_hamiltonian_domain : (Q.eigenstate n : Q.HS) ∈ Q.hamiltonian.domain :=
  Q.schwartzSubmodule_le_hamiltonian_domain (Q.eigenstate n).2

/-- `H ψₙ = Eₙ ψₙ`: the time-independent Schrodinger equation for the eigenstates, with the
  Hamiltonian `kineticOperator + potentialOperator` of `Basic.lean`. -/
lemma hamiltonian_eigenstate (h : (Q.eigenstate n : Q.HS) ∈ Q.hamiltonian.domain) :
    Q.hamiltonian ⟨Q.eigenstate n, h⟩ = (Q.eigenEnergy n : ℂ) • (Q.eigenstate n : Q.HS) := by
  have h1 := Q.hamiltonian_apply_schwartz (Q.eigenfunction n) h
  rw [sum_number_eigenfunction, map_smul, Submodule.coe_smul] at h1
  exact h1

/-!

## D. Completeness and Hilbert basis

-/

/-!

### D.1. Real-valuedness and ground-state positivity

-/

/-- The normalization coefficients `Q.eigenCoeff n i` are strictly positive. -/
lemma eigenCoeff_pos (i : Fin d) : 0 < Q.eigenCoeff n i := by
  rw [eigenCoeff_eq]
  have hpos : 0 < (2 : ℝ) ^ n i * (n i)! * √π * Q.ξ i :=
    mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (by positivity)) (Q.ξ_pos i)
  positivity

/-- The normalization coefficients `Q.eigenCoeff n i` are nonzero. -/
lemma eigenCoeff_ne_zero (i : Fin d) : Q.eigenCoeff n i ≠ 0 :=
  (Q.eigenCoeff_pos n i).ne'

/-- The Cartesian eigenfunctions take real values coerced to `ℂ`. -/
lemma eigenfunction_apply_ofReal :
    Q.eigenfunction n x =
      ((∏ i, Q.eigenCoeff n i * physHermite (n i) (x i / Q.ξ i) *
        Real.exp (-2⁻¹ * (x i / Q.ξ i) ^ 2) : ℝ) : ℂ) := by
  rw [eigenfunction_apply, ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_mul, ofReal_mul, ofReal_exp]
  push_cast
  rfl

/-- Complex conjugation fixes `Q.eigenfunction n x`. -/
@[simp]
lemma star_eigenfunction_apply :
    starRingEnd ℂ (Q.eigenfunction n x) = Q.eigenfunction n x := by
  rw [Q.eigenfunction_apply_ofReal, Complex.conj_ofReal]

/-- Pointwise evaluation of the ground-state wavefunction `Q.eigenfunction 0`. -/
lemma eigenfunction_zero_apply_ofReal :
    Q.eigenfunction 0 x =
      ((∏ i, Q.eigenCoeff 0 i * Real.exp (-2⁻¹ * (x i / Q.ξ i) ^ 2) : ℝ) : ℂ) := by
  rw [Q.eigenfunction_apply_ofReal]
  simp [physHermite_zero]

/-- Pointwise norm of the ground-state wavefunction `Q.eigenfunction 0`. -/
lemma norm_eigenfunction_zero_apply :
    ‖Q.eigenfunction 0 x‖ =
      ∏ i, Q.eigenCoeff 0 i * Real.exp (-2⁻¹ * (x i / Q.ξ i) ^ 2) := by
  rw [Q.eigenfunction_zero_apply_ofReal, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.prod_nonneg fun i _ =>
    mul_nonneg (Q.eigenCoeff_pos 0 i).le (Real.exp_nonneg _)

/-- The ground-state wavefunction `Q.eigenfunction 0` vanishes nowhere on `Space d`. -/
lemma eigenfunction_zero_ne_zero : Q.eigenfunction 0 x ≠ 0 := by
  rw [Q.eigenfunction_zero_apply_ofReal, ne_eq, Complex.ofReal_eq_zero, Finset.prod_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  exact mul_ne_zero (Q.eigenCoeff_ne_zero 0 i) (Real.exp_ne_zero _) hi

/-- Every eigenfunction factors into a nonzero constant times a product of Hermite polynomials
multiplying the ground-state Gaussian `Q.eigenfunction 0`. -/
lemma eigenfunction_eq_const_mul_hermite_mul_zero :
    Q.eigenfunction n x =
      (∏ i, ((Q.eigenCoeff n i / Q.eigenCoeff 0 i : ℝ) : ℂ)) *
        ((∏ i, (physHermite (n i) (x i / Q.ξ i) : ℂ)) * Q.eigenfunction 0 x) := by
  rw [Q.eigenfunction_apply_ofReal, Q.eigenfunction_zero_apply_ofReal]
  push_cast
  rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h0 : (Q.eigenCoeff 0 i : ℂ) ≠ 0 := by exact_mod_cast Q.eigenCoeff_ne_zero 0 i
  field_simp

/-!

### D.2. Orthogonality against multivariate polynomials

-/

/-- Inner product of `Q.eigenstate n` with an `L²` vector `ψ` as an integral over `Space d`. -/
lemma inner_eigenstate_eq_integral (ψ : Q.HS) :
    ⟪(Q.eigenstate n : Q.HS), ψ⟫_ℂ = ∫ x, Q.eigenfunction n x * ψ x := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [
    SchwartzSubmodule.schwartzEquiv_coe_ae (μ := MeasureTheory.volume) (Q.eigenfunction n)
  ] with x hx
  rw [eigenstate_eq, hx, RCLike.inner_apply, Q.star_eigenfunction_apply, mul_comm]

/-- Pointwise product of `Q.eigenfunction n` with any `ψ : Q.HS` is integrable on `Space d`. -/
lemma integrable_eigenfunction_mul (ψ : Q.HS) :
    MeasureTheory.Integrable (fun x => Q.eigenfunction n x * ψ x) :=
  ((Q.eigenfunction n).memLp 2 two_ne_zero MeasureTheory.volume).integrable_mul
    (MeasureTheory.Lp.memLp ψ)

/-- Product of Hermite polynomials with `Q.eigenfunction 0 * ψ` is integrable for `ψ : Q.HS`. -/
lemma integrable_prod_physHermite_mul_zero (ψ : Q.HS) :
    MeasureTheory.Integrable (fun x =>
      (∏ i, (physHermite (n i) (x i / Q.ξ i) : ℂ)) * (Q.eigenfunction 0 x * ψ x)) := by
  set c : ℂ := ∏ i, ((Q.eigenCoeff n i / Q.eigenCoeff 0 i : ℝ) : ℂ)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    exact_mod_cast div_ne_zero (Q.eigenCoeff_ne_zero n i) (Q.eigenCoeff_ne_zero 0 i)
  have heq : (fun x => (∏ i, (physHermite (n i) (x i / Q.ξ i) : ℂ)) * (Q.eigenfunction 0 x * ψ x))
      = fun x => c⁻¹ * (Q.eigenfunction n x * ψ x) := by
    funext x
    rw [Q.eigenfunction_eq_const_mul_hermite_mul_zero n x]
    change _ = c⁻¹ * ((c * _) * ψ x)
    rw [mul_assoc, inv_mul_cancel_left₀ hc, mul_assoc]
  rw [heq]
  exact (Q.integrable_eigenfunction_mul n ψ).const_mul c⁻¹

/-- If `ψ` is orthogonal to every `Q.eigenstate n`, then `Q.eigenfunction 0 * ψ` integrates to zero
against every product of rescaled Hermite polynomials. -/
lemma integral_prod_physHermite_mul_zero_eq_zero {ψ : Q.HS}
    (horth : ∀ m : Fin d → ℕ, ⟪(Q.eigenstate m : Q.HS), ψ⟫_ℂ = 0) :
    ∫ x, (∏ i, (physHermite (n i) (x i / Q.ξ i) : ℂ)) * (Q.eigenfunction 0 x * ψ x) = 0 := by
  set c : ℂ := ∏ i, ((Q.eigenCoeff n i / Q.eigenCoeff 0 i : ℝ) : ℂ)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    exact_mod_cast div_ne_zero (Q.eigenCoeff_ne_zero n i) (Q.eigenCoeff_ne_zero 0 i)
  have hint := horth n
  rw [Q.inner_eigenstate_eq_integral n ψ] at hint
  have hrew : (fun x => Q.eigenfunction n x * ψ x) = fun x =>
      c * ((∏ i, (physHermite (n i) (x i / Q.ξ i) : ℂ)) * (Q.eigenfunction 0 x * ψ x)) := by
    funext x
    rw [Q.eigenfunction_eq_const_mul_hermite_mul_zero n x]
    change (c * _) * ψ x = _
    rw [mul_assoc, mul_assoc]
  rw [hrew, MeasureTheory.integral_const_mul, mul_eq_zero] at hint
  exact hint.resolve_left hc

/-- Every coordinate monomial `∏ i, yᵢ ^ mᵢ` is a finite `ℂ`-linear combination of multivariate
Hermite polynomials `∏ i, H_{kᵢ}(yᵢ)`. -/
lemma exists_finset_prod_pow_eq_sum_prod_physHermite (m : Fin d → ℕ) :
    ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ), ∀ y : Fin d → ℝ,
      (∏ i, (y i : ℂ) ^ m i) =
        ∑ k ∈ s, c k * ∏ i, (physHermite (k i) (y i) : ℂ) := by
  have hspan (i : Fin d) : ∃ a : ℕ →₀ ℝ, ∀ t : ℝ,
      t ^ m i = ∑ k ∈ a.support, a k * physHermite k t := by
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (polynomial_mem_physHermite_span (Polynomial.X ^ m i))
    refine ⟨a, fun t => ?_⟩
    have ht := congrFun ha t
    simpa [Finsupp.sum] using ht.symm
  choose a ha using hspan
  refine ⟨Fintype.piFinset (fun i => (a i).support), fun k => ∏ i, (a i (k i) : ℂ), fun y => ?_⟩
  have hy (i : Fin d) : (y i : ℂ) ^ m i =
      ∑ k ∈ (a i).support, (a i k : ℂ) * (physHermite k (y i) : ℂ) := by
    exact_mod_cast ha i (y i)
  simp_rw [hy, Finset.prod_univ_sum, Finset.prod_mul_distrib]

/-- Product of any coordinate monomial `∏ i, xᵢ ^ mᵢ` with `Q.eigenfunction 0 * ψ` is integrable. -/
lemma integrable_prod_pow_mul_zero (m : Fin d → ℕ) (ψ : Q.HS) :
    MeasureTheory.Integrable (fun x =>
      (∏ i, (x i : ℂ) ^ m i) * (Q.eigenfunction 0 x * ψ x)) := by
  obtain ⟨s, c, hc⟩ := exists_finset_prod_pow_eq_sum_prod_physHermite m
  set ξp : ℂ := ∏ i, (Q.ξ i : ℂ) ^ m i
  have heq : (fun x => (∏ i, (x i : ℂ) ^ m i) * (Q.eigenfunction 0 x * ψ x)) =
      fun x => ∑ k ∈ s, (ξp * c k) *
        ((∏ i, (physHermite (k i) (x i / Q.ξ i) : ℂ)) * (Q.eigenfunction 0 x * ψ x)) := by
    funext x
    have hx : (∏ i, (x i : ℂ) ^ m i) = ξp * ∏ i, ((x i / Q.ξ i : ℝ) : ℂ) ^ m i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hξ := Q.ξ_ofReal_ne_zero i
      push_cast
      rw [← mul_pow, mul_div_cancel₀ _ hξ]
    rw [hx, hc (fun i => x i / Q.ξ i), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  exact MeasureTheory.integrable_finsetSum s fun k _ =>
    (Q.integrable_prod_physHermite_mul_zero k ψ).const_mul _

/-- If `ψ` is orthogonal to every `Q.eigenstate n`, then `Q.eigenfunction 0 * ψ` integrates to zero
against every coordinate monomial `∏ i, xᵢ ^ mᵢ`. -/
lemma integral_prod_pow_mul_zero_eq_zero (m : Fin d → ℕ) {ψ : Q.HS}
    (horth : ∀ k : Fin d → ℕ, ⟪(Q.eigenstate k : Q.HS), ψ⟫_ℂ = 0) :
    ∫ x, (∏ i, (x i : ℂ) ^ m i) * (Q.eigenfunction 0 x * ψ x) = 0 := by
  obtain ⟨s, c, hc⟩ := exists_finset_prod_pow_eq_sum_prod_physHermite m
  set ξp : ℂ := ∏ i, (Q.ξ i : ℂ) ^ m i
  have heq : (fun x => (∏ i, (x i : ℂ) ^ m i) * (Q.eigenfunction 0 x * ψ x)) =
      fun x => ∑ k ∈ s, (ξp * c k) *
        ((∏ i, (physHermite (k i) (x i / Q.ξ i) : ℂ)) * (Q.eigenfunction 0 x * ψ x)) := by
    funext x
    have hx : (∏ i, (x i : ℂ) ^ m i) = ξp * ∏ i, ((x i / Q.ξ i : ℝ) : ℂ) ^ m i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hξ := Q.ξ_ofReal_ne_zero i
      push_cast
      rw [← mul_pow, mul_div_cancel₀ _ hξ]
    rw [hx, hc (fun i => x i / Q.ξ i), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [heq, MeasureTheory.integral_finsetSum s fun k _ =>
    (Q.integrable_prod_physHermite_mul_zero k ψ).const_mul _]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MeasureTheory.integral_const_mul, Q.integral_prod_physHermite_mul_zero_eq_zero k horth,
    mul_zero]

/-!

### D.3. Vanishing Fourier transform and completeness

-/

/-- Auxiliary oscillator with half the mass, whose ground state has squared length scale `2 ξᵢ²`
and supplies an integrable `L²` Gaussian envelope for dominated convergence. -/
private def halfMass : HarmonicOscillator d where
  m := Q.m / 2
  hm := half_pos Q.hm
  ω := Q.ω
  hω := Q.hω

private lemma halfMass_ξ_sq (i : Fin d) : (Q.halfMass.ξ i) ^ 2 = 2 * (Q.ξ i) ^ 2 := by
  rw [ξ_sq, ξ_sq]
  show ℏ / (Q.m / 2 * Q.ω i) = 2 * (ℏ / (Q.m * Q.ω i))
  ring

/-- Product over coordinates of degree-`< N` Taylor polynomials of `exp (-2π i kᵢ xᵢ)`. -/
private def expPartialProd (k : Space d) (N : ℕ) (x : Space d) : ℂ :=
  ∏ i : Fin d, ∑ r ∈ Finset.range N,
    (-2 * Real.pi * I * (k i : ℂ) * (x i : ℂ)) ^ r / (r ! : ℂ)

private lemma tendsto_expPartialProd (k : Space d) (x : Space d) :
    Filter.Tendsto (fun N => expPartialProd k N x) Filter.atTop
      (nhds (cexp (↑(-2 * Real.pi * inner ℝ x k) * I))) := by
  have hexp : cexp (↑(-2 * Real.pi * inner ℝ x k) * I) =
      ∏ i : Fin d, cexp (-2 * Real.pi * I * (k i : ℂ) * (x i : ℂ)) := by
    rw [← Complex.exp_sum, Space.inner_eq_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  refine tendsto_finsetProd Finset.univ fun i _ => ?_
  simp only [Complex.exp_def, Complex.exp']
  exact CauSeq.tendsto_limit _

private lemma norm_expPartialProd_le (k : Space d) (N : ℕ) (x : Space d) :
    ‖expPartialProd k N x‖ ≤ ∏ i : Fin d, Real.exp (2 * Real.pi * |k i * x i|) := by
  rw [expPartialProd, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  calc
    ‖∑ r ∈ Finset.range N, (-2 * Real.pi * I * (k i : ℂ) * (x i : ℂ)) ^ r / (r ! : ℂ)‖
      ≤ ∑ r ∈ Finset.range N,
          ‖-2 * (Real.pi : ℂ) * I * (k i : ℂ) * (x i : ℂ)‖ ^ r / (r ! : ℝ) :=
        norm_sum_le_of_le _ fun r _ => by rw [norm_div, norm_pow, RCLike.norm_natCast]
    _ ≤ Real.exp ‖-2 * (Real.pi : ℂ) * I * (k i : ℂ) * (x i : ℂ)‖ :=
        Real.sum_le_exp_of_nonneg (norm_nonneg _) N
    _ = Real.exp (2 * Real.pi * |k i * x i|) := by
        congr 1
        rw [show -2 * (Real.pi : ℂ) * I * (k i : ℂ) * (x i : ℂ) =
          (-(2 * Real.pi * (k i * x i) : ℝ) : ℂ) * I by push_cast; ring]
        rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private lemma norm_exp_abs_mul_eigenfunction_zero_le (k : Space d) (x : Space d) :
    (∏ i : Fin d, Real.exp (2 * Real.pi * |k i * x i|)) * ‖Q.eigenfunction 0 x‖ ≤
      (∏ i : Fin d, Real.exp ((2 * Real.pi * k i * Q.ξ i) ^ 2) *
        (Q.eigenCoeff 0 i / Q.halfMass.eigenCoeff 0 i)) *
        ‖Q.halfMass.eigenfunction 0 x‖ := by
  rw [Q.norm_eigenfunction_zero_apply, Q.halfMass.norm_eigenfunction_zero_apply,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun i _ => mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (Q.eigenCoeff_pos 0 i).le (Real.exp_nonneg _)))
    fun i _ => ?_
  have hξ : 0 < Q.ξ i := Q.ξ_pos i
  have hξ_ne : Q.ξ i ≠ 0 := hξ.ne'
  have hhalf : (x i / Q.halfMass.ξ i) ^ 2 = 2⁻¹ * (x i / Q.ξ i) ^ 2 := by
    rw [div_pow, div_pow, Q.halfMass_ξ_sq i]
    ring
  have hsq : 2 * Real.pi * |k i * x i| - 2⁻¹ * (x i / Q.ξ i) ^ 2 ≤
      (2 * Real.pi * k i * Q.ξ i) ^ 2 - 2⁻¹ * (x i / Q.halfMass.ξ i) ^ 2 := by
    rw [hhalf]
    have hnonneg : 0 ≤ (|x i| / Q.ξ i - 4 * Real.pi * |k i| * Q.ξ i) ^ 2 := sq_nonneg _
    have hexp1 : (|x i| / Q.ξ i) ^ 2 = (x i / Q.ξ i) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    have hexp2 : (|x i| / Q.ξ i) * (4 * Real.pi * |k i| * Q.ξ i) =
        4 * Real.pi * |k i * x i| := by
      rw [abs_mul]
      field_simp
    have hexp3 : (4 * Real.pi * |k i| * Q.ξ i) ^ 2 =
        4 * (2 * Real.pi * k i * Q.ξ i) ^ 2 := by
      have hk2 : |k i| ^ 2 = k i ^ 2 := sq_abs (k i)
      linear_combination 16 * Real.pi ^ 2 * Q.ξ i ^ 2 * hk2
    linarith
  have hc0 : Q.halfMass.eigenCoeff 0 i ≠ 0 := Q.halfMass.eigenCoeff_ne_zero 0 i
  calc
    Real.exp (2 * Real.pi * |k i * x i|) *
        (Q.eigenCoeff 0 i * Real.exp (-2⁻¹ * (x i / Q.ξ i) ^ 2))
      = Q.eigenCoeff 0 i *
          Real.exp (2 * Real.pi * |k i * x i| - 2⁻¹ * (x i / Q.ξ i) ^ 2) := by
        rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg, neg_mul]
    _ ≤ Q.eigenCoeff 0 i *
          Real.exp ((2 * Real.pi * k i * Q.ξ i) ^ 2 - 2⁻¹ * (x i / Q.halfMass.ξ i) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (Q.eigenCoeff_pos 0 i).le
    _ = Real.exp ((2 * Real.pi * k i * Q.ξ i) ^ 2) *
          (Q.eigenCoeff 0 i / Q.halfMass.eigenCoeff 0 i) *
          (Q.halfMass.eigenCoeff 0 i * Real.exp (-2⁻¹ * (x i / Q.halfMass.ξ i) ^ 2)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        field_simp

private lemma integral_expPartialProd_mul_eq_zero (k : Space d) (N : ℕ) {ψ : Q.HS}
    (horth : ∀ m : Fin d → ℕ, ⟪(Q.eigenstate m : Q.HS), ψ⟫_ℂ = 0) :
    ∫ x, expPartialProd k N x * (Q.eigenfunction 0 x * ψ x) = 0 := by
  have heq : (fun x => expPartialProd k N x * (Q.eigenfunction 0 x * ψ x)) =
      fun x => ∑ m ∈ Fintype.piFinset (fun _ : Fin d => Finset.range N),
        (∏ i, (-2 * Real.pi * I * (k i : ℂ)) ^ m i / ((m i)! : ℂ)) *
          ((∏ i, (x i : ℂ) ^ m i) * (Q.eigenfunction 0 x * ψ x)) := by
    funext x
    rw [expPartialProd, Finset.prod_univ_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hprod : (∏ i, (-2 * Real.pi * I * (k i : ℂ) * (x i : ℂ)) ^ m i / ((m i)! : ℂ)) =
        (∏ i, (-2 * Real.pi * I * (k i : ℂ)) ^ m i / ((m i)! : ℂ)) *
          ∏ i, (x i : ℂ) ^ m i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, mul_div_right_comm]
    rw [hprod, mul_assoc]
  rw [heq, MeasureTheory.integral_finsetSum _ fun m _ =>
    (Q.integrable_prod_pow_mul_zero m ψ).const_mul _]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MeasureTheory.integral_const_mul, Q.integral_prod_pow_mul_zero_eq_zero m horth, mul_zero]

/-- If `ψ : Q.HS` is orthogonal to every Cartesian eigenstate `Q.eigenstate n`, then the Fourier
transform of `Q.eigenfunction 0 * ψ` vanishes identically on `Space d`. -/
lemma fourier_eigenfunction_zero_mul_eq_zero {ψ : Q.HS}
    (horth : ∀ m : Fin d → ℕ, ⟪(Q.eigenstate m : Q.HS), ψ⟫_ℂ = 0) :
    FourierTransform.fourier (fun x => Q.eigenfunction 0 x * ψ x) = 0 := by
  funext k
  rw [Pi.zero_apply, Real.fourier_eq']
  simp only [smul_eq_mul]
  set C : ℝ := ∏ i : Fin d, Real.exp ((2 * Real.pi * k i * Q.ξ i) ^ 2) *
    (Q.eigenCoeff 0 i / Q.halfMass.eigenCoeff 0 i)
  let bound : Space d → ℝ := fun x => C * ‖Q.halfMass.eigenfunction 0 x * ψ x‖
  have hdom : Filter.Tendsto
      (fun N => ∫ x, expPartialProd k N x * (Q.eigenfunction 0 x * ψ x))
      Filter.atTop
      (nhds (∫ x, cexp (↑(-2 * Real.pi * inner ℝ x k) * I) * (Q.eigenfunction 0 x * ψ x))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · intro N
      have hcont : Continuous (expPartialProd k N) := by
        unfold expPartialProd
        fun_prop
      exact hcont.aestronglyMeasurable.mul (Q.integrable_eigenfunction_mul 0 ψ).1
    · exact (Q.halfMass.integrable_eigenfunction_mul 0 ψ).norm.const_mul C
    · intro N
      filter_upwards with x
      rw [norm_mul, norm_mul]
      calc
        ‖expPartialProd k N x‖ * (‖Q.eigenfunction 0 x‖ * ‖ψ x‖)
          = (‖expPartialProd k N x‖ * ‖Q.eigenfunction 0 x‖) * ‖ψ x‖ := by ring
        _ ≤ ((∏ i : Fin d, Real.exp (2 * Real.pi * |k i * x i|)) * ‖Q.eigenfunction 0 x‖) *
              ‖ψ x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_expPartialProd_le k N x) (norm_nonneg _))
              (norm_nonneg _)
        _ ≤ (C * ‖Q.halfMass.eigenfunction 0 x‖) * ‖ψ x‖ :=
            mul_le_mul_of_nonneg_right
              (Q.norm_exp_abs_mul_eigenfunction_zero_le k x) (norm_nonneg _)
        _ = bound x := by rw [mul_assoc, ← norm_mul]
    · filter_upwards with x
      exact (tendsto_expPartialProd k x).mul_const _
  have hzero : (fun N => ∫ x, expPartialProd k N x * (Q.eigenfunction 0 x * ψ x)) =
      fun _ => (0 : ℂ) := funext fun N => Q.integral_expPartialProd_mul_eq_zero k N horth
  rw [hzero] at hdom
  exact tendsto_nhds_unique hdom tendsto_const_nhds

/-- Any function in `L¹(Space d) ∩ L²(Space d)` whose Fourier transform vanishes identically is
zero almost everywhere. -/
private lemma ae_eq_zero_of_fourier_eq_zero {h : Space d → ℂ}
    (hh_int : MeasureTheory.Integrable h)
    (hh_memLp : MeasureTheory.MemLp h 2 MeasureTheory.volume)
    (hfour : FourierTransform.fourier h = 0) :
    h =ᵐ[MeasureTheory.volume] 0 := by
  set w : SpaceDHilbertSpace d := hh_memLp.toLp h
  have hfeq (g : Space d → ℂ) (u : Space d) :
      FourierTransform.fourier g u =
        VectorFourier.fourierIntegral Real.fourierChar MeasureTheory.volume
          (innerₗ (Space d)) g u := by
    rw [Real.fourier_eq', Real.vector_fourierIntegral_eq_integral_exp_smul]
    rfl
  have hw_schwartz : ∀ θ : 𝓢(Space d, ℂ), ⟪schwartzIncl MeasureTheory.volume θ, w⟫_ℂ = 0 := by
    intro θ
    let θc : 𝓢(Space d, ℂ) := θ.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap
    let η : 𝓢(Space d, ℂ) := FourierTransform.fourierInv θc
    have hη : FourierTransform.fourier (η : Space d → ℂ) = (θc : Space d → ℂ) := by
      rw [← SchwartzMap.fourier_coe]
      exact congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq θc)
    have hinner : ⟪schwartzIncl MeasureTheory.volume θ, w⟫_ℂ =
        ∫ x, FourierTransform.fourier (η : Space d → ℂ) x * h x := by
      rw [MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [
        SchwartzSubmodule.schwartzEquiv_coe_ae (μ := MeasureTheory.volume) θ,
        hh_memLp.coeFn_toLp
      ] with x hθ hw
      rw [← SchwartzSubmodule.schwartzEquiv_apply_coe, hθ, hw, RCLike.inner_apply, mul_comm, hη]
      rfl
    have hlflip : (innerₗ (Space d)).flip = innerₗ (Space d) := by ext; simp
    have hf := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
      Real.continuous_fourierChar continuous_inner
      (η.integrable (μ := MeasureTheory.volume)) hh_int
    rw [hlflip] at hf
    have hflip : ∫ x, FourierTransform.fourier (η : Space d → ℂ) x * h x =
        ∫ k, η k * FourierTransform.fourier h k := by
      simp_rw [hfeq]
      simpa only [smul_eq_mul] using hf
    rw [hinner, hflip, hfour]
    simp
  have hw_zero_on :
      (SchwartzSubmodule d : Set (SpaceDHilbertSpace d)) ⊆
        {u : SpaceDHilbertSpace d | ⟪u, w⟫_ℂ = 0} := by
    rintro u ⟨θ, rfl⟩
    exact hw_schwartz θ
  have hclosed : _root_.IsClosed {u : SpaceDHilbertSpace d | ⟪u, w⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have htop := closure_minimal hw_zero_on hclosed
  rw [(SchwartzSubmodule.dense d MeasureTheory.volume).closure_eq] at htop
  have hw_eq_zero : w = 0 := inner_self_eq_zero.mp (htop (Set.mem_univ w))
  filter_upwards [hh_memLp.coeFn_toLp, MeasureTheory.Lp.coeFn_zero ℂ 2 MeasureTheory.volume]
    with x hx hz
  rw [← hx, show hh_memLp.toLp h = w from rfl, hw_eq_zero, hz]

/-- An `L²` vector orthogonal to every Cartesian eigenstate `Q.eigenstate n` is zero. -/
lemma eq_zero_of_orthogonal_eigenstate {ψ : Q.HS}
    (horth : ∀ m : Fin d → ℕ, ⟪(Q.eigenstate m : Q.HS), ψ⟫_ℂ = 0) :
    ψ = 0 := by
  have hae := ae_eq_zero_of_fourier_eq_zero (Q.integrable_eigenfunction_mul 0 ψ)
    (((Q.eigenfunction 0).memLp ⊤ ENNReal.top_ne_zero MeasureTheory.volume).mul
      (MeasureTheory.Lp.memLp ψ))
    (Q.fourier_eigenfunction_zero_mul_eq_zero horth)
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [hae, MeasureTheory.Lp.coeFn_zero ℂ 2 MeasureTheory.volume] with x hx hz
  rw [hz, Pi.zero_apply]
  exact (mul_eq_zero.mp hx).resolve_left (Q.eigenfunction_zero_ne_zero x)

/-- The Cartesian energy eigenstates form an orthonormal family in `Q.HS`. -/
lemma eigenstates_orthonormal' : Orthonormal ℂ (fun n => (Q.eigenstate n : Q.HS)) := by
  rw [orthonormal_iff_ite]
  intro n n'
  rw [Q.eigenstates_orthonormal n n', KroneckerDelta.kroneckerDelta]
  split_ifs <;> simp

/-- The orthogonal complement of the span of the Cartesian eigenstates is trivial. -/
lemma eigenstate_span_orthogonal_eq_bot :
    (Submodule.span ℂ (Set.range fun n => (Q.eigenstate n : Q.HS)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  refine Q.eq_zero_of_orthogonal_eigenstate fun n => ?_
  exact (Submodule.mem_orthogonal _ _).mp hψ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Completeness of the Cartesian energy eigenstates: the closure of their linear span is all of
`Q.HS`. -/
@[simp]
lemma eigenstate_span_topologicalClosure :
    (Submodule.span ℂ (Set.range fun n => (Q.eigenstate n : Q.HS))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  exact Q.eigenstate_span_orthogonal_eq_bot

/-- The Cartesian energy eigenstates packaged as a `HilbertBasis` of `Q.HS`. -/
def eigenstateBasis : HilbertBasis (Fin d → ℕ) ℂ Q.HS :=
  HilbertBasis.mkOfOrthogonalEqBot Q.eigenstates_orthonormal' Q.eigenstate_span_orthogonal_eq_bot

@[simp]
lemma eigenstateBasis_apply : Q.eigenstateBasis n = (Q.eigenstate n : Q.HS) := by
  simp [eigenstateBasis]

/-!

## E. Essential self-adjointness, spectrum, and ground-state non-degeneracy

-/

/-!

### E.1. Essential self-adjointness of number operators and Hamiltonian

-/

/-- Eigenvalue equation for the unbounded number operator `Q.numberOperator i` on `Q.eigenstate n`.
-/
lemma numberOperator_eigenstate (i : Fin d) :
    Q.numberOperator i (Q.eigenstate n) = ((n i : ℕ) : ℂ) • (Q.eigenstate n : Q.HS) := by
  rw [numberOperator_apply, eigenstate_eq, LinearEquiv.symm_apply_apply, number_eigenfunction,
    map_smul, Submodule.coe_smul]

/-- Each number operator `Q.numberOperator i` is essentially self-adjoint on the Schwartz
submodule. -/
lemma numberOperator_isEssentiallySelfAdjoint (i : Fin d) :
    (Q.numberOperator i).IsEssentiallySelfAdjoint :=
  (Q.numberOperator_isSymmetric i).isEssentiallySelfAdjoint_of_hilbertBasis Q.eigenstateBasis
    (fun n => Q.eigenstateBasis_apply n) (fun n => Q.numberOperator_eigenstate n i)

/-- The Hamiltonian `Q.hamiltonian` is essentially self-adjoint on its domain (`SchwartzSubmodule`).
-/
lemma hamiltonian_isEssentiallySelfAdjoint : Q.hamiltonian.IsEssentiallySelfAdjoint :=
  Q.hamiltonian_isSymmetric.isEssentiallySelfAdjoint_of_hilbertBasis Q.eigenstateBasis
    (fun n => Q.eigenstateBasis_apply n)
    (fun n => Q.hamiltonian_eigenstate n (Q.eigenstate_mem_hamiltonian_domain n))

/-- The closure `Q.hamiltonian.closure` is self-adjoint. -/
lemma hamiltonian_closure_isSelfAdjoint : IsSelfAdjoint Q.hamiltonian.closure :=
  Q.hamiltonian_isEssentiallySelfAdjoint

/-!

### E.2. Closedness of the eigenvalue set and exact spectrum

-/

/-- Point spectrum of the symmetric Hamiltonian `Q.hamiltonian` before closure. -/
lemma pointSpectrum_hamiltonian :
    LinearPMap.pointSpectrum Q.hamiltonian = Complex.ofReal '' Set.range Q.eigenEnergy := by
  rw [Q.hamiltonian_isSymmetric.pointSpectrum_eq_of_hilbertBasis Q.eigenstateBasis
    (fun n => Q.eigenstateBasis_apply n)
    (fun n => Q.hamiltonian_eigenstate n (Q.eigenstate_mem_hamiltonian_domain n))]
  ext z
  simp

/-- Point spectrum of the self-adjoint Hamiltonian `Q.hamiltonian.closure`:
`σᵖ Q.hamiltonian.closure = Complex.ofReal '' Set.range Q.eigenEnergy`. -/
lemma pointSpectrum_hamiltonian_closure :
    LinearPMap.pointSpectrum Q.hamiltonian.closure =
      Complex.ofReal '' Set.range Q.eigenEnergy := by
  rw [Q.hamiltonian_isSymmetric.pointSpectrum_closure_eq_of_hilbertBasis Q.eigenstateBasis
    (fun n => Q.eigenstateBasis_apply n)
    (fun n => Q.hamiltonian_eigenstate n (Q.eigenstate_mem_hamiltonian_domain n))]
  ext z
  simp

/-- Every quantum-number tuple `n` satisfies `ℏ ωᵢ nᵢ ≤ Q.eigenEnergy n`. -/
lemma mul_natCast_le_eigenEnergy (i : Fin d) :
    ℏ * Q.ω i * (n i : ℝ) ≤ Q.eigenEnergy n := by
  rw [eigenEnergy_eq]
  have hle : ℏ * Q.ω i * (n i : ℝ) ≤ ℏ * Q.ω i * ((n i : ℝ) + 1 / 2) := by
    have hpos : 0 < ℏ * Q.ω i := mul_pos ℏ_pos (Q.ω_pos i)
    linarith
  exact hle.trans (Finset.single_le_sum
    (fun j _ => mul_nonneg (mul_nonneg ℏ_pos.le (Q.ω_nonneg j))
      (add_nonneg (Nat.cast_nonneg _) (by norm_num)))
    (Finset.mem_univ i))

/-- The set of energy eigenvalues `Complex.ofReal '' Set.range Q.eigenEnergy` is closed in `ℂ`. -/
lemma isClosed_range_ofReal_eigenEnergy :
    _root_.IsClosed (Set.range fun n : Fin d → ℕ => (Q.eigenEnergy n : ℂ)) := by
  refine IsSeqClosed.isClosed fun u z hu hlim => ?_
  choose m hm using hu
  have hre : Filter.Tendsto (fun k => Q.eigenEnergy (m k)) Filter.atTop (nhds z.re) := by
    have h1 := (Complex.continuous_re.tendsto z).comp hlim
    have heq : Complex.re ∘ u = fun k => Q.eigenEnergy (m k) := by
      funext k
      simp [← hm k]
    rwa [heq] at h1
  obtain ⟨B, hB⟩ := hre.bddAbove_range
  let S : Finset (Fin d → ℕ) := Fintype.piFinset fun i =>
    Finset.range (⌊max B 0 / (ℏ * Q.ω i)⌋₊ + 1)
  have hmS (k : ℕ) : m k ∈ S := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hω : 0 < ℏ * Q.ω i := mul_pos ℏ_pos (Q.ω_pos i)
    have hbound : (m k i : ℝ) ≤ max B 0 / (ℏ * Q.ω i) := by
      rw [le_div_iff₀' hω]
      exact (Q.mul_natCast_le_eigenEnergy (m k) i).trans
        ((hB ⟨k, rfl⟩).trans (le_max_left B 0))
    exact_mod_cast hbound.trans_lt (Nat.lt_floor_add_one (max B 0 / (ℏ * Q.ω i)))
  have himg_closed : _root_.IsClosed ((fun n => (Q.eigenEnergy n : ℂ)) '' (S : Set (Fin d → ℕ))) :=
    (S.finite_toSet.image _).isClosed
  have hz_mem : z ∈ (fun n => (Q.eigenEnergy n : ℂ)) '' (S : Set (Fin d → ℕ)) :=
    himg_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k => ⟨m k, hmS k, hm k⟩)
  rcases hz_mem with ⟨n, -, rfl⟩
  exact ⟨n, rfl⟩

/-- Full spectrum of the self-adjoint Hamiltonian `Q.hamiltonian.closure`:
`σ Q.hamiltonian.closure = Complex.ofReal '' Set.range Q.eigenEnergy`. -/
lemma spectrum_hamiltonian_closure :
    LinearPMap.spectrum Q.hamiltonian.closure = Complex.ofReal '' Set.range Q.eigenEnergy := by
  rw [Q.hamiltonian_isSymmetric.spectrum_closure_eq_range_of_hilbertBasis Q.eigenstateBasis
    (fun n => Q.eigenstateBasis_apply n)
    (fun n => Q.hamiltonian_eigenstate n (Q.eigenstate_mem_hamiltonian_domain n))
    Q.isClosed_range_ofReal_eigenEnergy]
  ext z
  simp

/-!

### E.3. Non-degeneracy of the ground state

-/

/-- Every excited state `n ≠ 0` has strictly greater energy than the ground state `0`. -/
lemma eigenEnergy_zero_lt_of_ne_zero (hn : n ≠ 0) :
    Q.eigenEnergy 0 < Q.eigenEnergy n :=
  Q.eigenEnergy_strictMono (lt_of_le_of_ne (fun _ => Nat.zero_le _) hn.symm)

/-- The ground-state eigenspace `ker (Q.hamiltonian.closure - E₀ • 1)` is spanned by
`Q.eigenstate 0`. -/
lemma mem_ker_hamiltonian_closure_sub_ground_iff
    (ψ : (Q.hamiltonian.closure - (Q.eigenEnergy 0 : ℂ) • 1).domain) :
    ψ ∈ (Q.hamiltonian.closure - (Q.eigenEnergy 0 : ℂ) • 1).toFun.ker ↔
      (ψ : Q.HS) ∈ Submodule.span ℂ {(Q.eigenstate 0 : Q.HS)} := by
  have h := Q.hamiltonian_isSymmetric.mem_ker_closure_sub_iff_mem_span_singleton_of_hilbertBasis
    Q.eigenstateBasis (fun n => Q.eigenstateBasis_apply n)
    (fun n => Q.hamiltonian_eigenstate n (Q.eigenstate_mem_hamiltonian_domain n))
    (i₀ := (0 : Fin d → ℕ))
    (fun n hn => Complex.ofReal_inj.not.mpr (Q.eigenEnergy_zero_lt_of_ne_zero n hn).ne') ψ
  rwa [Q.eigenstateBasis_apply 0] at h

/-- Non-degeneracy of the ground state: every eigenvector of the self-adjoint Hamiltonian
`Q.hamiltonian.closure` with eigenvalue `Q.eigenEnergy 0` is a nonzero scalar multiple of
`Q.eigenstate 0`. -/
lemma groundState_nondegenerate {ψ : Q.hamiltonian.closure.domain}
    (hψ : Q.hamiltonian.closure.IsEigenvector ψ (Q.eigenEnergy 0)) :
    ∃ c : ℂ, c ≠ 0 ∧ (ψ : Q.HS) = c • (Q.eigenstate 0 : Q.HS) := by
  let ψ' : (Q.hamiltonian.closure - (Q.eigenEnergy 0 : ℂ) • 1).domain :=
    ⟨ψ, ψ.2, Submodule.mem_top⟩
  have hker : ψ' ∈ (Q.hamiltonian.closure - (Q.eigenEnergy 0 : ℂ) • 1).toFun.ker := by
    rw [LinearMap.mem_ker, LinearPMap.toFun_eq_coe, LinearPMap.sub_apply]
    simpa [ψ'] using sub_eq_zero.mpr hψ.apply_eq
  rw [Q.mem_ker_hamiltonian_closure_sub_ground_iff ψ', Submodule.mem_span_singleton] at hker
  obtain ⟨c, hc⟩ := hker
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hψ.ne_zero (by simpa [ψ'] using hc.symm)

end HarmonicOscillator
end QuantumMechanics
end
