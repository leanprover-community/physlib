/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.DampedMoment
public import PhyslibAlpha.QFT.InIn.Convergence

/-!
# Contact moments at fixed total energy

Evaluate the regulated time integral and remove the regulator in the branch sum.

## i. Overview

Write t = −τ > 0. For bulk-to-boundary ordering the oscillating legs
contribute exp(i K t), where K is the sum of their frequencies. A complex
coefficient C and power t^s include the remaining factors of the vertex.
Re s > −1 ensures convergence at late times. Positive damping controls
the past. For K ≠ 0 the Abel limit uses the principal power of −i K.
Raising s by two multiplies the Abel amplitude by −(s + 1)(s + 2)/K².
For real s this reverses the sign. For complex s the Gamma factors can
also change the phase when comparing local sources of different spins.

## ii. Key results

- `integral_contactKernel` gives absolute convergence and the complex amplitude.
- `contactSum_tendsto` removes the regulator in the in-in expectation value.
- `hasRegulatedContact_kernel` computes the Abel value for a power of time.

## iii. Table of contents

- A. A regulated vertex
- B. Abel limits

## iv. References

- Chen, Wang and Xianyu, [Schwinger-Keldysh Diagrammatics for
  Primordial Perturbations](https://arxiv.org/pdf/1703.10166v2#page=16),
  Sec. 2.3. [ref: chen2017]
-/

open Complex Filter MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. A regulated vertex
-/

/-- Bulk-to-boundary product for one power of time and total energy K.
The damping factor occurs once per vertex. -/
def contactKernel (C s : ℂ) (K ε t : ℝ) : ℂ :=
  C * ((t : ℂ)^s * exp (I * K * t) * exp (-(ε : ℂ) * t))

/-- The late endpoint and the damped past yield an absolutely convergent integral. -/
lemma integral_contactKernel (C : ℂ) {s : ℂ} (hs : -1 < s.re) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    IntegrableOn (contactKernel C s K ε) (Ioi 0) ∧
    (∫ t in Ioi 0, contactKernel C s K ε t) =
      C * (((ε : ℂ) - I * K)^(-(s + 1)) * Gamma (s + 1)) := by
  have ha : 0 < (s + 1).re := by simpa using neg_lt_iff_pos_add.mp hs
  have hz : 0 < ((ε : ℂ) - I * K).re := by simpa using he
  have h : contactKernel C s K ε =
      fun t => C * DampedMoment.kernel (s + 1) (ε - I * K) t := by
    funext t
    rw [contactKernel, mul_assoc ((t : ℂ)^s), ← exp_add, DampedMoment.kernel, add_sub_cancel_right]
    ring_nf
  rw [h, integral_const_mul, ← DampedMoment.ray, DampedMoment.laplace ha hz]
  exact ⟨(DampedMoment.integrableOn_kernel ha hz).const_mul _, rfl⟩

/-!
## B. Abel limits
-/

/-- Abel value of the complex amplitude at nonzero total energy. -/
lemma integral_contactKernel_tendsto (C : ℂ) {s : ℂ} (hs : -1 < s.re) {K : ℝ} (hK : K ≠ 0) :
    Tendsto (fun ε => ∫ t in Ioi 0, contactKernel C s K ε t) (𝓝[>] 0)
      (𝓝 (C * ((-(I * K))^(-(s + 1)) * Gamma (s + 1)))) := by
  have h : Tendsto (fun ε : ℝ => (ε : ℂ) - I * K) (𝓝[>] 0) (𝓝 (-(I * K))) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).sub_const (I * K)
  have hz : -(I * K) ∈ slitPlane := mem_slitPlane_iff.mpr (.inr (by simpa using hK))
  refine (((h.cpow tendsto_const_nhds hz).mul_const _).const_mul C).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (integral_contactKernel C hs K he).2.symm

/-- The Hamiltonian branch weights project the Abel value onto −2g times
its imaginary part. -/
lemma contactSum_tendsto (g : ℝ) (C : ℂ) {s : ℂ} (hs : -1 < s.re) {K : ℝ} (hK : K ≠ 0) :
    Tendsto (fun ε => contactSum (volume.restrict (Ioi 0)) g (contactKernel C s K ε))
      (𝓝[>] 0) (𝓝 (ofReal (-2 * g * (C * ((-(I * K))^(-(s + 1)) * Gamma (s + 1))).im))) := by
  simp only [contactSum_eq]
  have h := (continuous_im.tendsto _).comp (integral_contactKernel_tendsto C hs hK)
  exact (continuous_ofReal.tendsto _).comp (h.const_mul (-2 * g))

/-- The damped time moment supplies both integrability at positive damping
and a limit at nonzero energy, including oscillatory undamped kernels. -/
lemma hasRegulatedContact_kernel (g : ℝ) (C : ℂ) {s : ℂ} (hs : -1 < s.re)
    {K : ℝ} (hK : K ≠ 0) :
    HasRegulatedContact (volume.restrict (Ioi 0)) g (contactKernel C s K) (𝓝[>] 0)
      (ofReal (-2 * g * (C * ((-(I * K))^(-(s + 1)) * Gamma (s + 1))).im)) := by
  refine ⟨?_, contactSum_tendsto g C hs hK⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (HasSeparateContact.of_integrable g (integral_contactKernel C hs K hε).1).integrable

end QFT.InIn
