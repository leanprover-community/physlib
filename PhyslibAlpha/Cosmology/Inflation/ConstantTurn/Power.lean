/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhyslibAlpha.Cosmology.Inflation.ConstantTurn.Basic
public import PhyslibAlpha.Cosmology.Inflation.TransferCoefficient

/-!
# Weak turns at fixed bare or effective mass

Compare two paths through the same unmixed model.

## i. Overview

Take the closed Gamma quotient as input for the frozen power. The mass
index depends on the effective mass in the momentum equations. At fixed
bare mass the effective mass squared increases by ℓ². Joint smoothness
of the principal-series expression and unit normalization along the
zero-turn axis make this drift invisible at quadratic order.

## ii. Key results

- `ratio_eq` pairs Gamma factors on the principal branch.
- `bare_sub_effective` bounds the effect of changing the mass prescription.
- `weak_ofBare` gives the transfer coefficient at fixed bare mass.

## iii. Table of contents

- A. The entropy index and normalized power
- B. Joint regularity
- C. Comparing the two mass prescriptions

## iv. References

- Huenupi et al., [Pushing the Primordial Frontier: Exact Linear Solutions in Multifield
  Inflation](https://arxiv.org/pdf/2606.18248v3#page=4), Eqs. (34), (36). [ref: huenupi2026]
- Chen and Wang,
  [Quasi-Single Field Inflation with Large Mass](https://arxiv.org/pdf/1205.0160#page=5),
  Eqs. (2.10)–(2.12). [ref: chen2012]
-/

open Complex Filter Asymptotics
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Cosmology.Inflation.ConstantTurn
open PowerRatio

/-!
## A. The entropy index and normalized power
-/

/-- Select the nonnegative real or positive imaginary entropy index. -/
def index (M : ConstantTurn) : ℂ :=
  if 9 / 4 < M.effectiveMassSquared then imaginary (Real.sqrt (M.effectiveMassSquared - 9 / 4))
  else Real.sqrt (9 / 4 - M.effectiveMassSquared)

/-- Both branches satisfy the indicial relation for the effective mass. -/
lemma index_sq (M : ConstantTurn) : M.index ^ 2 = 9 / 4 - (M.effectiveMassSquared : ℂ) := by
  unfold index
  split
  next h =>
    rw [imaginary, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h.le)]
    push_cast
    ring
  next h =>
    rw [← ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (not_lt.mp h))]
    push_cast
    rfl

/-- Closed power relative to the unmixed value for positive effective mass squared. -/
def ratio (M : ConstantTurn) := powerRatio M.index M.turn

/-- Absolute square of Γ(3/4 + it/2). -/
def gammaWeight (t : ℝ) := normSq (Gamma (upperArgument t))

/-- On the oscillatory branch the numerator is a fourth power of a Gamma modulus. -/
lemma ratio_eq {M : ConstantTurn} (h : M.Principal) :
    let ρ := Real.sqrt (M.effectiveMassSquared - 9 / 4)
    M.ratio = gammaWeight ρ ^ 2 / (gammaWeight (M.turn - ρ) * gammaWeight (M.turn + ρ)) := by
  intro ρ
  have hc : 3 / 4 - imaginary ρ / 2 = conj (upperArgument ρ) := by
    simp [upperArgument, imaginary, map_ofNat]
    ring
  have hm : 3 / 4 - imaginary ρ / 2 + imaginary (M.turn / 2) =
      upperArgument (M.turn - ρ) := by simp [upperArgument, imaginary]; ring
  have hp : 3 / 4 + imaginary ρ / 2 + imaginary (M.turn / 2) =
      upperArgument (M.turn + ρ) := by simp [upperArgument, imaginary]; ring
  unfold Principal at h
  rw [ratio, index, ite_eq_left h, powerRatio, quotient, hm, hp, hc, Gamma_conj, normSq_div,
    map_mul, map_mul, normSq_conj, sq]
  rfl

/-!
## B. Joint regularity
-/

lemma gammaWeight_pos (t : ℝ) : 0 < gammaWeight t :=
  normSq_pos.mpr (Gamma_ne_zero_of_re_pos (by norm_num [upperArgument, imaginary]))

lemma contDiff_gammaWeight : ContDiff ℝ 1 gammaWeight := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hg : ContDiffAt ℂ 1 Gamma (upperArgument t) :=
    (analyticAt_Gamma_of_re_pos (by norm_num [upperArgument, imaginary])).contDiffAt
  have hu : ContDiff ℝ 1 upperArgument :=
    contDiff_const.add ((ofRealCLM.contDiff.mul contDiff_const).div_const _)
  have d := (hg.restrict_scalars ℝ).comp t hu.contDiffAt
  have dr := reCLM.contDiff.contDiffAt.comp t d
  have di := imCLM.contDiff.contDiffAt.comp t d
  unfold gammaWeight
  simp only [normSq_apply]
  exact (dr.mul dr).add (di.mul di)

/-- Joint regularity in effective mass squared and turn, away from the threshold. -/
lemma contDiffAt_ratio {m x : ℝ} (hm : 9 / 4 < m) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => ratio ⟨p.1, p.2⟩) (m, x) := by
  have hr : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt (p.1 - 9 / 4)) (m, x) :=
    (contDiffAt_fst.sub contDiffAt_const).sqrt (sub_pos.mpr hm).ne'
  have hs : ContDiffAt ℝ 1 Prod.snd (m, x) := contDiffAt_snd
  have hg := contDiff_gammaWeight
  refine (((hg.contDiffAt.comp _ hr).pow 2).div
    ((hg.contDiffAt.comp _ (hs.sub hr)).mul (hg.contDiffAt.comp _ (hs.add hr)))
    (mul_ne_zero (gammaWeight_pos _).ne' (gammaWeight_pos _).ne')).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hm)] with p hp
  exact ratio_eq (M := ⟨p.1, p.2⟩) hp

/-!
## C. Comparing the two mass prescriptions
-/

/-- The shift of the mass contributes less than order ℓ² to the power. -/
lemma bare_sub_effective {m : ℝ} (hm : 9 / 4 < m) :
    (fun x : ℝ => (ofBare m x).ratio - ratio ⟨m, x⟩) =o[𝓝 0] fun x => x^2 := by
  let R := fun p : ℝ × ℝ => ratio ⟨p.1, p.2⟩
  let D := fderiv ℝ R (m, 0)
  have hs : HasStrictFDerivAt R D (m, 0) :=
    (contDiffAt_ratio hm).hasStrictFDerivAt_fderiv one_ne_zero
  have hd : D (1, 0) = 0 := by
    have h := hs.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, (0 : ℝ))) m
      (HasDerivAt.prodMk (hasDerivAt_id' m) (hasDerivAt_const m (0 : ℝ)))
    apply h.unique
    apply (hasDerivAt_const m (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hm] with t ht
    change ratio ⟨t, 0⟩ = 1
    simp only [ratio, index, ite_eq_left (Set.mem_Ioi.mp ht)]
    exact (derivatives_zero _).1
  have ht : Tendsto (fun x : ℝ => ((m + x^2, x), (m, x))) (𝓝 0) (𝓝 ((m, 0), (m, 0))) := by
    have hc : Continuous (fun x : ℝ => ((m + x^2, x), (m, x))) := by fun_prop
    simpa using hc.tendsto 0
  have he (x : ℝ) : (m + x^2, x) - (m, x) = x^2 • ((1, 0) : ℝ × ℝ) := by
    ext <;> simp
  have e := hs.isLittleO.comp_tendsto ht
  simp only [Function.comp_def, he, map_smul, hd, smul_zero, sub_zero] at e
  exact e.trans_isBigO (isBigO_of_le _ (by intro x; simp [Prod.norm_def, sq_nonneg]))

/-- At fixed bare mass, the perturbative coefficient is evaluated at the
unmixed frequency despite the variation of the effective mass. -/
lemma weak_ofBare {m : ℝ} (hm : 9 / 4 < m) :
    (fun x : ℝ => (ofBare m x).ratio -
      (1 + 2 * transferCoefficient (Real.sqrt (m - 9 / 4)) * x^2)) =o[𝓝 0] fun x => x^2 := by
  have e := (bare_sub_effective hm).add (powerRatio_isLittleO (Real.sqrt_pos.mpr (sub_pos.mpr hm)))
  simp only [ratio, index, ite_eq_left hm, sub_add_sub_cancel] at e
  exact e

end Cosmology.Inflation.ConstantTurn
