/-
Copyright (c) 2026 Melvin Thu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Melvin Thu
-/
module

public import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh
public import Physlib.Thermodynamics.Temperature.Basic
public import PhyslibAlpha.CondensedMatter.IsingModel.Basic

/-!

# Mean-field theory of the Ising model

The Bragg–Williams self-consistency equation and its critical temperature.

## i. Overview

In the Bragg–Williams approximation each spin sees its `q` neighbours only through their average
spin `m`, so `m` must satisfy `m = tanh (β (q J m + h))`. Here `J` is the exchange coupling, `h`
the external field and `β = 1 / (k_B T)`. This equation is taken as the definition; it is not
derived from the Ising energy.

In zero field `m = 0` is always a solution. At or above `T_c = q J / k_B` it is the only one, and
below `T_c` a solution with `m > 0` appears: the spins order.

## ii. Key results

- `IsMeanFieldMagnetization` : the Bragg–Williams self-consistency equation.
- `meanFieldCriticalTemperature` : the mean-field critical temperature `q J / k_B`.
- `isMeanFieldMagnetization_iff` : the equation on a lattice where every site has `q` neighbours.
- `IsMeanFieldMagnetization.eq_zero` : no spontaneous magnetization at or above `T_c`.
- `exists_pos_isMeanFieldMagnetization` : a positive spontaneous magnetization below `T_c`.

## iii. Table of contents

- A. The self-consistency equation
- B. The critical temperature
- C. Spontaneous magnetization

## iv. References

* None.

-/

@[expose] public section

namespace CondensedMatter.IsingModel

open Real

variable {X : Type*} {g : SimpleGraph X} [g.LocallyFinite] (I : IsingModel g)

/-! ## A. The self-consistency equation -/

/-- The Bragg–Williams self-consistency equation `m = tanh (β (z_x J m + h))` at every site `x`,
where `z_x` is the number of neighbours of `x`. At `T = 0`, `β = 0`. -/
def IsMeanFieldMagnetization (kB : BoltzmannConstant) (T : Temperature) (m : ℝ) : Prop :=
  ∀ x, m = tanh (T.β kB * (g.degree x * I.J * m + I.h))

/-- On a lattice where every site has `q` neighbours, the self-consistency equation reads
`m = tanh (β (q J m + h))`. -/
lemma isMeanFieldMagnetization_iff [Nonempty X] {q : ℕ} (hq : g.IsRegularOfDegree q)
    (kB : BoltzmannConstant) (T : Temperature) (m : ℝ) :
    I.IsMeanFieldMagnetization kB T m ↔ m = tanh (T.β kB * (q * I.J * m + I.h)) := by
  simp only [IsMeanFieldMagnetization, hq.degree_eq, forall_const]

/-- In zero field, `h = 0`, the unmagnetized state `m = 0` is always a solution. -/
lemma isMeanFieldMagnetization_zero (kB : BoltzmannConstant) (T : Temperature)
    (hh : I.h = 0) : I.IsMeanFieldMagnetization kB T 0 :=
  fun x => by simp [hh]

/-- In zero field, `h = 0`, reversing all spins takes a solution `m` to a solution `-m`. -/
lemma IsMeanFieldMagnetization.neg {I : IsingModel g} {kB : BoltzmannConstant}
    {T : Temperature} {m : ℝ} (hm : I.IsMeanFieldMagnetization kB T m) (hh : I.h = 0) :
    I.IsMeanFieldMagnetization kB T (-m) := fun x => by
  simpa only [hh, add_zero, mul_neg, tanh_neg, neg_inj] using hm x

/-! ## B. The critical temperature -/

omit [g.LocallyFinite] in
/-- The mean-field critical temperature `T_c = q J / k_B` for `q` neighbours per site. It is
`0` when `J ≤ 0`, since then the spins never order. -/
noncomputable def meanFieldCriticalTemperature (kB : BoltzmannConstant) (q : ℕ) : Temperature :=
  ⟨(q * I.J / kB).toNNReal⟩

omit [g.LocallyFinite] in
/-- A positive temperature `T` is at or above `T_c` exactly when `β q J ≤ 1`. -/
lemma meanFieldCriticalTemperature_le_iff (kB : BoltzmannConstant) (q : ℕ) (T : Temperature)
    (hT : 0 < T.val) :
    (I.meanFieldCriticalTemperature kB q).val ≤ T.val ↔ T.β kB * (q * I.J) ≤ 1 := by
  have hT' : (0 : ℝ) < T.val := hT
  rw [meanFieldCriticalTemperature, Real.toNNReal_le_iff_le_coe, Temperature.β_toReal,
    Temperature.toReal, one_div_mul_eq_div, div_le_one (mul_pos kB.val_pos hT'),
    div_le_iff₀' kB.val_pos]

/-! ## C. Spontaneous magnetization -/

/-- At or above `T_c` in zero field, with `q` neighbours per site, no solution has `m > 0`. -/
lemma IsMeanFieldMagnetization.nonpos [Nonempty X] {I : IsingModel g} {q : ℕ}
    (hq : g.IsRegularOfDegree q) {kB : BoltzmannConstant} {T : Temperature} {m : ℝ}
    (hm : I.IsMeanFieldMagnetization kB T m) (hT : 0 < T.val)
    (hTc : (I.meanFieldCriticalTemperature kB q).val ≤ T.val) (hh : I.h = 0) : m ≤ 0 := by
  by_contra! hpos
  have ha := (I.meanFieldCriticalTemperature_le_iff kB q T hT).mp hTc
  rw [I.isMeanFieldMagnetization_iff hq] at hm
  simp only [hh, add_zero, ← mul_assoc] at hm ha
  set a : ℝ := T.β kB * q * I.J
  have hderiv (x : ℝ) : HasDerivAt (fun y => tanh (a * y)) ((1 - tanh (a * x) ^ 2) * a) x :=
    (hasDerivAt_tanh (a * x)).comp x (hasDerivAt_const_mul a)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hpos
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
  rw [mul_zero, tanh_zero, ← hm, sub_zero, div_self hpos.ne'] at hslope
  have hsq : tanh (a * c) ^ 2 = 0 := by
    nlinarith [sq_nonneg (tanh (a * c)), tanh_sq_lt_one (a * c)]
  have hac : a = 0 ∨ c = 0 := by
    simpa [tanh_eq_sinh_div_cosh, (cosh_pos _).ne'] using hsq
  rcases hac with h | h
  · simp [h] at hslope
  · exact hc.1.ne' h

/-- At or above `T_c` in zero field, with `q` neighbours per site, the only solution is `m = 0`. -/
lemma IsMeanFieldMagnetization.eq_zero [Nonempty X] {I : IsingModel g} {q : ℕ}
    (hq : g.IsRegularOfDegree q) {kB : BoltzmannConstant} {T : Temperature} {m : ℝ}
    (hm : I.IsMeanFieldMagnetization kB T m) (hT : 0 < T.val)
    (hTc : (I.meanFieldCriticalTemperature kB q).val ≤ T.val) (hh : I.h = 0) : m = 0 :=
  le_antisymm (hm.nonpos hq hT hTc hh) (neg_nonpos.mp ((hm.neg hh).nonpos hq hT hTc hh))

/-- Below `T_c` in zero field, with `q` neighbours per site, there is a solution with `m > 0`. -/
lemma exists_pos_isMeanFieldMagnetization [Nonempty X] {q : ℕ} (hq : g.IsRegularOfDegree q)
    (kB : BoltzmannConstant) (T : Temperature) (hT : 0 < T.val)
    (hTc : T.val < (I.meanFieldCriticalTemperature kB q).val) (hh : I.h = 0) :
    ∃ m, 0 < m ∧ I.IsMeanFieldMagnetization kB T m := by
  have ha := lt_of_not_ge (mt (I.meanFieldCriticalTemperature_le_iff kB q T hT).mpr hTc.not_ge)
  simp only [I.isMeanFieldMagnetization_iff hq, hh, add_zero, ← mul_assoc] at ha ⊢
  set a : ℝ := T.β kB * q * I.J
  have hderiv : HasDerivAt (fun x => tanh (a * x)) a 0 := by
    simpa [Function.comp_def] using (hasDerivAt_tanh (a * 0)).comp 0 (hasDerivAt_const_mul a)
  have hslope := (hderiv.tendsto_slope_zero_right.eventually_const_lt ha).and
    (Ioo_mem_nhdsGT one_pos)
  obtain ⟨x, hx, hx0, hx1⟩ := hslope.exists
  have hxlt : x < tanh (a * x) := by
    simpa [← div_eq_inv_mul, one_lt_div hx0] using hx
  have hcont : ContinuousOn (fun y => tanh (a * y) - y) (Set.Icc x 1) := by
    have := contDiff_tanh (n := 0) |>.continuous
    fun_prop
  have hzero : (0 : ℝ) ∈ Set.Icc (tanh (a * 1) - 1) (tanh (a * x) - x) :=
    ⟨by linarith [tanh_lt_one (a * 1)], by linarith⟩
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc' hx1.le hcont hzero
  exact ⟨m, hx0.trans_le hm.1, (sub_eq_zero.mp hm0).symm⟩

end CondensedMatter.IsingModel
