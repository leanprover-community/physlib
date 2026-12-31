/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

public import PhyslibAlpha.QFT.ConformalFieldTheory.ScalarWard.CrossRatios
public import PhyslibAlpha.QFT.ConformalFieldTheory.ScalarWard.Motions

/-!
# Conformal frames for four scalar insertions

Equal cross ratios determine similar triangles in inversion coordinates.

## i. Overview

Translate the last point to the origin and invert the other three displacements.
The cross ratios become squared side ratios of the resulting triangle. Inversion is
only a change of coordinates. We never assume covariance under inversion.

Translating the triangle differentiates to a special conformal motion. The forbidden
translations form a finite set, whose complement is connected in dimension at least two.
After matching scales and Gram matrices, we transport the reduced correlator using two
reflections. In dimension at least three the matching can always be achieved by a proper
rotation. This includes collinear triangles, so no general position hypothesis is needed.

## ii. Key results

- `Frame.triangle_ratios` relates the cross ratios to squared side ratios.
- `Frame.shift_on` integrates the special conformal identity away from poles.
- `Frame.same_ratios` gives constancy of a zero-weight solution at fixed cross ratios.

## iii. Table of contents

- A. Inversion coordinates
- B. Special conformal motions
- C. Similarities and reflections
- D. Gram matrices
- E. Comparing configurations

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Section 5.1, Figure 10](https://arxiv.org/pdf/1602.07982#page=23).
  [ref: SimmonsDuffin:2016gjk]
-/

@[expose] public section

noncomputable section

namespace ConformalFieldTheory.ScalarWard

variable {d n : ℕ}

/-!
## A. Inversion coordinates
-/

namespace Frame

/-- Inversion about the unit sphere, extended by zero at the origin. -/
def inversion (z : Fin d → ℝ) := (dotProduct z z)⁻¹ • z

/-- Invert the first three displacements from the last insertion. -/
def triangle (x : Fin 4 → Fin d → ℝ) : Fin 3 → Fin d → ℝ :=
  fun i => inversion (x i.castSucc - x (Fin.last 3))

/-- Reconstruct a configuration with fourth point at the origin. -/
def realize (p : Fin 3 → Fin d → ℝ) : Fin 4 → Fin d → ℝ :=
  Fin.snoc (α := fun _ => (Fin d → ℝ)) (fun i => inversion (p i)) 0

/-- Distinct vertices disjoint from the pole of inversion. -/
def IsAdmissible (p : Fin 3 → Fin d → ℝ) : Prop := Function.Injective p ∧ ∀ i, p i ≠ 0

@[simp] lemma realize_cast (p : Fin 3 → Fin d → ℝ) (i : Fin 3) :
    realize p i.castSucc = inversion (p i) := Fin.snoc_castSucc _ _ _

@[simp] lemma realize_last (p : Fin 3 → Fin d → ℝ) : realize p (Fin.last 3) = 0 :=
  Fin.snoc_last _ _

@[simp] lemma inversion_inversion (z : Fin d → ℝ) : inversion (inversion z) = z := by
  by_cases hz : z = 0
  · simp [hz, inversion]
  have h := (dot_self_pos hz).ne'
  funext i
  simp only [inversion, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

lemma inversion_injective : Function.Injective (inversion (d := d)) :=
  Function.LeftInverse.injective inversion_inversion

lemma inversion_ne_zero {z : Fin d → ℝ} (h : z ≠ 0) : inversion z ≠ 0 := by
  have e : inversion (0 : Fin d → ℝ) = 0 := by simp [inversion]
  exact fun he => h (inversion_injective (he.trans e.symm))

lemma isAdmissible_triangle {x : Fin 4 → Fin d → ℝ} (hx : Function.Injective x) :
    IsAdmissible (triangle x) :=
  ⟨fun _ _ h => Fin.castSucc_injective 3 (hx (sub_left_inj.mp (inversion_injective h))),
    fun i => inversion_ne_zero (sub_ne_zero.mpr (hx.ne (Fin.castSucc_ne_last i)))⟩

lemma IsAdmissible.realize_inj {p : Fin 3 → Fin d → ℝ} (hp : IsAdmissible p) :
    Function.Injective (realize p) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact fun _ => rfl
  · intro he
    rw [realize_last, realize_cast] at he
    exact (inversion_ne_zero (hp.2 _) he.symm).elim
  · intro he
    rw [realize_cast, realize_last] at he
    exact (inversion_ne_zero (hp.2 _) he).elim
  · intro he
    rw [realize_cast, realize_cast] at he
    exact congrArg Fin.castSucc (hp.1 (inversion_injective he))

lemma center {H : (Fin 4 → Fin d → ℝ) → ℂ} {Δ : Fin 4 → ℂ} (h : WardOnSeparated Δ H)
    {x : Fin 4 → Fin d → ℝ} (hx : Function.Injective x) : H (realize (triangle x)) = H x := by
  have he : realize (triangle x) = fun i => x i + -x (Fin.last 3) := by
    funext i
    induction i using Fin.lastCases
    · rw [realize_last, add_neg_cancel]
    · rw [realize_cast, triangle, inversion_inversion, sub_eq_add_neg]
  rw [he, h.translate_eq hx]

private lemma inversion_dist {z w : Fin d → ℝ} (hz : z ≠ 0) (hw : w ≠ 0) :
    dotProduct (inversion z - inversion w) (inversion z - inversion w) =
    dotProduct (z - w) (z - w) / (dotProduct z z * dotProduct w w) := by
  have ha := (dot_self_pos hz).ne'
  have hb := (dot_self_pos hw).ne'
  simp only [sub_dotProduct, dotProduct_sub, inversion, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  field_simp
  ring

lemma triangle_dist {x : Fin 4 → Fin d → ℝ} (hx : Function.Injective x) (i j : Fin 3) :
    squaredDistance (triangle x) i j = squaredDistance x i.castSucc j.castSucc /
      (squaredDistance x i.castSucc 3 * squaredDistance x j.castSucc 3) := by
  have hne (k : Fin 3) : x k.castSucc - x (Fin.last 3) ≠ 0 :=
    sub_ne_zero.mpr (hx.ne (Fin.castSucc_ne_last k))
  simp only [squaredDistance, triangle, inversion_dist (hne i) (hne j), sub_sub_sub_cancel_right]
  rfl

/-- Ordinary squared side ratios in the inversion chart. -/
lemma triangle_ratios {x : Fin 4 → Fin d → ℝ} (hx : Function.Injective x) :
    crossU x = ((squaredDistance (triangle x) 0 1 / squaredDistance (triangle x) 0 2 : ℝ) : ℂ) ∧
    crossV x = ((squaredDistance (triangle x) 1 2 / squaredDistance (triangle x) 0 2 : ℝ) : ℂ) := by
  obtain ⟨hu, hv⟩ := cross_ratios hx
  rw [hu, hv]
  simp only [triangle_dist hx, show (0 : Fin 3).castSucc = 0 by rfl,
    show (1 : Fin 3).castSucc = 1 by rfl, show (2 : Fin 3).castSucc = 2 by rfl,
    ← Complex.ofReal_div, Complex.ofReal_inj]
  have ne (i j : Fin 4) (hij : i ≠ j) : squaredDistance x i j ≠ 0 :=
    (dot_self_pos (sub_ne_zero.mpr (hx.ne hij))).ne'
  have h₀ := ne 0 3 (by decide)
  have h₁ := ne 1 3 (by decide)
  have h₂ := ne 2 3 (by decide)
  have h₃ := ne 0 2 (by decide)
  constructor <;> field_simp

/-!
## B. Special conformal motions
-/

section

variable {p : Fin 3 → Fin d → ℝ} {H : (Fin 4 → Fin d → ℝ) → ℂ}

/-- Translate all three vertices in inversion coordinates. -/
def shift (p : Fin 3 → Fin d → ℝ) (c : Fin d → ℝ) : Fin 3 → Fin d → ℝ := fun i => p i + c

private lemma isAdmissible_shift (hp : IsAdmissible p) {c : Fin d → ℝ} (hc : ∀ i, p i + c ≠ 0) :
    IsAdmissible (shift p c) := ⟨fun _ _ he => hp.1 (add_right_cancel he), hc⟩

private lemma realize_diff {c : Fin d → ℝ} (hc : ∀ i, p i + c ≠ 0) :
    DifferentiableAt ℝ (fun a => realize (shift p a)) c := by
  apply differentiableAt_pi.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simp only [realize_last]; exact differentiableAt_const _
  | cast i =>
    simp only [realize_cast, shift, inversion]
    have hd : DifferentiableAt ℝ (fun a : (Fin d → ℝ) => dotProduct (p i + a) (p i + a)) c := by
      unfold dotProduct
      fun_prop
    exact (hd.inv (dot_self_pos (hc i)).ne').smul (differentiableAt_id.const_add _)

private lemma inversion_vel (z b : Fin d → ℝ) (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => inversion (z + t • b))
      (fun i => -(2 * dotProduct b (inversion z) * inversion z i -
        dotProduct (inversion z) (inversion z) * b i)) 0 := by
  have hne := (dot_self_pos hz).ne'
  have hv (i : Fin d) : HasDerivAt (fun t : ℝ => (z + t • b) i) (b i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (b i)).const_add (z i)
  have hdot : HasDerivAt (fun t : ℝ => dotProduct (z + t • b) (z + t • b))
      (2 * dotProduct b z) 0 := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum (A := fun j (t : ℝ) => (z + t • b) j * (z + t • b) j)
      (A' := fun j => 2 * (b j * z j)) ?_
    intro j _
    refine ((hv j).mul (hv j)).congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [inversion, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
    ← div_eq_inv_mul]
  refine ((hv i).div hdot (by simpa using hne)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  field_simp
  ring

private lemma shift_vel (p : Fin 3 → Fin d → ℝ) (c : Fin d → ℝ)
    (hc : ∀ i, p i + c ≠ 0) (b : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => realize (shift p (c + t • b)))
      (-specialConformalVelocity b (realize (shift p c))) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  induction i using Fin.lastCases with
  | last =>
    apply hasDerivAt_pi.mpr
    intro j
    simp only [Pi.neg_apply, specialConformalVelocity, realize_last]
    simpa [dotProduct] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cast i =>
    apply hasDerivAt_pi.mpr
    intro j
    simp only [Pi.neg_apply, specialConformalVelocity, realize_cast, shift, ← add_assoc]
    exact hasDerivAt_pi.mp (inversion_vel _ b (hc i)) j

/-- Any connected open region of shifts avoiding the poles preserves H. -/
lemma shift_on (h : WardOnSeparated 0 H) (hp : IsAdmissible p) {b : Fin d → ℝ}
    {S : Set (Fin d → ℝ)} (ho : IsOpen S) (hc : IsPreconnected S)
    (h₀ : (0 : Fin d → ℝ) ∈ S) (hb : b ∈ S) (hs : ∀ c ∈ S, ∀ i, p i + c ≠ 0) :
    H (realize (shift p b)) = H (realize p) := by
  let f := fun a => H (realize (shift p a))
  have hdiff (a) (ha : a ∈ S) : DifferentiableAt ℝ f a :=
    (h _ (isAdmissible_shift hp (hs a ha)).realize_inj).regular.comp a (realize_diff (hs a ha))
  have hzero (a) (ha : a ∈ S) : fderiv ℝ f a = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have hw := h _ (isAdmissible_shift hp (hs a ha)).realize_inj
    have hd : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add a
    have h₁ := (hdiff a ha).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
    have h₂ := hw.regular.hasFDerivAt.comp_hasDerivAt_of_eq 0 (shift_vel p a (hs a ha) w)
      (by simp)
    have hk := hw.specialConformal w
    simp only [action, specialConformalWeight, Pi.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero] at hk
    rw [map_neg, hk, neg_zero] at h₂
    exact h₁.unique h₂
  have e := ho.is_const_of_fderiv_eq_zero hc
    (fun a ha => (hdiff a ha).differentiableWithinAt) hzero hb h₀
  have ez : shift p 0 = p := by funext i; simp [shift]
  simpa only [f, ez] using e

/-- In dimension at least two the finitely many forbidden shifts do not
disconnect the space. This step is not available on the line. -/
lemma shift_eq (hd : 1 < d) (h : WardOnSeparated 0 H) (hp : IsAdmissible p)
    {b : Fin d → ℝ} (hb : IsAdmissible (shift p b)) :
    H (realize (shift p b)) = H (realize p) := by
  have hr : 1 < Module.rank ℝ (Fin d → ℝ) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Module.finrank_pi] using hd)
  let poles := Set.range fun i => -(p i)
  have hf : poles.Finite := Set.finite_range _
  have avoid (a : Fin d → ℝ) : a ∈ polesᶜ ↔ ∀ i, p i + a ≠ 0 := by
    constructor
    · intro ha i he
      exact ha ⟨i, (neg_eq_of_add_eq_zero_right he)⟩
    · rintro ha ⟨i, rfl⟩
      exact ha i (add_neg_cancel _)
  apply shift_on h hp hf.isClosed.isOpen_compl
    (hf.countable.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected
    ((avoid _).mpr (by simpa using hp.2)) ((avoid _).mpr hb.2)
  exact fun c hc => (avoid c).mp hc

end

/-!
## C. Similarities and reflections
-/

lemma realize_reflect (u : Fin d → ℝ) (p : Fin 3 → Fin d → ℝ) :
    realize (fun i => reflectVec u (p i)) = fun i => reflectVec u (realize p i) := by
  funext i
  induction i using Fin.lastCases
  · rw [realize_last, realize_last, reflect_zero]
  · rw [realize_cast, realize_cast, inversion, reflect_dot, inversion, reflect_smul]

lemma realize_scale (p : Fin 3 → Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    realize (t • p) = t⁻¹ • realize p := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [realize_last, Pi.smul_apply, realize_last, smul_zero]
  | cast i =>
    rw [realize_cast, Pi.smul_apply, Pi.smul_apply, realize_cast, inversion, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, inversion]
    simp only [mul_inv, smul_smul]
    congr 1
    rw [mul_comm _ t, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

lemma IsAdmissible.scale {p : Fin 3 → Fin d → ℝ} (hp : IsAdmissible p) {t : ℝ} (ht : 0 < t) :
    IsAdmissible (t • p) := by
  refine ⟨?_, fun i => smul_ne_zero ht.ne' (hp.2 i)⟩
  intro i j he
  apply hp.1
  funext a
  exact mul_left_cancel₀ ht.ne' (congrFun he a)

lemma IsAdmissible.reflect {p : Fin 3 → Fin d → ℝ} (hp : IsAdmissible p) (u : Fin d → ℝ) :
    IsAdmissible (fun i => reflectVec u (p i)) := by
  have hi := Function.LeftInverse.injective (reflect_invol u)
  exact ⟨hi.comp hp.1, fun i he => hp.2 i (hi (he.trans (reflect_zero u).symm))⟩

private lemma power_selected (μ : ℂ) (i j : Fin n) (u : Fin d → ℝ) (x : Fin n → Fin d → ℝ) :
    twoPointPowerLaw μ (selectPoints ![i, j] (fun a => reflectVec u (x a))) =
    twoPointPowerLaw μ (selectPoints ![i, j] x) := by
  have he : squaredSeparation (selectPoints ![i, j] (fun a => reflectVec u (x a))) =
      squaredSeparation (selectPoints ![i, j] x) := by
    have he (y : Fin n → Fin d → ℝ) :
        squaredSeparation (selectPoints ![i, j] y) = squaredDistance y i j := rfl
    simp only [he, squaredDistance, reflect_sub, reflect_dot]
  rw [twoPointPowerLaw, twoPointPowerLaw, he]

private lemma three_reflect (Δ : Fin 3 → ℂ) (u : Fin d → ℝ) (x : Fin 3 → Fin d → ℝ) :
    threePointPowerLaw Δ (fun i => reflectVec u (x i)) = threePointPowerLaw Δ x := by
  simp only [threePointPowerLaw, Pi.mul_apply, Function.comp_apply, power_selected]

lemma fourPointPrefactor_reflect (Δ : Fin 4 → ℂ) (u : Fin d → ℝ) (x : Fin 4 → Fin d → ℝ) :
    fourPointPrefactor Δ (fun i => reflectVec u (x i)) = fourPointPrefactor Δ x := by
  have he : selectPoints ![0, 1, 2] (fun i => reflectVec u (x i)) =
      fun i => reflectVec u (selectPoints ![0, 1, 2] x i) := rfl
  simp only [fourPointPrefactor, Pi.mul_apply, Function.comp_apply, pairFactor, he, three_reflect,
    power_selected]

lemma crossU_reflect (u : Fin d → ℝ) (x : Fin 4 → Fin d → ℝ) :
    crossU (fun i => reflectVec u (x i)) = crossU x := by
  simp only [crossU, Pi.mul_apply, pairFactor, Function.comp_apply, power_selected]

lemma crossV_reflect (u : Fin d → ℝ) (x : Fin 4 → Fin d → ℝ) :
    crossV (fun i => reflectVec u (x i)) = crossV x := by
  simp only [crossV, Pi.mul_apply, pairFactor, Function.comp_apply, power_selected]

/-!
## D. Gram matrices
-/

/-- Translate slot 2 to the origin in both triples, then scale the first by t. -/
def HasScaledGram (p q : Fin 3 → Fin d → ℝ) (t : ℝ) : Prop :=
  dotProduct (t • (p 0 - p 2)) (t • (p 0 - p 2)) = dotProduct (q 0 - q 2) (q 0 - q 2) ∧
  dotProduct (t • (p 1 - p 2)) (t • (p 1 - p 2)) = dotProduct (q 1 - q 2) (q 1 - q 2) ∧
  dotProduct (t • (p 0 - p 2)) (t • (p 1 - p 2)) = dotProduct (q 0 - q 2) (q 1 - q 2)

private lemma scaled_dot (t : ℝ) (u v : Fin d → ℝ) :
    dotProduct (t • u) (t • v) = t ^ 2 * dotProduct u v := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]

private lemma polarize (p : Fin 3 → Fin d → ℝ) :
    dotProduct (p 0 - p 2) (p 1 - p 2) =
      (squaredDistance p 0 2 + squaredDistance p 1 2 - squaredDistance p 0 1) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [squaredDistance, sub_dotProduct, dotProduct_sub, dotProduct_comm (p 2) (p 1),
    dotProduct_comm (p 1) (p 0), dotProduct_comm (p 2) (p 0)]
  ring

/-- Two squared side ratios determine the Gram matrix of the two displacements
up to a positive rescaling. -/
lemma ratio_gram {p q : Fin 3 → Fin d → ℝ} (hp : Function.Injective p) (hq : Function.Injective q)
    (hu : squaredDistance p 0 1 / squaredDistance p 0 2 =
      squaredDistance q 0 1 / squaredDistance q 0 2)
    (hv : squaredDistance p 1 2 / squaredDistance p 0 2 =
      squaredDistance q 1 2 / squaredDistance q 0 2) :
    ∃ t : ℝ, 0 < t ∧ HasScaledGram p q t := by
  have ha : 0 < squaredDistance p 0 2 := dot_self_pos (sub_ne_zero.mpr (hp.ne (by decide)))
  have hb : 0 < squaredDistance q 0 2 := dot_self_pos (sub_ne_zero.mpr (hq.ne (by decide)))
  let t := Real.sqrt (squaredDistance q 0 2 / squaredDistance p 0 2)
  have hs : t ^ 2 = squaredDistance q 0 2 / squaredDistance p 0 2 := Real.sq_sqrt (div_pos hb ha).le
  have scale (a b : ℝ) (h : a / squaredDistance p 0 2 = b / squaredDistance q 0 2) :
      t ^ 2 * a = b := by
    rw [hs, div_mul_eq_mul_div, div_eq_iff ha.ne', mul_comm]
    exact (div_eq_div_iff ha.ne' hb.ne').mp h
  have h₀₂ : t ^ 2 * squaredDistance p 0 2 = squaredDistance q 0 2 := by
    rw [hs, div_mul_cancel₀ _ ha.ne']
  have h₀₁ := scale _ _ hu
  have h₁₂ := scale _ _ hv
  refine ⟨t, Real.sqrt_pos.mpr (div_pos hb ha), ?_⟩
  simp only [HasScaledGram, scaled_dot]
  refine ⟨h₀₂, h₁₂, ?_⟩
  rw [polarize, polarize, ← h₀₂, ← h₁₂, ← h₀₁]
  ring

end Frame

/-!
## E. Comparing configurations
-/

variable {H : (Fin 4 → Fin d → ℝ) → ℂ} {x y : Fin 4 → Fin d → ℝ}

/-- Simultaneous reflection of the labeled insertions leaves the scalar unchanged. -/
def ReflectionInvariant (G : (Fin 4 → Fin d → ℝ) → ℂ) : Prop :=
  ∀ x, Function.Injective x → ∀ u, G (fun i => reflectVec u (x i)) = G x

namespace Frame

lemma gram_of_ratios (hx : Function.Injective x) (hy : Function.Injective y)
    (he : (crossU x, crossV x) = (crossU y, crossV y)) :
    ∃ t : ℝ, 0 < t ∧ HasScaledGram (triangle x) (triangle y) t := by
  obtain ⟨h₁, h₂⟩ := triangle_ratios hx
  obtain ⟨h₃, h₄⟩ := triangle_ratios hy
  rw [h₁, h₂, h₃, h₄, Prod.mk.injEq, Complex.ofReal_inj, Complex.ofReal_inj] at he
  exact ratio_gram (isAdmissible_triangle hx).1 (isAdmissible_triangle hy).1 he.1 he.2

lemma scale_value (h : WardOnSeparated 0 H) {p : Fin 3 → Fin d → ℝ}
    (hp : IsAdmissible p) {t : ℝ} (ht : 0 < t) :
    H (realize (t • p)) = H (realize p) := by
  rw [realize_scale p ht, h.scale_eq hp.realize_inj _ (inv_pos.mpr ht)]

/-- Undo a similarity between the two inverted triangles. The hypotheses
on the reflections are exactly what is needed to transport the value of H. -/
lemma move (hd : 1 < d) (h : WardOnSeparated 0 H) (hx : Function.Injective x)
    (hy : Function.Injective y) {t : ℝ} (ht : 0 < t) {u v : Fin d → ℝ}
    (hrot : ∀ z : (Fin 4 → Fin d → ℝ), Function.Injective z →
      H (fun i => reflectVec u (reflectVec v (z i))) = H z)
    (h₀ : reflectVec u (reflectVec v (t • (triangle x 0 - triangle x 2))) =
      triangle y 0 - triangle y 2)
    (h₁ : reflectVec u (reflectVec v (t • (triangle x 1 - triangle x 2))) =
      triangle y 1 - triangle y 2) : H x = H y := by
  let p := t • triangle x
  let q : Fin 3 → Fin d → ℝ := fun i => reflectVec u (reflectVec v (p i))
  have hp : IsAdmissible p := (isAdmissible_triangle hx).scale ht
  have hq : IsAdmissible q := (hp.reflect v).reflect u
  have e (i : Fin 3) : q i - q 2 = triangle y i - triangle y 2 := by
    simp only [q, reflect_sub, p, Pi.smul_apply, ← smul_sub]
    fin_cases i
    · exact h₀
    · exact h₁
    · simp [reflect_zero]
  let b := triangle y 2 - q 2
  have hb : shift q b = triangle y := by
    funext i
    simp only [shift, b]
    calc
      q i + (triangle y 2 - q 2) = q i - q 2 + triangle y 2 := by abel
      _ = _ := by rw [e, sub_add_cancel]
  have hs := shift_eq hd h hq (b := b) (by rw [hb]; exact isAdmissible_triangle hy)
  rw [hb, center h hy] at hs
  have hv : H (realize q) = H (realize p) := by
    unfold q
    rw [realize_reflect, realize_reflect]
    exact hrot _ hp.realize_inj
  have he := (scale_value h (isAdmissible_triangle hx) ht).trans (center h hx)
  exact ((hs.trans hv).trans he).symm

/-- A reduced solution is constant at fixed cross ratios in dimension at least three. -/
lemma same_ratios (hd : 2 < d) (h : WardOnSeparated 0 H) (hx : Function.Injective x)
    (hy : Function.Injective y) (he : (crossU x, crossV x) = (crossU y, crossV y)) :
    H x = H y := by
  obtain ⟨t, ht, hg⟩ := gram_of_ratios hx hy he
  obtain ⟨u, v, hu, hv, ha, hb⟩ := gram_match_even hd hg.1 hg.2.1 hg.2.2
  exact move (by omega) h hx hy ht (fun _ hz => h.reflect_reflect_eq hz hu hv) ha hb

/-- A reflection-invariant zero-weight solution in dimension at least two is constant
on configurations with the same two real cross ratios. -/
lemma same_ratios_reflection (hd : 1 < d) (h : WardOnSeparated 0 H)
    (hr : ReflectionInvariant H) (hx : Function.Injective x) (hy : Function.Injective y)
    (he : (crossU x, crossV x) = (crossU y, crossV y)) : H x = H y := by
  obtain ⟨t, ht, hg⟩ := gram_of_ratios hx hy he
  obtain ⟨u, v, ha, hb⟩ := gram_match hg.1 hg.2.1 hg.2.2
  exact move hd h hx hy ht
    (fun z hz => (hr _ (reflect_injective hz v) u).trans (hr z hz v)) ha hb

end Frame

end ConformalFieldTheory.ScalarWard

end
