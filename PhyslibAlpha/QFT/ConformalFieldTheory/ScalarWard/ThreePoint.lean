/-
Copyright (c) 2026 Xiangwei Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangwei Wang
-/
module

public import PhyslibAlpha.QFT.ConformalFieldTheory.ScalarWard.TwoPoint

/-!
# Scalar three-point functions

In dimension at least two, the Ward identities fix the three-point function up to a constant.

## i. Overview

For scalar primaries of arbitrary complex scaling dimensions, each pair of insertions
contributes a power of its distance. For labels `i`, `j` and remaining label `k`, the
exponent is `Δ k - Δ i - Δ j`. We use the real logarithm of the positive squared distance
in fixed length units, as in `twoPointPowerLaw`.

The only regularity assumption in `WardAt` is joint real Fréchet differentiability at each
triple of distinct points. We assume neither continuity of the derivative nor permutation
symmetry. Values at coincident points are unrestricted.

Multiplying by the power law with opposite weights removes the scaling dimensions.
Every infinitesimal motion of a distinct triple is a sum of conformal motions, so the
resulting function has zero derivative. This includes collinear configurations.
Inversion is used only to interpolate velocities. No inversion symmetry is assumed.

In dimension at least two, one can move the insertions between any two configurations
without collisions. On the line, each of the six strict orderings has its own constant.
In dimension zero there are no distinct triples.

## ii. Key results

- `threePointPowerLaw_ward` verifies all four Ward identities in any dimension.
- `threePoint_iff_on` characterizes solutions on a connected open region of distinct triples.
- `WardOnSeparated.threePoint_classification` gives global uniqueness in dimension at least two.
- `threePoint_iff_on_line` characterizes the solutions on the line.
- `threePoint_uniqueness_iff_dimension` proves the dimension bound is sharp.

## iii. Table of contents

- A. Selecting insertions
- B. The three-point power law
- C. Infinitesimal conformal motions
- D. Connectivity of distinct configurations
- E. Uniqueness of the three-point function
- F. Orderings on the line and the dimension bound

## iv. References

- David Simmons-Duffin, TASI Lectures on the Conformal Bootstrap,
  [Section 5.1, Eq. (65)](https://arxiv.org/pdf/1602.07982#page=22).
  [ref: SimmonsDuffin:2016gjk]
-/

@[expose] public section

noncomputable section

namespace ConformalFieldTheory.ScalarWard

variable {m n d : ℕ}

/-!
## A. Selecting insertions
-/

/-- Project a configuration onto the labeled insertions selected by `ι`. -/
def selectPoints (ι : Fin m → Fin n) : (Fin n → Fin d → ℝ) →L[ℝ] (Fin m → Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (ι i)

/-- Sum the scaling dimensions assigned to each insertion, giving zero at unused insertions. -/
def slotWeights (ι : Fin m → Fin n) (Δ : Fin m → ℂ) (a : Fin n) : ℂ :=
  ∑ i, if a = ι i then Δ i else 0

private lemma sum_slotWeights (ι : Fin m → Fin n) (Δ : Fin m → ℂ) (f : Fin n → ℂ) :
    ∑ a, slotWeights ι Δ a * f a = ∑ i, Δ i * f (ι i) := by
  simp only [slotWeights, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- A scalar Ward solution on a selection of distinct insertions satisfies the Ward identities
on the full configuration with weight zero at every unused insertion. -/
lemma WardOnSeparated.pullback {Δ : Fin m → ℂ} {G : (Fin m → Fin d → ℝ) → ℂ}
    (hG : WardOnSeparated Δ G) {ι : Fin m → Fin n} (hi : Function.Injective ι) :
    WardOnSeparated (slotWeights ι Δ) (G ∘ selectPoints ι) := by
  intro x hx
  have h := hG (selectPoints ι x) (hx.comp hi)
  have ha (v : Fin n → Fin d → ℝ) (w : ℂ) :
      action (G ∘ selectPoints ι) x v w = action G (selectPoints ι x) (selectPoints ι v) w := by
    simp only [action, fderiv_comp x h.regular (selectPoints ι).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply]
  refine ⟨h.regular.comp x (selectPoints ι).differentiableAt, fun b => ?_, fun i j hij => ?_,
    ?_, fun b => ?_⟩
  · rw [ha]
    exact h.translation b
  · rw [ha]
    exact h.rotation i j hij
  · have hw : ∑ a, slotWeights ι Δ a = ∑ i, Δ i := by
      simpa using sum_slotWeights ι Δ (fun _ => 1)
    rw [ha, hw, map_neg]
    exact h.dilation
  · have hw : specialConformalWeight (slotWeights ι Δ) b x =
        specialConformalWeight Δ b (selectPoints ι x) := by
      simp only [specialConformalWeight, mul_assoc, ← Finset.mul_sum]
      exact congrArg (2 * ·) (sum_slotWeights ι Δ fun i => Complex.ofReal (dotProduct b (x i)))
    rw [ha, hw]
    exact h.specialConformal b

/-!
## B. The three-point power law
-/

/-- The normalized scalar three-point function with exponent `-(Δᵢ + Δⱼ - Δₖ)/2` on each
squared distance between insertions `i` and `j`, where `k` is the remaining label. -/
def threePointPowerLaw (Δ : Fin 3 → ℂ) : (Fin 3 → Fin d → ℝ) → ℂ :=
  (twoPointPowerLaw ((Δ 0 + Δ 1 - Δ 2) / 2) ∘ selectPoints ![0, 1]) *
  (twoPointPowerLaw ((Δ 1 + Δ 2 - Δ 0) / 2) ∘ selectPoints ![1, 2]) *
  (twoPointPowerLaw ((Δ 2 + Δ 0 - Δ 1) / 2) ∘ selectPoints ![2, 0])

lemma threePointPowerLaw_ne_zero (Δ : Fin 3 → ℂ) (x : Fin 3 → Fin d → ℝ) :
    threePointPowerLaw Δ x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (twoPointPowerLaw_ne_zero _ _) (twoPointPowerLaw_ne_zero _ _))
    (twoPointPowerLaw_ne_zero _ _)

/-- Negating all three scaling dimensions gives the reciprocal power law. -/
lemma threePointPowerLaw_neg_mul (Δ : Fin 3 → ℂ) (x : Fin 3 → Fin d → ℝ) :
    threePointPowerLaw (-Δ) x * threePointPowerLaw Δ x = 1 := by
  simp only [threePointPowerLaw, twoPointPowerLaw, Pi.mul_apply, Pi.neg_apply,
    Function.comp_apply, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring

/-- The three-point power law satisfies all four Ward identities for arbitrary complex
scaling dimensions at distinct insertions. -/
lemma threePointPowerLaw_ward (Δ : Fin 3 → ℂ) :
    WardOnSeparated Δ (threePointPowerLaw (d := d) Δ) := by
  have pair (μ : ℂ) (a b : Fin 3) (hab : a ≠ b) :=
    (twoPointPowerLaw_ward (d := d) μ).pullback (ι := ![a, b])
      (by simp [Function.Injective, Fin.forall_fin_two, hab, Ne.symm hab])
  have h₀₁ := pair ((Δ 0 + Δ 1 - Δ 2) / 2) 0 1 (by decide)
  have h₁₂ := pair ((Δ 1 + Δ 2 - Δ 0) / 2) 1 2 (by decide)
  have h₂₀ := pair ((Δ 2 + Δ 0 - Δ 1) / 2) 2 0 (by decide)
  rw [threePointPowerLaw]
  convert (h₀₁.mul h₁₂).mul h₂₀ using 1
  apply funext
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [slotWeights, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-!
## C. Infinitesimal conformal motions
-/

/-- Infinitesimal rotation generated by two vectors. -/
private def planeRotation (u v z : Fin d → ℝ) : Fin d → ℝ :=
  dotProduct u z • v - dotProduct v z • u

/-- Special conformal velocity at one insertion. -/
private def specialAt (z b : Fin d → ℝ) : Fin d → ℝ :=
  (2 * dotProduct b z) • z - dotProduct z z • b

/-- Inversion used to interpolate velocities at the two points away from the origin. -/
private def invertPoint (z : Fin d → ℝ) : Fin d → ℝ :=
  (dotProduct z z)⁻¹ • z

private lemma invertPoint_twice (z : Fin d → ℝ) (hz : z ≠ 0) :
    invertPoint (invertPoint z) = z := by
  have hn := mt dotProduct_self_eq_zero.mp hz
  funext i
  simp only [invertPoint, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

private lemma specialAt_inverse (z r : Fin d → ℝ) (hz : z ≠ 0) :
    specialAt z (specialAt (invertPoint z) r) = r := by
  have hn := mt dotProduct_self_eq_zero.mp hz
  funext i
  simp only [specialAt, invertPoint, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  field_simp
  ring

/-- Inversion turns a similarity into a conformal motion fixing the origin. -/
private lemma specialAt_similarity (z b u v : Fin d → ℝ) (t : ℝ) (hz : z ≠ 0) :
    specialAt z (b + t • invertPoint z + planeRotation u v (invertPoint z)) =
      specialAt z b + t • z - planeRotation u v z := by
  have hn := mt dotProduct_self_eq_zero.mp hz
  funext i
  simp only [specialAt, planeRotation, invertPoint, smul_dotProduct, dotProduct_smul,
    add_dotProduct, sub_dotProduct, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

/-- A translation, dilation and plane rotation can prescribe velocities at two distinct points. -/
private lemma pair_similarity (p q r s : Fin d → ℝ) (hpq : p ≠ q) :
    ∃ (b u v : Fin d → ℝ) (t : ℝ), b + t • p + planeRotation u v p = r ∧
      b + t • q + planeRotation u v q = s := by
  let u := p - q
  let v := (dotProduct u u)⁻¹ • (r - s)
  have hu : dotProduct u u ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hpq)
  have hv : dotProduct u u • v = r - s := smul_inv_smul₀ hu _
  let t := dotProduct v u
  refine ⟨s - t • q - planeRotation u v q, u, v, t, ?_, by abel⟩
  funext i
  have hi := congrFun hv i
  simp only [t, u, planeRotation, dotProduct_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at hi ⊢
  linear_combination hi

/-- Every velocity at a separated triple, even a collinear one, is a sum of conformal motions. -/
private lemma threePoint_velocity {x : Fin 3 → Fin d → ℝ} (hx : Function.Injective x)
    (w : Fin 3 → Fin d → ℝ) :
    ∃ (a b u v : Fin d → ℝ) (t : ℝ), w = (fun _ => a) + specialConformalVelocity b x +
      t • x - (fun i => planeRotation u v (x i)) -
        (2 : ℝ) • (fun i => planeRotation b (x 2) (x i)) := by
  let p := x 0 - x 2
  let q := x 1 - x 2
  have hp : p ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hq : q ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hne : invertPoint p ≠ invertPoint q := by
    intro e
    have he := congrArg invertPoint e
    rw [invertPoint_twice _ hp, invertPoint_twice _ hq] at he
    exact hx.ne (show (0 : Fin 3) ≠ 1 by decide) (sub_left_inj.mp he)
  obtain ⟨b, u, v, t, he, hf⟩ := pair_similarity (invertPoint p) (invertPoint q)
    (specialAt (invertPoint p) (w 0 - w 2)) (specialAt (invertPoint q) (w 1 - w 2)) hne
  have hw (i : Fin 3) : specialAt (x i - x 2) b + t • (x i - x 2) -
      planeRotation u v (x i - x 2) = w i - w 2 := by
    fin_cases i
    · exact (specialAt_similarity p b u v t hp).symm.trans
        ((congrArg (specialAt p) he).trans (specialAt_inverse _ _ hp))
    · exact (specialAt_similarity q b u v t hq).symm.trans
        ((congrArg (specialAt q) hf).trans (specialAt_inverse _ _ hq))
    · simp [specialAt, planeRotation]
  refine ⟨w 2 + specialAt (x 2) b - t • x 2 + planeRotation u v (x 2), b, u, v,
    t - 2 * dotProduct b (x 2), ?_⟩
  funext i j
  have heq := congrFun (hw i) j
  simp only [specialAt, specialConformalVelocity, planeRotation, dotProduct_sub, sub_dotProduct,
    dotProduct_comm (x i) (x 2), Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at heq ⊢
  linear_combination -heq

/-- The derivative of a zero-weight three-point solution vanishes at distinct insertions. -/
lemma WardAt.fderiv_eq_zero_of_threePoint {G : (Fin 3 → Fin d → ℝ) → ℂ}
    {x : Fin 3 → Fin d → ℝ} (h : WardAt 0 G x) (hx : Function.Injective x) :
    fderiv ℝ G x = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨a, b, u, v, t, hw⟩ := threePoint_velocity hx w
  have hp : fderiv ℝ G x (fun _ => a) = 0 := by simpa [action] using h.translation a
  have hd : fderiv ℝ G x x = 0 := by simpa [action] using h.dilation
  have hk : fderiv ℝ G x (specialConformalVelocity b x) = 0 := by
    simpa [action, specialConformalWeight] using h.specialConformal b
  rw [hw]
  simp only [planeRotation, map_sub, map_add, map_smul, hp, hk, hd, h.fderiv_rotation_eq_zero,
    smul_zero, add_zero, sub_zero, zero_apply]

/-!
## D. Connectivity of distinct configurations
-/

/-- Pairwise distinct insertions stay separated under sufficiently small perturbations. -/
lemma isOpen_separated (n d : ℕ) :
    IsOpen {x : Fin n → Fin d → ℝ | Function.Injective x} := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- One insertion can move between any two free positions while all others stay fixed. -/
private lemma joined_update (hr : 1 < Module.rank ℝ (Fin d → ℝ))
    {x : Fin n → Fin d → ℝ} (hx : Function.Injective x) (i : Fin n) (v : Fin d → ℝ)
    (hv : Function.Injective (Function.update x i v)) :
    JoinedIn {y : Fin n → Fin d → ℝ | Function.Injective y} x (Function.update x i v) := by
  let fixed := x '' ({i}ᶜ : Set (Fin n))
  have hc : IsPathConnected fixedᶜ :=
    ((Set.toFinite _).image x).countable.isPathConnected_compl_of_one_lt_rank hr
  have hi : x i ∈ fixedᶜ := by
    rintro ⟨j, hj, he⟩
    exact hj (hx he)
  have ht : v ∈ fixedᶜ := by
    rintro ⟨j, hj, he⟩
    apply hj
    apply hv
    rwa [Function.update_of_ne (show j ≠ i from hj), Function.update_self]
  have hcont : Continuous (Function.update x i) := continuous_const.update i continuous_id
  have hp := (hc.joinedIn _ hi _ ht).map hcont.continuousOn
  rw [Function.update_eq_self] at hp
  apply hp.mono
  rintro _ ⟨w, hw, rfl⟩
  rw [Set.mem_ofPred, ← Set.piecewise_singleton i (fun _ => w) x, Set.injective_piecewise_iff]
  exact ⟨Set.injOn_singleton _ _, hx.injOn, fun _ _ k hk h => hw ⟨k, hk, h.symm⟩⟩

/-- Disjoint configurations can be joined by moving each insertion in turn. -/
private lemma joined_disjoint (hr : 1 < Module.rank ℝ (Fin d → ℝ))
    {x y : Fin n → Fin d → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) :
    JoinedIn {z : Fin n → Fin d → ℝ | Function.Injective z} x y := by
  have inj (s : Finset (Fin n)) : Function.Injective (s.piecewise y x) := by
    rw [← Finset.piecewise_coe, Set.injective_piecewise_iff]
    exact ⟨hy.injOn, hx.injOn, fun i _ j _ => (hxy j i).symm⟩
  have move (s : Finset (Fin n)) :
      JoinedIn {z : Fin n → Fin d → ℝ | Function.Injective z} x (s.piecewise y x) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty]
      exact JoinedIn.refl hx
    | @insert i s _ ih =>
      rw [Finset.piecewise_insert]
      exact ih.trans (joined_update hr (inj s) i (y i) (by
        rw [← Finset.piecewise_insert]
        exact inj _))
  simpa using move Finset.univ

/-- Ordered configurations of distinct insertions are path connected in dimension at least two. -/
lemma isPathConnected_separated (n : ℕ) {d : ℕ} (hd : 1 < d) :
    IsPathConnected {x : Fin n → Fin d → ℝ | Function.Injective x} := by
  have hr : 1 < Module.rank ℝ (Fin d → ℝ) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa using hd)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let e : Fin n ↪ (Fin d → ℝ) := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  refine isPathConnected_iff.mpr ⟨⟨e, e.injective⟩, ?_⟩
  intro x hx y hy
  let free := (Set.range x ∪ Set.range y)ᶜ
  have : Infinite free :=
    ((Set.finite_range x).union (Set.finite_range y)).infinite_compl.to_subtype
  let f : Fin n ↪ free := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let z : Fin n → Fin d → ℝ := fun j => (f j).val
  have hz : Function.Injective z := Subtype.val_injective.comp f.injective
  have hxz (i j : Fin n) : x i ≠ z j := fun he => (f j).property (Or.inl ⟨i, he⟩)
  have hyz (i j : Fin n) : y i ≠ z j := fun he => (f j).property (Or.inr ⟨i, he⟩)
  exact (joined_disjoint hr hx hz hxz).trans (joined_disjoint hr hy hz hyz).symm

/-!
## E. Uniqueness of the three-point function
-/

/-- Modifying a scalar correlator outside a neighborhood of the insertions preserves
the Ward identities at those insertions. -/
lemma WardAt.congr {δ : Fin n → ℂ} {F H : (Fin n → Fin d → ℝ) → ℂ} {x : Fin n → Fin d → ℝ}
    (h : WardAt δ F x) (he : Filter.EventuallyEq (nhds x) H F) : WardAt δ H x := by
  have ha (v : Fin n → Fin d → ℝ) (w : ℂ) : action H x v w = action F x v w := by
    rw [action, action, he.fderiv_eq, he.eq_of_nhds]
  exact ⟨h.regular.congr_of_eventuallyEq he, fun b => (ha _ _).trans (h.translation b),
    fun i j hij => (ha _ _).trans (h.rotation i j hij), (ha _ _).trans h.dilation,
    fun b => (ha _ _).trans (h.specialConformal b)⟩

variable {Δ : Fin 3 → ℂ} {G : (Fin 3 → Fin d → ℝ) → ℂ}

/-- A scalar primary three-point function on a connected open region of distinct triples
satisfies the Ward identities exactly when it is a unique multiple of the power law. -/
lemma threePoint_iff_on {s : Set (Fin 3 → Fin d → ℝ)} (ho : IsOpen s) (hc : IsConnected s)
    (hs : ∀ x ∈ s, Function.Injective x) :
    (∀ x ∈ s, WardAt Δ G x) ↔ ∃! c : ℂ, ∀ x ∈ s, G x = c * threePointPowerLaw Δ x := by
  constructor
  · intro h
    have hz (x) (hx : x ∈ s) : WardAt 0 (G * threePointPowerLaw (-Δ)) x := by
      simpa only [add_neg_cancel] using
        (h x hx).mul (threePointPowerLaw_ward (-Δ) x (hs x hx))
    obtain ⟨c, he⟩ := ho.exists_is_const_of_fderiv_eq_zero hc.isPreconnected
      (fun x hx => (hz x hx).regular.differentiableWithinAt)
      (fun x hx => (hz x hx).fderiv_eq_zero_of_threePoint (hs x hx))
    have hG (x) (hx : x ∈ s) : G x = c * threePointPowerLaw Δ x := by
      rw [← he x hx, Pi.mul_apply, mul_assoc, threePointPowerLaw_neg_mul, mul_one]
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨c, hG, fun a ha => mul_right_cancel₀ (threePointPowerLaw_ne_zero Δ x)
      ((ha x hx).symm.trans (hG x hx))⟩
  · rintro ⟨c, he, _⟩ x hx
    have h0 : WardAt 0 (fun _ : Fin 3 → Fin d → ℝ => c) x := by
      refine ⟨differentiableAt_const c, ?_, ?_, ?_, ?_⟩ <;> simp [action, specialConformalWeight]
    have hw := h0.mul (threePointPowerLaw_ward Δ x (hs x hx))
    rw [zero_add] at hw
    exact hw.congr ((ho.eventually_mem hx).mono fun y hy => he y hy)

/-- In dimension at least two, the Ward identities with joint real Fréchet differentiability
at every distinct triple determine the scalar three-point function up to one overall constant. -/
lemma WardOnSeparated.threePoint_classification (hd : 1 < d) (h : WardOnSeparated Δ G) :
    ∃! c : ℂ, ∀ x : Fin 3 → Fin d → ℝ, Function.Injective x → G x = c * threePointPowerLaw Δ x :=
  (threePoint_iff_on (Δ := Δ) (G := G) (isOpen_separated 3 d)
    (isPathConnected_separated 3 hd).isConnected (fun _ hx => hx)).mp h

/-!
## F. Orderings on the line and the dimension bound
-/

/-- The strict ordering of labeled points on the line defines a connected open region
containing only distinct points. -/
private lemma isOpen_isConnected_of_same_order {x : Fin n → Fin 1 → ℝ} (hx : Function.Injective x) :
    let s := {y : Fin n → Fin 1 → ℝ | ∀ i j, x i 0 < x j 0 → y i 0 < y j 0}
    IsOpen s ∧ IsConnected s ∧ ∀ y ∈ s, Function.Injective y := by
  intro s
  let p (i : Fin n) : (Fin n → Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.proj i)
  have hs : s = ⋂ i, ⋂ j, ⋂ (_ : x i 0 < x j 0), {y | (p i - p j) y < 0} := by
    ext y
    simp [s, p, sub_neg]
  have ho : IsOpen s := by
    rw [hs]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (p i - p j).continuous continuous_const
  have hc : Convex ℝ s := by
    rw [hs]
    exact convex_iInter fun i => convex_iInter fun j =>
      convex_iInter fun _ => convex_halfSpace_lt (p i - p j).isLinear 0
  refine ⟨ho, hc.isConnected ⟨x, fun _ _ h => h⟩, ?_⟩
  intro y hy i j he
  apply hx
  funext k
  rw [Subsingleton.elim k (0 : Fin 1)]
  exact le_antisymm (not_lt.mp fun h => (hy j i h).ne (congrFun he.symm 0))
    (not_lt.mp fun h => (hy i j h).ne (congrFun he 0))

/-- On the line the scalar Ward identities allow a separate normalization of the
three-point power law for each strict ordering of the insertions. -/
lemma threePoint_iff_on_line {F : (Fin 3 → Fin 1 → ℝ) → ℂ} :
    WardOnSeparated Δ F ↔ ∀ x : Fin 3 → Fin 1 → ℝ, Function.Injective x →
      ∃! c : ℂ, ∀ y : Fin 3 → Fin 1 → ℝ, (∀ i j, x i 0 < x j 0 → y i 0 < y j 0) →
        F y = c * threePointPowerLaw Δ y := by
  constructor
  · intro h x hx
    obtain ⟨ho, hc, hs⟩ := isOpen_isConnected_of_same_order hx
    exact (threePoint_iff_on ho hc hs).mp fun y hy => h y (hs y hy)
  · intro h x hx
    obtain ⟨ho, hc, hs⟩ := isOpen_isConnected_of_same_order hx
    exact (threePoint_iff_on ho hc hs).mpr (h x hx) x (fun _ _ hlt => hlt)

/-- On the line the Ward identities permit a scalar three-point function with no single
global coefficient for any choice of the three scaling dimensions. -/
lemma threePoint_counterexample_on_line (Δ : Fin 3 → ℂ) :
    ∃ F : (Fin 3 → Fin 1 → ℝ) → ℂ, WardOnSeparated Δ F ∧
      ¬ ∃ c : ℂ, ∀ x, Function.Injective x → F x = c * threePointPowerLaw Δ x := by
  let a (x : Fin 3 → Fin 1 → ℝ) : ℂ := if x 0 0 < x 1 0 then 1 else 0
  refine ⟨a * threePointPowerLaw Δ, threePoint_iff_on_line.mpr ?_, ?_⟩
  · intro x hx
    refine ⟨a x, ?_, fun c hc => ?_⟩
    · intro y hy
      have hne : x 0 0 ≠ x 1 0 := by
        intro h
        apply hx.ne (show (0 : Fin 3) ≠ 1 by decide)
        funext i
        rwa [Subsingleton.elim i (0 : Fin 1)]
      rcases lt_or_gt_of_ne hne with h | h
      · simp [a, h, hy 0 1 h]
      · simp [a, h.not_gt, (hy 1 0 h).not_gt]
    · exact mul_right_cancel₀ (threePointPowerLaw_ne_zero Δ x) (hc x (fun _ _ h => h)).symm
  · rintro ⟨c, hc⟩
    have val (x : Fin 3 → Fin 1 → ℝ) (hx : Function.Injective x) : a x = c :=
      mul_right_cancel₀ (threePointPowerLaw_ne_zero Δ x) (hc x hx)
    let x : Fin 3 → Fin 1 → ℝ := fun i _ => (i.val : ℝ)
    have hx : Function.Injective x := by
      intro i j he
      exact Fin.ext (Nat.cast_injective (R := ℝ) (congrFun he 0))
    have hy : Function.Injective (-x) := fun _ _ he => hx (neg_injective he)
    have he := (val x hx).trans (val (-x) hy).symm
    norm_num [a, x] at he

/-- Every scalar three-point solution has a unique global coefficient on distinct triples
if and only if the dimension is at least two. -/
lemma threePoint_uniqueness_iff_dimension (d : ℕ) (Δ : Fin 3 → ℂ) :
    (∀ F : (Fin 3 → Fin d → ℝ) → ℂ, WardOnSeparated Δ F →
      ∃! c : ℂ, ∀ x, Function.Injective x → F x = c * threePointPowerLaw Δ x) ↔ 1 < d := by
  refine ⟨fun h => ?_, fun hd _ hw => hw.threePoint_classification hd⟩
  by_contra hn
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hd with rfl | rfl
  · have he (x : Fin 3 → Fin 0 → ℝ) (hx : Function.Injective x) : False :=
      hx.ne (show (0 : Fin 3) ≠ 1 by decide) (Subsingleton.elim _ _)
    have hu := h _ (threePointPowerLaw_ward Δ)
    exact zero_ne_one (hu.unique (y₁ := 0) (y₂ := 1)
      (fun x hx => (he x hx).elim) (fun x hx => (he x hx).elim))
  · obtain ⟨F, hw, he⟩ := threePoint_counterexample_on_line Δ
    exact he (h F hw).exists

end ConformalFieldTheory.ScalarWard

end
