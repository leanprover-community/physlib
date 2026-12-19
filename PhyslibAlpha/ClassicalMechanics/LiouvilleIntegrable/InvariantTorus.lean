/-
Copyright (c) 2026 Code-yD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Code-yD
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Commutation
/-!
# Invariant tori of a Liouville integrable system

A compact connected component of a regular joint level is a torus of joint times
modulo periods. Hamiltonian evolution on it is linear.

## i. Overview

The commuting flows define an action of the additive group of real time vectors.
Varying one coordinate gives a known Hamiltonian velocity. A coordinate-by-coordinate
mean value estimate yields strict differentiability, and the differential equation
then gives smoothness of the orbit map.

At a regular point the derivative fills the common level kernel. Adding transverse
directions and applying the inverse function theorem shows that each orbit is open
in the component. Connectedness forces transitivity. Local injectivity isolates the
zero period, and compactness makes the period group cocompact. The quotient identifies
with the original component by the orbit map.

## ii. Key results

- `contDiff_orbit` : smoothness of the parametrisation by joint times.
- `jointFlow_transitive` : any two points of the component are related by a joint time.
- `discrete_periods` and `compact_quotient_periods` : the period subgroup is a lattice.
- `exists_linear_evolution` : the individual flows are translations on the quotient.
- `torus_hamilton_eq` : the distinguished translation solves Hamilton's equations.

## iii. Table of contents

- A. The joint time action
- B. Regularity of the orbit map
- C. Local surjectivity and transitivity
- D. The period group and the invariant torus
- E. Hamilton's equations in torus coordinates

## iv. References

See the formulation of Liouville integrability in
`PhyslibAlpha.ClassicalMechanics.LiouvilleIntegrable.Basic`.
-/

@[expose] public section
open Set Filter
open scoped ContDiff Topology NNReal
namespace ClassicalMechanics.LiouvilleIntegrableOn
variable {d : ℕ}
local notation "Coord(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Phase(" n ")" => (Coord(n) × Coord(n))

variable {U : Set Phase(d)} {H : Coord(d) → Coord(d) → ℝ}
  (LI : LiouvilleIntegrableOn U H) {x : Phase(d)}
  {c : Fin d → ℝ} (hc : IsCompact (connectedComponentIn (LI.jointLevel c) x))

/-!

## A. The joint time action

-/

/-- Apply a list of commuting evolutions, using the corresponding time for each. -/
noncomputable def run (l : List (Fin d)) (t : Fin d → ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :=
  l.foldr (fun i z => LI.evolution hc i (t i) z) y

private lemma run_commute (l : List (Fin d)) (t : Fin d → ℝ) (i : Fin d) (s : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.run hc l t (LI.evolution hc i s y) = LI.evolution hc i s (LI.run hc l t y) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change LI.evolution hc j (t j) (LI.run hc l t (LI.evolution hc i s y)) = _
    rw [ih, LI.evolution_commute hc j i]
    rfl

private lemma run_add (l : List (Fin d)) (t s : Fin d → ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.run hc l (t + s) y = LI.run hc l t (LI.run hc l s y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change LI.evolution hc i (t i + s i) (LI.run hc l (t + s) y) =
      LI.evolution hc i (t i) (LI.run hc l t (LI.evolution hc i (s i) (LI.run hc l s y)))
    rw [ih, LI.evolution_add, LI.run_commute]

private lemma run_single (l : List (Fin d)) (hn : l.Nodup) (i : Fin d) (s : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.run hc l (Pi.single i s) y = if i ∈ l then LI.evolution hc i s y else y := by
  induction l with
  | nil => simp [run]
  | cons j l ih =>
    change LI.evolution hc j ((Pi.single i s : Fin d → ℝ) j) (LI.run hc l (Pi.single i s) y) = _
    rw [ih hn.of_cons]
    by_cases hij : j = i
    · subst j
      simp [(List.nodup_cons.mp hn).1]
    · simp [Ne.symm hij]

/-- The joint time action on a compact regular component. -/
noncomputable def jointFlow (t : Fin d → ℝ) (y : connectedComponentIn (LI.jointLevel c) x) :=
  LI.run hc (List.finRange d) t y

@[simp]
lemma jointFlow_zero (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.jointFlow hc 0 y = y := by
  suffices ∀ l, LI.run hc l 0 y = y from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => exact (LI.evolution_zero hc i _).trans ih

lemma jointFlow_add (t s : Fin d → ℝ) (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.jointFlow hc (t + s) y = LI.jointFlow hc t (LI.jointFlow hc s y) :=
  LI.run_add hc _ _ _ _

@[simp]
lemma jointFlow_single (i : Fin d) (s : ℝ) (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.jointFlow hc (Pi.single i s) y = LI.evolution hc i s y := by
  simpa [jointFlow] using LI.run_single hc (List.finRange d) (List.nodup_finRange d) i s y

/-!

## B. Regularity of the orbit map

-/

section CoordinateEstimate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : (Fin d → ℝ) → E} {g : (Fin d → ℝ) → Fin d → E}

private lemma box_estimate
    (hd : ∀ z i t, HasDerivAt (fun u => f (Function.update z i u))
      (g (Function.update z i t) i) t)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) {a b z : Fin d → ℝ}
    (hg : ∀ w, ‖w - z‖ ≤ r → ∀ i, ‖g w i‖ ≤ C)
    (ha : ‖a - z‖ ≤ r) (hb : ‖b - z‖ ≤ r) :
    ‖f a - f b‖ ≤ d * C * ‖a - b‖ := by
  -- Replace one coordinate at a time, staying inside the same supremum-norm ball.
  have h (s : Finset (Fin d)) :
      ‖f (s.piecewise a b) - f b‖ ≤ s.card * C * ‖a - b‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let w := s.piecewise a b
      have hwi : w i = b i := Finset.piecewise_eq_of_notMem _ _ _ hi
      have hw (t : ℝ) (ht : t ∈ Metric.closedBall (z i) r) :
          ‖Function.update w i t - z‖ ≤ r := by
        apply (pi_norm_le_iff_of_nonneg hr).mpr
        intro j
        by_cases hj : j = i
        · subst j
          simpa [dist_eq_norm] using ht
        · simp only [Pi.sub_apply, Function.update_of_ne hj, w]
          by_cases hjs : j ∈ s
          · rw [Finset.piecewise_eq_of_mem _ _ _ hjs]
            exact (norm_le_pi_norm (a - z) j).trans ha
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hjs]
            exact (norm_le_pi_norm (b - z) j).trans hb
      have hai : a i ∈ Metric.closedBall (z i) r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_pi_norm (a - z) i).trans ha
      have hbi : b i ∈ Metric.closedBall (z i) r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_le_pi_norm (b - z) i).trans hb
      have he := (convex_closedBall (z i) r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => f (Function.update w i u)) (f' := fun u => g (Function.update w i u) i)
        (fun t _ => (hd w i t).hasDerivWithinAt) (fun t ht => hg _ (hw t ht) i) hbi hai
      have hwb : Function.update w i (b i) = w := hwi ▸ Function.update_eq_self i w
      rw [hwb] at he
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      rw [← sub_add_sub_cancel _ (f w) (f b)]
      refine (norm_add_le _ _).trans ((add_le_add
        (he.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (a - b) i) hC)) ih).trans ?_)
      exact le_of_eq (by ring)
  simpa using h Finset.univ

end CoordinateEstimate

lemma jointFlow_update (z : Fin d → ℝ) (i : Fin d) (t : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    LI.jointFlow hc (Function.update z i t) y =
      LI.evolution hc i t (LI.jointFlow hc (Function.update z i 0) y) := by
  have he : Function.update z i t = (Pi.single i t : Fin d → ℝ) + Function.update z i 0 := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [he, LI.jointFlow_add, LI.jointFlow_single]

lemma jointFlow_deriv_update (z : Fin d → ℝ) (i : Fin d) (t : ℝ)
    (y : connectedComponentIn (LI.jointLevel c) x) :
    HasDerivAt (fun u => (LI.jointFlow hc (Function.update z i u) y).val)
      (LI.velocity (LI.jointFlow hc (Function.update z i t) y).val i) t := by
  rw [LI.jointFlow_update hc z i t]
  apply (LI.evolution_deriv hc i (LI.jointFlow hc (Function.update z i 0) y)
    t).congr_of_eventuallyEq
  exact Eventually.of_forall fun u => congrArg Subtype.val (LI.jointFlow_update hc z i u y)

lemma continuous_orbit (y : connectedComponentIn (LI.jointLevel c) x) :
    Continuous (fun z => (LI.jointFlow hc z y).val) := by
  have hv : ContinuousOn LI.velocity (connectedComponentIn (LI.jointLevel c) x) := by
    intro z hz
    apply continuousWithinAt_pi.mpr
    intro i
    exact (LI.contDiffAt_velocity (connectedComponentIn_subset _ _ hz).1
      i).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hv
  have hc0 := (norm_nonneg _).trans (hC _ y.property)
  refine LipschitzWith.continuous (K := ⟨d * C, by positivity⟩) ?_
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, dist_eq_norm]
  exact box_estimate (f := fun z => (LI.jointFlow hc z y).val)
    (g := fun z => LI.velocity (LI.jointFlow hc z y).val)
    (fun z i t => LI.jointFlow_deriv_update hc z i t y) hc0 (norm_nonneg (a - b))
    (z := b) (fun w _ i => (norm_le_pi_norm _ i).trans
      (hC _ (LI.jointFlow hc w y).property)) le_rfl (by simp)

section Strict

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma strict_of_partials {f : (Fin d → ℝ) → E} {g : (Fin d → ℝ) → Fin d → E}
    {z : Fin d → ℝ} (hg : ContinuousAt g z)
    (hd : ∀ w i t, HasDerivAt (fun u => f (Function.update w i u))
      (g (Function.update w i t) i) t)
    (A : (Fin d → ℝ) →L[ℝ] E) (hA : ∀ i, A (Pi.single i 1) = g z i) :
    HasStrictFDerivAt f A z := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  let C := ε / (d + 1 : ℝ)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (show g ⁻¹' Metric.ball (g z) C ∈ 𝓝 z from hg (Metric.ball_mem_nhds _ hC))
  -- Subtract the proposed derivative before applying the box estimate.
  let F := fun w => f w - A w
  let G := fun w i => g w i - g z i
  have hG (w : Fin d → ℝ) (hw : ‖w - z‖ ≤ r / 2) (i : Fin d) : ‖G w i‖ ≤ C := by
    have hm : w ∈ Metric.ball z r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
    have he : dist (g w) (g z) < C := Metric.mem_ball.mp (hsub hm)
    rw [dist_eq_norm] at he
    exact (norm_le_pi_norm (g w - g z) i).trans he.le
  have hF (w : Fin d → ℝ) (i : Fin d) (t : ℝ) :
      HasDerivAt (fun u => F (Function.update w i u)) (G (Function.update w i t) i) t := by
    have hu : HasDerivAt (fun u => Function.update w i u) (Pi.single i 1 : Fin d → ℝ) t := by
      apply hasDerivAt_pi.mpr
      intro j
      by_cases h : j = i
      · subst j
        simpa using hasDerivAt_id' t
      · simpa [h] using hasDerivAt_const t (w j)
    have he := A.hasFDerivAt.comp_hasDerivAt t hu
    rw [hA] at he
    exact (hd w i t).sub he
  have hball := Metric.closedBall_mem_nhds z (half_pos hr)
  filter_upwards [prod_mem_nhds hball hball] with p hp
  have ha := Metric.mem_closedBall.mp hp.1
  have hb := Metric.mem_closedBall.mp hp.2
  rw [dist_eq_norm] at ha hb
  have h := box_estimate hF hC.le (half_pos hr).le hG ha hb
  change ‖f p.1 - f p.2 - A (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖
  rw [map_sub, sub_sub_sub_comm]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    (d : ℝ) * C ≤ (d + 1 : ℝ) * C := by gcongr; linarith
    _ = ε := mul_div_cancel₀ _ (by positivity)

end Strict

/-- Linear combination of the Hamiltonian velocities with the given infinitesimal times. -/
noncomputable def orbitDifferential (z : Phase(d)) : (Fin d → ℝ) →L[ℝ] Phase(d) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (LI.velocity z i)

lemma orbitDifferential_single (z : Phase(d)) (i : Fin d) :
    LI.orbitDifferential z (Pi.single i 1) = LI.velocity z i := by
  simp [orbitDifferential, Pi.single_apply, ite_smul]

lemma range_orbitDifferential (hz : x ∈ U) :
    (LI.orbitDifferential x).range = (LI.integralDifferential x).ker := by
  rw [LI.ker_integralDifferential, ← LI.span_velocity_eq_levelKernel hz]
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    change LI.orbitDifferential x w ∈ _
    rw [orbitDifferential, sum_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      ⟨Pi.single i 1, LI.orbitDifferential_single x i⟩)

lemma hasStrictFDerivAt_orbit (y : connectedComponentIn (LI.jointLevel c) x) (z : Fin d → ℝ) :
    HasStrictFDerivAt (fun w => (LI.jointFlow hc w y).val)
      (LI.orbitDifferential (LI.jointFlow hc z y).val) z := by
  have hz : (LI.jointFlow hc z y).val ∈ U :=
    (connectedComponentIn_subset _ _ (LI.jointFlow hc z y).property).1
  refine strict_of_partials (g := fun t => LI.velocity (LI.jointFlow hc t y).val) ?_
    (fun w i t => LI.jointFlow_deriv_update hc w i t y) _ (LI.orbitDifferential_single _)
  exact continuousAt_pi.mpr fun i =>
    (LI.contDiffAt_velocity hz i).continuousAt.comp (f := fun w => (LI.jointFlow hc w y).val)
      (LI.continuous_orbit hc y).continuousAt

/-- The orbit map is smooth on the whole covering space of joint times. -/
lemma contDiff_orbit (y : connectedComponentIn (LI.jointLevel c) x) :
    ContDiff ℝ ∞ (fun w => (LI.jointFlow hc w y).val) := by
  let f := fun w => (LI.jointFlow hc w y).val
  have hd (w) := (LI.hasStrictFDerivAt_orbit hc y w).hasFDerivAt
  have he : fderiv ℝ f = fun w => LI.orbitDifferential (f w) := funext fun w => (hd w).fderiv
  change ContDiff ℝ ∞ f
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr (LI.continuous_orbit hc y)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, he]
    refine ⟨fun w => (hd w).differentiableAt, by simp, ?_⟩
    unfold orbitDifferential
    apply ContDiff.sum
    intro i _
    apply contDiff_const.smulRight
    rw [contDiff_iff_contDiffAt]
    intro w
    have hw : f w ∈ U := (connectedComponentIn_subset _ _ (LI.jointFlow hc w y).property).1
    exact ((LI.contDiffAt_velocity hw i).of_le (by simp)).comp w ih.contDiffAt

/-!

## C. Local surjectivity and transitivity

-/

section RegularOrbit

open ContinuousLinearMap
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [FiniteDimensional ℝ T] [FiniteDimensional ℝ E]
  {f : T → E} {F : E → T} {A : T →L[ℝ] E} {B : E →L[ℝ] T}

/-- An orbit whose derivative fills the level kernel contains a relative neighbourhood
in the level. A linear right inverse provides auxiliary transverse directions. -/
private lemma orbit_neighbourhood (hf : HasStrictFDerivAt f A 0)
    (hF : HasStrictFDerivAt F B (f 0)) (hB : B.range = ⊤)
    (hA : A.range = B.ker) (hconst : ∀ t, F (f t) = F (f 0))
    {V : Set T} (hV : V ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (f 0), F y = F (f 0) → y ∈ f '' V := by
  obtain ⟨r, hr⟩ := B.toLinearMap.exists_rightInverse_of_surjective hB
  let R := r.toContinuousLinearMap
  have hR (u : T) : B (R u) = u := DFunLike.congr_fun hr u
  have hBA (t : T) : B (A t) = 0 := by
    change A t ∈ B.ker
    rw [← hA]
    exact ⟨t, rfl⟩
  let P := ContinuousLinearMap.fst ℝ T T
  let Q := ContinuousLinearMap.snd ℝ T T
  -- Thicken the orbit in complementary transverse directions.
  let g := fun p : T × T => f p.1 + R p.2
  let G := A.comp P + R.comp Q
  have hg : HasStrictFDerivAt g G 0 :=
    (hf.comp (f := Prod.fst) (0 : T × T) hasStrictFDerivAt_fst).add
      (R.hasStrictFDerivAt.comp (f := Prod.snd) (0 : T × T) hasStrictFDerivAt_snd)
  have hg0 (t : T) : g (t, 0) = f t := by simp [g]
  have hsurj : G.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    have hy : y - R (B y) ∈ A.range := by
      rw [hA, LinearMap.mem_ker]
      change B (y - R (B y)) = 0
      rw [map_sub, hR, sub_self]
    obtain ⟨t, ht⟩ := hy
    refine ⟨(t, B y), ?_⟩
    change A t + R (B y) = y
    change A t = _ at ht
    rw [ht, sub_add_cancel]
  -- The time and the integral values together detect the transverse displacement.
  let q := fun p : T × T => (p.1, F (g p))
  have hFg : HasStrictFDerivAt F B (g 0) := by
    rw [show g 0 = f 0 from hg0 0]
    exact hF
  have hq : HasStrictFDerivAt q
      (ContinuousLinearEquiv.refl ℝ (T × T)).toContinuousLinearMap 0 := by
    have hid : P.prod (B.comp G) =
        (ContinuousLinearEquiv.refl ℝ (T × T)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro p
      change (p.1, B (A p.1 + R p.2)) = p
      rw [map_add, hBA, hR, zero_add]
    rw [← hid]
    exact hasStrictFDerivAt_fst.prodMk (hFg.comp _ hg)
  let e := hq.toOpenPartialHomeomorph q
  have he : e.source ∈ 𝓝 (0 : T × T) :=
    e.open_source.mem_nhds hq.mem_toOpenPartialHomeomorph_source
  have he' : {p : T × T | (p.1, (0 : T)) ∈ e.source} ∈ 𝓝 (0 : T × T) :=
    (continuousAt_fst.prodMk continuousAt_const) he
  have hmem : g '' (e.source ∩ {p : T × T | (p.1, (0 : T)) ∈ e.source} ∩
      {p : T × T | p.1 ∈ V}) ∈ 𝓝 (f 0) := by
    rw [← show g 0 = f 0 from hg0 0, ← hg.map_nhds_eq_of_surj hsurj]
    exact image_mem_map (inter_mem (inter_mem he he') (continuousAt_fst hV))
  filter_upwards [hmem] with y hy
  obtain ⟨p, ⟨⟨hp, hp'⟩, hv⟩, rfl⟩ := hy
  intro h
  have heq : q p = q (p.1, 0) := by simp [q, hg0, h, hconst]
  have heq' := e.injOn hp hp' (by
    simpa only [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using heq)
  exact ⟨p.1, hv, (hg0 p.1).symm.trans (congrArg g heq'.symm)⟩

end RegularOrbit

/-- The image of each neighbourhood of zero under the orbit map is a neighbourhood
of the initial point in the component. -/
lemma jointFlow_image_mem_nhds (y : connectedComponentIn (LI.jointLevel c) x)
    {V : Set (Fin d → ℝ)} (hV : V ∈ 𝓝 0) :
    (fun t => LI.jointFlow hc t y) '' V ∈ 𝓝 y := by
  have hval (z : connectedComponentIn (LI.jointLevel c) x) :
      LI.integralMap z.val = c :=
    funext (connectedComponentIn_subset _ _ z.property).2
  have hz : (LI.jointFlow hc 0 y).val ∈ U :=
    (connectedComponentIn_subset _ _ (LI.jointFlow hc 0 y).property).1
  have h := orbit_neighbourhood (LI.hasStrictFDerivAt_orbit hc y 0)
    (LI.hasStrictFDerivAt_integralMap hz) (LI.range_integralDifferential hz)
    (LI.range_orbitDifferential hz) (fun _ => (hval _).trans (hval _).symm) hV
  simp only [LI.jointFlow_zero] at h
  filter_upwards [Topology.IsEmbedding.subtypeVal.continuous.continuousAt.preimage_mem_nhds h]
    with z hz'
  obtain ⟨t, ht, he⟩ := hz' ((hval z).trans (hval y).symm)
  exact ⟨t, ht, Subtype.ext he⟩

/-- All points on the connected component lie on one joint orbit. -/
lemma jointFlow_transitive (y z : connectedComponentIn (LI.jointLevel c) x) :
    ∃ t, LI.jointFlow hc t y = z := by
  have : PreconnectedSpace (connectedComponentIn (LI.jointLevel c) x) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let P := fun a b : connectedComponentIn (LI.jointLevel c) x =>
    ∃ t, LI.jointFlow hc t a = b
  apply isPreconnected_univ.induction₂ P _ _ _ (mem_univ y) (mem_univ z)
  · intro a _
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (LI.jointFlow_image_mem_nhds hc a (V := Set.univ) univ_mem)] with b hb
    obtain ⟨t, _, ht⟩ := hb
    exact ⟨t, ht⟩
  · rintro a b e _ _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
    exact ⟨s + t, LI.jointFlow_add hc _ _ _⟩
  · rintro a b _ _ ⟨t, rfl⟩
    exact ⟨-t, by rw [← LI.jointFlow_add, neg_add_cancel, LI.jointFlow_zero]⟩

/-!

## D. The period group and the invariant torus

-/

/-- The period subgroup of the joint flow at a point of the compact component. -/
def periods (y : connectedComponentIn (LI.jointLevel c) x) : AddSubgroup (Fin d → ℝ) where
  carrier := {t | LI.jointFlow hc t y = y}
  zero_mem' := LI.jointFlow_zero hc y
  add_mem' := by
    intro t s ht hs
    change LI.jointFlow hc (t + s) y = y
    rw [LI.jointFlow_add, show LI.jointFlow hc s y = y from hs]
    exact ht
  neg_mem' := by
    intro t ht
    have he := congrArg (LI.jointFlow hc (-t)) (show LI.jointFlow hc t y = y from ht)
    rw [← LI.jointFlow_add, neg_add_cancel, LI.jointFlow_zero] at he
    exact he.symm

lemma jointFlow_eq_iff (y : connectedComponentIn (LI.jointLevel c) x)
    (a b : Fin d → ℝ) :
    LI.jointFlow hc a y = LI.jointFlow hc b y ↔ a - b ∈ LI.periods hc y := by
  change _ ↔ LI.jointFlow hc (a - b) y = y
  constructor
  · intro h
    rw [sub_eq_neg_add, LI.jointFlow_add, h, ← LI.jointFlow_add, neg_add_cancel,
      LI.jointFlow_zero]
  · intro h
    rw [← sub_add_cancel a b, add_comm, LI.jointFlow_add, h]

lemma isOpenMap_orbit (y : connectedComponentIn (LI.jointLevel c) x) :
    IsOpenMap (fun t => LI.jointFlow hc t y) := by
  intro V hv
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t, ht, rfl⟩
  have h : {s | s + t ∈ V} ∈ 𝓝 (0 : Fin d → ℝ) :=
    (continuousAt_id.add continuousAt_const) (hv.mem_nhds (by simpa using ht))
  refine Filter.mem_of_superset (LI.jointFlow_image_mem_nhds hc (LI.jointFlow hc t y) h) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s + t, hs, LI.jointFlow_add hc s t y⟩

lemma ker_orbitDifferential (hz : x ∈ U) : (LI.orbitDifferential x).ker = ⊥ := by
  have h := (LI.orbitDifferential x).toLinearMap.finrank_range_add_finrank_ker
  rw [LI.range_orbitDifferential hz, LI.finrank_ker_integralDifferential hz, Module.finrank_pi,
    Fintype.card_fin] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

lemma injOn_orbit (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ V ∈ 𝓝 (0 : Fin d → ℝ), InjOn (fun t => LI.jointFlow hc t y) V := by
  have hd := LI.hasStrictFDerivAt_orbit hc y 0
  rw [LI.jointFlow_zero] at hd
  have hy : y.val ∈ U := (connectedComponentIn_subset _ _ y.property).1
  obtain ⟨r, hr⟩ := (LI.orbitDifferential y.val).toLinearMap.exists_leftInverse_of_injective
    (LI.ker_orbitDifferential hy)
  let R := r.toContinuousLinearMap
  let f := fun t => R (LI.jointFlow hc t y).val
  have hf : HasStrictFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).toContinuousLinearMap 0 := by
    have he : R.comp (LI.orbitDifferential y.val) =
        (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).toContinuousLinearMap :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hr v
    rw [← he]
    exact R.hasStrictFDerivAt.comp _ hd
  let e := hf.toOpenPartialHomeomorph f
  refine ⟨e.source, e.open_source.mem_nhds hf.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro a ha b hb he
  apply e.injOn ha hb
  simpa only [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, f] using
    congrArg (fun z => R (z : connectedComponentIn (LI.jointLevel c) x).val) he

/-- No arbitrarily short nonzero period exists on the regular component. -/
lemma discrete_periods (y : connectedComponentIn (LI.jointLevel c) x) :
    DiscreteTopology (LI.periods hc y) := by
  obtain ⟨V, hv, hinj⟩ := LI.injOn_orbit hc y
  rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_iff_mem_nhds]
  rintro t (rfl : t = 0)
  filter_upwards [Topology.IsEmbedding.subtypeVal.continuous.continuousAt.preimage_mem_nhds hv]
    with u hu
  exact Subtype.ext (hinj hu (mem_of_mem_nhds hv)
    (u.property.trans (LI.jointFlow_zero hc y).symm))

/-- The compact component is the torus of joint times modulo the periods. The orbit map
identifies translation on this torus with Hamiltonian evolution. -/
lemma exists_torus_equiv (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ e : ((Fin d → ℝ) ⧸ LI.periods hc y) ≃ₜ connectedComponentIn (LI.jointLevel c) x,
      ∀ t : Fin d → ℝ, e (QuotientAddGroup.mk t) = LI.jointFlow hc t y := by
  let Q := (Fin d → ℝ) ⧸ LI.periods hc y
  let π : (Fin d → ℝ) → Q := QuotientAddGroup.mk
  have hπ : Function.Surjective π := QuotientAddGroup.mk_surjective
  let f := fun z : Q => LI.jointFlow hc (Function.surjInv hπ z) y
  have h (t : Fin d → ℝ) : f (π t) = LI.jointFlow hc t y :=
    (LI.jointFlow_eq_iff hc y _ _).mpr
      (QuotientAddGroup.eq_iff_sub_mem.mp (Function.surjInv_eq hπ _))
  have hinj : Function.Injective f := by
    intro u v
    obtain ⟨a, rfl⟩ := hπ u
    obtain ⟨b, rfl⟩ := hπ v
    rw [h, h]
    exact fun he => QuotientAddGroup.eq_iff_sub_mem.mpr ((LI.jointFlow_eq_iff hc y a b).mp he)
  have hsur : Function.Surjective f := by
    intro z
    obtain ⟨t, ht⟩ := LI.jointFlow_transitive hc y z
    exact ⟨π t, (h t).trans ht⟩
  have hq : Topology.IsQuotientMap π := QuotientAddGroup.isQuotientMap_mk _
  have he : f ∘ π = fun t => LI.jointFlow hc t y := funext h
  have hcont : Continuous f := by
    rw [hq.continuous_iff, he]
    exact (LI.continuous_orbit hc y).subtype_mk _
  have hopen : IsOpenMap f := by
    apply IsOpenMap.of_comp hq.continuous hπ
    rw [he]
    exact LI.isOpenMap_orbit hc y
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsur⟩).toHomeomorphOfContinuousOpen hcont hopen, h⟩

/-- The period subgroup is cocompact. Together with discreteness this makes it a full
lattice in the space of joint times. -/
lemma compact_quotient_periods (y : connectedComponentIn (LI.jointLevel c) x) :
    CompactSpace ((Fin d → ℝ) ⧸ LI.periods hc y) := by
  obtain ⟨e, _⟩ := LI.exists_torus_equiv hc y
  have : CompactSpace (connectedComponentIn (LI.jointLevel c) x) := isCompact_iff_compactSpace.mp hc
  exact e.symm.compactSpace

/-- In time coordinates on the torus, each first integral generates uniform translation
along its own coordinate axis. -/
lemma exists_linear_evolution (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ e : ((Fin d → ℝ) ⧸ LI.periods hc y) ≃ₜ connectedComponentIn (LI.jointLevel c) x,
      e 0 = y ∧ ∀ i s z, e (QuotientAddGroup.mk (Pi.single i s : Fin d → ℝ) + z) =
        LI.evolution hc i s (e z) := by
  obtain ⟨e, he⟩ := LI.exists_torus_equiv hc y
  refine ⟨e, (he 0).trans (LI.jointFlow_zero hc y), ?_⟩
  intro i s z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_add, he, he, LI.jointFlow_add, LI.jointFlow_single]

/-!

## E. Hamilton's equations in torus coordinates

-/

open Time

/-- The torus translation for the distinguished integral solves Hamilton's equations
in the original momentum-position coordinates. -/
lemma torus_hamilton_eq (y : connectedComponentIn (LI.jointLevel c) x) :
    ∃ (i : Fin d) (e : ((Fin d → ℝ) ⧸ LI.periods hc y) ≃ₜ
      connectedComponentIn (LI.jointLevel c) x), LI.f i = H ∧ e 0 = y ∧
      ∀ z, let γ := fun t : Time =>
        (e (QuotientAddGroup.mk (Pi.single i (toRealCLE t) : Fin d → ℝ) + z)).val
      hamiltonEqOp (fun _ => H) (fun t => (γ t).1) (fun t => (γ t).2) = 0 := by
  obtain ⟨i, hi⟩ := LI.exists_hamiltonian
  obtain ⟨e, he, hflow⟩ := LI.exists_linear_evolution hc y
  refine ⟨i, e, hi, he, fun z => ?_⟩
  simp only [hflow, hamiltonEqOp_eq_zero_iff_hamiltons_equations]
  constructor
  · intro t
    have h := (LI.evolution_deriv hc i (e z) (toRealCLE t)).snd
    simp only [velocity, hi] at h
    exact deriv_comp_toRealCLE_of_hasDerivAt _ t _ h
  · intro t
    have h := (LI.evolution_deriv hc i (e z) (toRealCLE t)).fst
    simp only [velocity, hi] at h
    exact deriv_comp_toRealCLE_of_hasDerivAt _ t _ h

end ClassicalMechanics.LiouvilleIntegrableOn
