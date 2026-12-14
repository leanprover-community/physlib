/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.CovariantRiemann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.CovariantRiemann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The value of the Kretschmann scalar of the static spherical chart

The scalar evaluated in closed form from the six nonvanishing components of the chart.

## i. Overview

The Kretschmann scalar contracts four inverse-metric slots against squares of covariant Riemann
components. In the static spherical chart a covariant component vanishes unless the two index
pairs agree, so of the `256` summands only the `24` orientations of the six index pairs survive.
Their values are the six the chart tabulates in `CovariantRiemann`, whose fifteen vanishing
patterns cover the remaining orientations, and the surviving sum is the rational expression in
the profile and its first two derivatives.

The six surviving index pairs `{t, r}`, `{t, θ}`, `{t, φ}`, `{r, θ}`, `{r, φ}` and `{θ, φ}` split
the sum into six independent pieces. Each piece contributes the four orientations of its pair,
all weighted by the same product of inverse-metric entries and the same squared component, so it
is the single number `Metrics.Spherical.kretschmannPairContribution`. Section A evaluates the six
pieces, section B reduces the sum to them, and section C adds the six values.

This is the curvature invariant that separates genuine curvature from a coordinate artefact: it is
the quantity that blows up at `r = 0` even though the profile and the connection stay finite there,
and it is constant along the horizon at `r = 2M`, where the chart only appears singular.

## ii. Key results

- `Metrics.Spherical.kretschmannPairContribution` : the contribution of one index pair to the sum.
- `Metrics.Spherical.kretschmannPairContribution_tr` and its five companions : the value of each
  of the six pair contributions.
- `Metrics.Spherical.kretschmann_eq_pair_sum` : `K` is the sum of the six pair contributions.
- `Metrics.Spherical.kretschmann_value` : `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`.

## iii. Table of contents

- A. The six pair contributions
- B. The reduction of the fourfold sum
- C. The value of the scalar

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13 (Sec. 13.5).
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spherical

/-!

## A. The six pair contributions

A covariant component of the chart pairs the index set `{ρ, σ}` with `{μ, ν}`, and it vanishes
unless the two sets agree. For a pair `{a, b}` with `a ≠ b` the agreeing orientations are
`(a, b, a, b)`, `(a, b, b, a)`, `(b, a, a, b)` and `(b, a, b, a)`. The antisymmetries of the
covariant curvature make the four components alternate in sign, so the four squares coincide and
the four weights coincide as well, since the inverse metric is diagonal. The pair therefore
contributes `4 (g^{aa} g^{bb})² R_{abab}²`, which is the definition below, and the six lemmas of
this section evaluate it for the six pairs.

-/

/-- The contribution of one index pair to the Kretschmann sum: the four orientations in which both
index pairs are `{a, b}`, each weighted by the four diagonal entries of the inverse metric and by
the square of the covariant component. -/
noncomputable def kretschmannPairContribution (S : StaticSphericalMetric) (x : SpaceTime 3)
    (a b : Fin 1 ⊕ Fin 3) : ℝ :=
  4 * (ginvComp S x a a * ginvComp S x b b) ^ 2 *
    (toCoordinateMetric S).covariantRiemannComp x a b a b ^ 2

/-- The pair `{t, r}` contributes `(f'')²`. -/
lemma kretschmannPairContribution_tr (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hf0 : S.metricFn (radius x) ≠ 0)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmannPairContribution S x (Sum.inl 0) (Sum.inr 0) =
      (deriv (deriv S.metricFn) (radius x)) ^ 2 := by
  have hcont : ContinuousAt S.metricFn (radius x) := hc2.continuousAt
  have hf : DifferentiableAt ℝ S.metricFn (radius x) := hc2.differentiableAt (by norm_num)
  have hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s :=
    (hc2.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x) :=
    (hc2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [kretschmannPairContribution, ginvComp_tt, ginvComp_rr,
    covariantRiemann_trtr S x hx hcont hd hf hf0 hf']
  field_simp [hf0]
  ring

/-- The pair `{t, θ}` contributes `f'²/r²`. -/
lemma kretschmannPairContribution_tth (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hf0 : S.metricFn (radius x) ≠ 0)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmannPairContribution S x (Sum.inl 0) (Sum.inr 1) =
      (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 := by
  have hcont : ContinuousAt S.metricFn (radius x) := hc2.continuousAt
  have hf : DifferentiableAt ℝ S.metricFn (radius x) := hc2.differentiableAt (by norm_num)
  have hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s :=
    (hc2.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  rw [kretschmannPairContribution, ginvComp_tt, ginvComp_thetatheta,
    covariantRiemann_tthtth S x hx hcont hd hf hf0]
  field_simp [hx.1, hf0]
  ring

/-- The pair `{t, φ}` contributes `f'²/r²`. -/
lemma kretschmannPairContribution_tph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hf0 : S.metricFn (radius x) ≠ 0)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmannPairContribution S x (Sum.inl 0) (Sum.inr 2) =
      (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 := by
  have hcont : ContinuousAt S.metricFn (radius x) := hc2.continuousAt
  have hf : DifferentiableAt ℝ S.metricFn (radius x) := hc2.differentiableAt (by norm_num)
  have hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s :=
    (hc2.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  rw [kretschmannPairContribution, ginvComp_tt, ginvComp_phiphi,
    covariantRiemann_tphtph S x hx hcont hd hf hf0]
  field_simp [hx.1, hx.2.2, hf0]
  ring

/-- The pair `{r, θ}` contributes `f'²/r²`. -/
lemma kretschmannPairContribution_rth (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hf0 : S.metricFn (radius x) ≠ 0)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmannPairContribution S x (Sum.inr 0) (Sum.inr 1) =
      (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 := by
  have hcont : ContinuousAt S.metricFn (radius x) := hc2.continuousAt
  have hf : DifferentiableAt ℝ S.metricFn (radius x) := hc2.differentiableAt (by norm_num)
  have hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s :=
    (hc2.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hdom : (toCoordinateMetric S).domain ∈ nhds x := by
    rw [toCoordinateMetric_domain]
    exact eventually_regular S hx hcont
  have hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j
  rw [kretschmannPairContribution, ginvComp_rr, ginvComp_thetatheta,
    covariantRiemann_rthrth S x hx hcont hd hf hf0 hdom hgC2]
  field_simp [hx.1, hf0]
  ring

/-- The pair `{r, φ}` contributes `f'²/r²`. -/
lemma kretschmannPairContribution_rph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hf0 : S.metricFn (radius x) ≠ 0)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmannPairContribution S x (Sum.inr 0) (Sum.inr 2) =
      (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 := by
  have hcont : ContinuousAt S.metricFn (radius x) := hc2.continuousAt
  have hf : DifferentiableAt ℝ S.metricFn (radius x) := hc2.differentiableAt (by norm_num)
  have hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s :=
    (hc2.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hdom : (toCoordinateMetric S).domain ∈ nhds x := by
    rw [toCoordinateMetric_domain]
    exact eventually_regular S hx hcont
  have hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j
  rw [kretschmannPairContribution, ginvComp_rr, ginvComp_phiphi,
    covariantRiemann_rphrph S x hx hcont hd hf hf0 hdom hgC2]
  field_simp [hx.1, hx.2.2, hf0]
  ring

/-- The pair `{θ, φ}` contributes `4 (1 - f)²/r⁴`. -/
lemma kretschmannPairContribution_thph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hf0 : S.metricFn (radius x) ≠ 0)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmannPairContribution S x (Sum.inr 1) (Sum.inr 2) =
      4 * (1 - S.metricFn (radius x)) ^ 2 / (radius x) ^ 4 := by
  have hcont : ContinuousAt S.metricFn (radius x) := hc2.continuousAt
  have hf : DifferentiableAt ℝ S.metricFn (radius x) := hc2.differentiableAt (by norm_num)
  have hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s :=
    (hc2.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hdom : (toCoordinateMetric S).domain ∈ nhds x := by
    rw [toCoordinateMetric_domain]
    exact eventually_regular S hx hcont
  have hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j
  rw [kretschmannPairContribution, ginvComp_thetatheta, ginvComp_phiphi,
    covariantRiemann_thphthph S x hx hcont hd hf hf0 hdom hgC2]
  field_simp [hx.1, hx.2.2]

/-!

## B. The reduction of the fourfold sum

Expanding `kretschmann_eq` gives the `256` summands of the fourfold sum. The two parametric
vanishings of `Metrics.self_first` and `Metrics.self_last` dispose of the `112` summands whose
indices repeat inside a pair. The antisymmetries and the exchange of the two pairs, oriented as
rewrite rules, carry every other summand to the orientation in which both pairs increase and
follow in the order `t < r < θ < φ`, and the fifteen vanishings of `CovariantRiemann` remove the
summands whose two pairs differ. What remains is the `24` orientations of the six pairs, which
group into the six contributions of section A.

-/

/-- The Kretschmann scalar of the static spherical chart is the sum of the contributions of the
six index pairs `{t, r}`, `{t, θ}`, `{t, φ}`, `{r, θ}`, `{r, φ}` and `{θ, φ}`. -/
lemma kretschmann_eq_pair_sum (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hf0 : S.metricFn (radius x) ≠ 0)
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmann S x =
      kretschmannPairContribution S x (Sum.inl 0) (Sum.inr 0) +
        kretschmannPairContribution S x (Sum.inl 0) (Sum.inr 1) +
          kretschmannPairContribution S x (Sum.inl 0) (Sum.inr 2) +
            kretschmannPairContribution S x (Sum.inr 0) (Sum.inr 1) +
              kretschmannPairContribution S x (Sum.inr 0) (Sum.inr 2) +
                kretschmannPairContribution S x (Sum.inr 1) (Sum.inr 2) := by
  have hcont : ContinuousAt S.metricFn (radius x) := hc2.continuousAt
  have hf : DifferentiableAt ℝ S.metricFn (radius x) := hc2.differentiableAt (by norm_num)
  have hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s :=
    (hc2.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x) :=
    (hc2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdom : (toCoordinateMetric S).domain ∈ nhds x := by
    rw [toCoordinateMetric_domain]
    exact eventually_regular S hx hcont
  have hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j
  rw [kretschmann_eq]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  have hz1 := Metrics.self_first (toCoordinateMetric S) x hdom hgC2
  have hz2 := Metrics.self_last (toCoordinateMetric S) x
  have zero_trtth := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
  have zero_trtph := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
  have zero_trrth := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
  have zero_trrph := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
  have zero_trthph := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
  have zero_tthtph := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
  have zero_tthrth := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
  have zero_tthrph := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
  have zero_tththph := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
  have zero_tphrth := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
  have zero_tphrph := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
  have zero_tphthph := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
  have zero_rthrph := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
  have zero_rththph := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
  have zero_rphthph := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0

  have skewFirst_tr := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 0) (Sum.inl 0) m n
  have skewFirst_tth := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 1) (Sum.inl 0) m n
  have skewFirst_tph := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 2) (Sum.inl 0) m n
  have skewFirst_rth := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 1) (Sum.inr 0) m n
  have skewFirst_rph := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 2) (Sum.inr 0) m n
  have skewFirst_thph := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 2) (Sum.inr 1) m n
  have skewLast_tr := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 0) (Sum.inl 0)
  have skewLast_tth := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 1) (Sum.inl 0)
  have skewLast_tph := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 2) (Sum.inl 0)
  have skewLast_rth := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 1) (Sum.inr 0)
  have skewLast_rph := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 2) (Sum.inr 0)
  have skewLast_thph := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 2) (Sum.inr 1)
  have pairSymm_tth_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_tph_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_tph_tth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_rth_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_rth_tth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_rth_tph : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_rph_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_rph_tth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_rph_tph : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_rph_rth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_thph_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_thph_tth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_thph_tph : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_thph_rth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have pairSymm_thph_rph : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _

  simp only [skewFirst_tr, skewFirst_tth, skewFirst_tph, skewFirst_rth, skewFirst_rph,
    skewFirst_thph, skewLast_tr, skewLast_tth, skewLast_tph, skewLast_rth, skewLast_rph,
    skewLast_thph, pairSymm_tth_tr, pairSymm_tph_tr, pairSymm_tph_tth, pairSymm_rth_tr,
    pairSymm_rth_tth, pairSymm_rth_tph, pairSymm_rph_tr, pairSymm_rph_tth, pairSymm_rph_tph,
    pairSymm_rph_rth, pairSymm_thph_tr, pairSymm_thph_tth, pairSymm_thph_tph, pairSymm_thph_rth,
    pairSymm_thph_rph, hz1, hz2, zero_trtth, zero_trtph, zero_trrth, zero_trrph, zero_trthph,
    zero_tthtph, zero_tthrth, zero_tthrph, zero_tththph, zero_tphrth, zero_tphrph, zero_tphthph,
    zero_rthrph, zero_rththph, zero_rphthph]
  simp only [kretschmannPairContribution]
  ring

/-!

## C. The value of the scalar

Adding the six contributions of section A, with the four pairs `{t, θ}`, `{t, φ}`, `{r, θ}` and
`{r, φ}` sharing the value `f'²/r²`, gives the closed form.

-/

/-- The Kretschmann scalar of the static spherical chart as a function of the profile and its
first two derivatives: `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`. -/
theorem kretschmann_value (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hf0 : S.metricFn (radius x) ≠ 0) (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmann S x =
      (deriv (deriv S.metricFn) (radius x)) ^ 2 +
        4 * (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 +
          4 * (1 - S.metricFn (radius x)) ^ 2 / (radius x) ^ 4 := by
  rw [kretschmann_eq_pair_sum S x hx hf0 hc2,
    kretschmannPairContribution_tr S x hx hf0 hc2,
    kretschmannPairContribution_tth S x hx hf0 hc2,
    kretschmannPairContribution_tph S x hx hf0 hc2,
    kretschmannPairContribution_rth S x hx hf0 hc2,
    kretschmannPairContribution_rph S x hx hf0 hc2,
    kretschmannPairContribution_thph S x hx hf0 hc2]
  ring

end Metrics.Spherical

end GeneralRelativity
