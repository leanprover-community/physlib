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

This is the curvature invariant that separates genuine curvature from a coordinate artefact: it is
the quantity that blows up at `r = 0` even though the profile and the connection stay finite there,
and it is constant along the horizon at `r = 2M`, where the chart only appears singular.

## ii. Key results

- `Metrics.Spherical.kretschmann_value` : `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`.

## iii. Table of contents

- A. The value of the scalar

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

## A. The value of the scalar

Expanding `kretschmann_eq` gives the `256` summands of the fourfold sum. The two parametric
vanishings of `Metrics.self_first` and `Metrics.self_last` dispose of the `112` summands whose
indices repeat inside a pair. The antisymmetries and the exchange of the two pairs, oriented as
rewrite rules, carry every other summand to the orientation in which both pairs increase and
follow in the order `t < r < θ < φ`, so the fifteen vanishings and the six values of
`CovariantRiemann` reduce the sum to the squares of the six components. What remains is
arithmetic in the profile and its derivatives.

-/

/-- The Kretschmann scalar of the static spherical chart as a function of the profile and its
first two derivatives: `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`. -/
theorem kretschmann_value (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hf0 : S.metricFn (radius x) ≠ 0) (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmann S x =
      (deriv (deriv S.metricFn) (radius x)) ^ 2 +
        4 * (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 +
          4 * (1 - S.metricFn (radius x)) ^ 2 / (radius x) ^ 4 := by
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
  have value_trtr := covariantRiemann_trtr S x hx hcont hd hf hf0 hf'
  have value_tthtth := covariantRiemann_tthtth S x hx hcont hd hf hf0
  have value_tphtph := covariantRiemann_tphtph S x hx hcont hd hf hf0
  have value_rthrth := covariantRiemann_rthrth S x hx hcont hd hf hf0 hdom hgC2
  have value_rphrph := covariantRiemann_rphrph S x hx hcont hd hf hf0 hdom hgC2
  have value_thphthph := covariantRiemann_thphthph S x hx hcont hd hf hf0 hdom hgC2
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
    pairSymm_thph_rph, hz1, hz2, value_trtr, value_tthtth, value_tphtph, value_rthrth,
    value_rphrph, value_thphthph, zero_trtth, zero_trtph, zero_trrth, zero_trrph, zero_trthph,
    zero_tthtph, zero_tthrth, zero_tthrph, zero_tththph, zero_tphrth, zero_tphrph, zero_tphthph,
    zero_rthrph, zero_rththph, zero_rphthph]
  simp only [ginvComp_tt, ginvComp_rr, ginvComp_thetatheta, ginvComp_phiphi, mul_zero, add_zero,
    zero_add, pow_two, neg_mul_neg, neg_zero, neg_neg]
  field_simp [hx.1, hx.2.2, hf0]
  ring

end Metrics.Spherical

end GeneralRelativity

