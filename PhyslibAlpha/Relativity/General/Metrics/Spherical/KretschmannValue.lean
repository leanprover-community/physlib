/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.KretschmannReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The value of the Kretschmann scalar of the static spherical chart

The scalar evaluated in closed form from the six nonvanishing components of the chart.

## i. Overview

The Kretschmann scalar contracts four inverse-metric slots against squares of covariant Riemann
components. In the static spherical chart a covariant component vanishes unless the two index
pairs agree, so of the `256` summands only the `24` orientations of the six index pairs survive.
Their values are the six the chart tabulates in `KretschmannReduction`, whose fifteen vanishing
patterns cover the remaining orientations, and the surviving sum is the rational expression in
the profile and its first two derivatives.

## ii. Key results

- `Metrics.Spherical.kretschmann_value` : `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`.

## iii. Table of contents

- A. The vanishing components with a repeated index
- B. The value of the scalar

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

## A. The vanishing components with a repeated index

Antisymmetry of the covariant curvature in either index pair kills every component that repeats
an index inside a pair.

-/

/-- A covariant component with a repeated first index vanishes. -/
lemma covariantRiemann_zero_repeated_first (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hdom : (toCoordinateMetric S).domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x)
    (ρ μ ν : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).covariantRiemannComp x ρ ρ μ ν = 0 := by
  have h := CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 ρ ρ μ ν
  linarith

/-- A covariant component with a repeated last index vanishes. -/
lemma covariantRiemann_zero_repeated_last (S : StaticSphericalMetric) (x : SpaceTime 3)
    (ρ σ μ : Fin 1 ⊕ Fin 3) :
    (toCoordinateMetric S).covariantRiemannComp x ρ σ μ μ = 0 := by
  have h := CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x ρ σ μ μ
  linarith

/-!

## B. The value of the scalar

Expanding `kretschmann_eq` gives the `256` summands of the fourfold sum. The two parametric
vanishings of section A dispose of the `112` summands whose indices repeat inside a pair. The
antisymmetries and the exchange of the two pairs, oriented as rewrite rules, carry every other
summand to the orientation in which both pairs increase and follow in the order `t < r < θ < φ`,
so the fifteen vanishings and the six values of `KretschmannReduction` reduce the sum to the
squares of the six components. What remains is arithmetic in the profile and its derivatives.

-/

/-- The Kretschmann scalar of the static spherical chart as a function of the profile and its
first two derivatives: `K = f''² + 4 f'²/r² + 4 (1 - f)²/r⁴`. -/
theorem kretschmann_value (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x))
    (hc2 : ContDiffAt ℝ 2 S.metricFn (radius x)) :
    kretschmann S x =
      (deriv (deriv S.metricFn) (radius x)) ^ 2 +
        4 * (deriv S.metricFn (radius x)) ^ 2 / (radius x) ^ 2 +
          4 * (1 - S.metricFn (radius x)) ^ 2 / (radius x) ^ 4 := by
  have hdom : (toCoordinateMetric S).domain ∈ nhds x := by
    rw [toCoordinateMetric_domain]
    exact eventually_regular S hx hcont
  have hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x := by
    intro i j
    simpa only [toCoordinateMetric_gComp] using contDiffAt_two_gComp S x hx hc2 i j
  rw [kretschmann_eq]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  -- The two parametric vanishings and the twenty-one representatives
  have hz1 := covariantRiemann_zero_repeated_first S x hdom hgC2
  have hz2 := covariantRiemann_zero_repeated_last S x
  have v_trtr := covariantRiemann_trtr S x hx hcont hd hf hf0 hf'
  have v_tthtth := covariantRiemann_tthetathetat S x hx hcont hd hf hf0
  have v_tphtph := covariantRiemann_tphitphit S x hx hcont hd hf hf0
  have v_rthrth := covariantRiemann_rthetar S x hx hcont hd hf hf0 hdom hgC2
  have v_rphrph := covariantRiemann_rphir S x hx hcont hd hf hf0 hdom hgC2
  have v_thphthph := covariantRiemann_thetaphi S x hx hcont hd hf hf0 hdom hgC2
  have z_trtth := covariantRiemann_zero_trtth S x hx hcont hd hf hf0 hf'
  have z_trtph := covariantRiemann_zero_trtph S x hx hcont hd hf hf0 hf'
  have z_trrth := covariantRiemann_zero_trrth S x hx hcont hd hf hf0
  have z_trrph := covariantRiemann_zero_trrph S x hx hcont hd hf hf0
  have z_trthph := covariantRiemann_zero_trthph S x hx hcont hd hf hf0
  have z_tthtph := covariantRiemann_zero_tthtph S x hx hcont hd hf hf0
  have z_tthrth := covariantRiemann_zero_tthrth S x hx hcont hd hf hf0
  have z_tthrph := covariantRiemann_zero_tthrph S x hx hcont hd hf hf0
  have z_tththph := covariantRiemann_zero_tththph S x hx hcont hd hf hf0
  have z_tphrth := covariantRiemann_zero_tphrth S x hx hcont hd hf hf0
  have z_tphrph := covariantRiemann_zero_tphrph S x hx hcont hd hf hf0
  have z_tphthph := covariantRiemann_zero_tphthph S x hx hcont hd hf hf0
  have z_rthrph := covariantRiemann_zero_rthrph S x hx hcont hd hf hf0
  have z_rththph := covariantRiemann_zero_rththph S x hx hcont hd hf hf0
  have z_rphthph := covariantRiemann_zero_rphthph S x hx hcont hd hf hf0

  -- The symmetries, oriented so that every orientation reaches the representative
  -- whose pairs increase and whose first indices follow `t < r < θ < φ`.
  have sf_tr := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 0) (Sum.inl 0) m n
  have sf_tth := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 1) (Sum.inl 0) m n
  have sf_tph := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 2) (Sum.inl 0) m n
  have sf_rth := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 1) (Sum.inr 0) m n
  have sf_rph := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 2) (Sum.inr 0) m n
  have sf_thph := fun (m n : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_first (toCoordinateMetric S) hdom hgC2
      (Sum.inr 2) (Sum.inr 1) m n
  have sl_tr := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 0) (Sum.inl 0)
  have sl_tth := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 1) (Sum.inl 0)
  have sl_tph := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 2) (Sum.inl 0)
  have sl_rth := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 1) (Sum.inr 0)
  have sl_rph := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 2) (Sum.inr 0)
  have sl_thph := fun (r s : Fin 1 ⊕ Fin 3) =>
    CoordinateMetric.covariantRiemannComp_skew_last (toCoordinateMetric S) x
      r s (Sum.inr 2) (Sum.inr 1)
  have ps_tth_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_tph_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_tph_tth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_rth_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_rth_tth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_rth_tph : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 2) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_rph_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_rph_tth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_rph_tph : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_rph_rth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_thph_tr : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 0) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_thph_tth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_thph_tph : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_thph_rth : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _
  have ps_thph_rph : (toCoordinateMetric S).covariantRiemannComp x
      (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      (toCoordinateMetric S).covariantRiemannComp x
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_pair_symm (toCoordinateMetric S) hdom hgC2
      _ _ _ _

  simp only [sf_tr, sf_tth, sf_tph, sf_rth, sf_rph, sf_thph, sl_tr, sl_tth, sl_tph, sl_rth,
    sl_rph, sl_thph, ps_tth_tr, ps_tph_tr, ps_tph_tth, ps_rth_tr, ps_rth_tth, ps_rth_tph,
    ps_rph_tr, ps_rph_tth, ps_rph_tph, ps_rph_rth, ps_thph_tr, ps_thph_tth, ps_thph_tph,
    ps_thph_rth, ps_thph_rph, hz1, hz2, v_trtr, v_tthtth, v_tphtph, v_rthrth, v_rphrph,
    v_thphthph, z_trtth, z_trtph, z_trrth, z_trrph, z_trthph, z_tthtph, z_tthrth, z_tthrph,
    z_tththph, z_tphrth, z_tphrph, z_tphthph, z_rthrph, z_rththph, z_rphthph]
  simp only [ginvComp_tt, ginvComp_rr, ginvComp_thetatheta, ginvComp_phiphi, mul_zero, add_zero,
    zero_add, pow_two, neg_mul_neg, neg_zero, neg_neg]
  field_simp [hx.1, hx.2.2, hf0]
  ring

end Metrics.Spherical

end GeneralRelativity

