/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
public import PhyslibAlpha.Relativity.Modified.EinsteinCartan.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!

# Metric compatibility and contorsion

Metric-compatible affine connections and the contorsion tensor on `CoordinateMetric` and
`SpaceTime`.

## i. Overview

For a base metric `C : CoordinateMetric d` at `x : SpaceTime d` with partial derivatives `dg`,
every antisymmetric torsion tensor has a connection `Γ = Γ_LC + K`, where `Γ_LC` is the
Levi-Civita connection built from `C.ginvComp x` and `dg` (agreeing with `C.christoffel x` when
`dg` is the coordinate partial derivative `∂_k g_{ij}`), and `K` is the contorsion tensor built
from `C.gComp x`, `C.ginvComp x`, and the torsion.

## ii. Key results

- `MetricCompatible`, `EinsteinCartanData.MetricCompatible` : metric compatibility.
- `leviCivitaOfDeriv`, `leviCivitaOfDeriv_eq_christoffel`, `leviCivitaOfDeriv_symm`,
  `leviCivitaOfDeriv_compatible` : Levi-Civita connection from `dg`, agreement with
  `CoordinateMetric.christoffel`, symmetry, and metric compatibility.
- `contorsion`, `contorsion_torsion`, `leviCivita_add_contorsion_torsion` : contorsion and its
  torsion reconstruction.
- `leviCivita_add_contorsion_compatible`, `connection_unique` : compatibility of the
  Levi-Civita-plus-contorsion connection and uniqueness of metric-compatible connections.

## iii. Table of contents

- A. Metric compatibility and contorsion

## iv. References

* T. W. B. Kibble, *Lorentz Invariance and the Gravitational Field*, *Journal of Mathematical
  Physics* 2, pp. 212-221 (1961), Sec. 2-4. [ref: Kibble1961]
* Friedrich W. Hehl et al., *General Relativity with Spin and Torsion: Foundations and Prospects*,
  *Reviews of Modern Physics* 48, pp. 393-416 (1976), Sec. II. [ref: Hehl1976]
* I. L. Shapiro, *Physical Aspects of the Space-Time Torsion*, *Physics Reports* 357, pp. 113-213
  (2002), Sec. 2 (https://arxiv.org/pdf/hep-th/0103093#page=4). [ref: Shapiro2002torsion]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace EinsteinCartan

open CoordinateMetric SpaceTime

/-!

## A. Metric compatibility and contorsion

-/

/-- Metric compatibility condition `∇_k g_{ij} = ∂_k g_{ij} - Γ^m_{ki} g_{mj} - Γ^m_{kj} g_{im}
= 0` on `CoordinateMetric d` at `x : SpaceTime d`. -/
def MetricCompatible {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (Γ : AffineConnection d) : Prop :=
  ∀ k i j : Fin 1 ⊕ Fin d,
    dg k i j
      - (∑ m : Fin 1 ⊕ Fin d, Γ m k i * C.gComp x m j)
      - (∑ m : Fin 1 ⊕ Fin d, Γ m k j * C.gComp x i m) = 0

/-- Metric compatibility of an `EinsteinCartanData` geometry against metric derivatives `dg`. -/
def EinsteinCartanData.MetricCompatible {d : ℕ} (D : EinsteinCartanData d)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) : Prop :=
  EinsteinCartan.MetricCompatible D.M D.x dg D.conn

/-- Levi-Civita connection constructed from `C.ginvComp x` and metric partial derivatives
`dg k i j = ∂_k g_{ij}`. -/
noncomputable def leviCivitaOfDeriv {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) : AffineConnection d :=
  fun k i j => (1 / 2) * ∑ m : Fin 1 ⊕ Fin d,
    C.ginvComp x k m * (dg j m i + dg i m j - dg m i j)

/-- Evaluating `leviCivitaOfDeriv` on the spacetime partial derivatives `∂_k g_{ij}` of a
coordinate metric `C` at `x` reproduces `C.christoffel x`. -/
lemma leviCivitaOfDeriv_eq_christoffel {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (k i j : Fin 1 ⊕ Fin d) :
    leviCivitaOfDeriv C x (fun a b c => ∂_ a (fun y => C.gComp y b c) x) k i j =
      C.christoffel x k i j := by
  rw [leviCivitaOfDeriv, C.christoffel_formula]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : (fun y => C.gComp y m i) = (fun y => C.gComp y i m) :=
    funext fun y => C.gComp_symm y m i
  have h2 : (fun y => C.gComp y m j) = (fun y => C.gComp y j m) :=
    funext fun y => C.gComp_symm y m j
  rw [h1, h2]
  ring

/-- Symmetry of the Levi-Civita connection in its lower indices when `dg` is symmetric. -/
lemma leviCivitaOfDeriv_symm {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hdg : ∀ k i j, dg k i j = dg k j i) (k i j : Fin 1 ⊕ Fin d) :
    leviCivitaOfDeriv C x dg k i j = leviCivitaOfDeriv C x dg k j i := by
  simp only [leviCivitaOfDeriv]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hdg m i j, add_comm (dg j m i) (dg i m j)]

/-- Contracting the inverse metric against the metric components recovers any covector:
`∑ m, (∑ r, g^{mr} f_r) g_{mq} = f_q` on the regular domain. -/
private lemma sum_ginv_apply {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hx : x ∈ C.domain) (q : Fin 1 ⊕ Fin d) (f : Fin 1 ⊕ Fin d → ℝ) :
    (∑ m : Fin 1 ⊕ Fin d,
      (∑ r : Fin 1 ⊕ Fin d, C.ginvComp x m r * f r) * C.gComp x m q) = f q := by
  have hswap : (∑ m : Fin 1 ⊕ Fin d,
      (∑ r : Fin 1 ⊕ Fin d, C.ginvComp x m r * f r) * C.gComp x m q) =
      ∑ r : Fin 1 ⊕ Fin d, f r *
        (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x r m * C.gComp x m q) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
    rw [C.ginvComp_symm hx m r]
    ring
  rw [hswap]
  rw [Finset.sum_eq_single q]
  · simp [C.sum_ginv_mul_g hx q q]
  · intro r _ hr
    simp [C.sum_ginv_mul_g hx r q, hr]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- Contracting the Levi-Civita connection against the metric lowers its first index:
`∑ m, Γ_LC^m_{ki} g_{mq} = ½ (∂_i g_{qk} + ∂_k g_{qi} - ∂_q g_{ik})`. -/
private lemma leviCivita_mul_g {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hx : x ∈ C.domain)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (k i q : Fin 1 ⊕ Fin d) :
    (∑ m : Fin 1 ⊕ Fin d,
      leviCivitaOfDeriv C x dg m k i * C.gComp x m q) =
      (1 / 2) * (dg i q k + dg k q i - dg q k i) := by
  have h := sum_ginv_apply C hx q (fun r => dg i r k + dg k r i - dg r k i)
  calc (∑ m : Fin 1 ⊕ Fin d,
        leviCivitaOfDeriv C x dg m k i * C.gComp x m q)
      = ∑ m : Fin 1 ⊕ Fin d, (1 / 2 : ℝ) *
          ((∑ r : Fin 1 ⊕ Fin d, C.ginvComp x m r *
            (dg i r k + dg k r i - dg r k i)) * C.gComp x m q) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [leviCivitaOfDeriv]
        ring
    _ = (1 / 2 : ℝ) * (∑ m : Fin 1 ⊕ Fin d,
          (∑ r : Fin 1 ⊕ Fin d, C.ginvComp x m r *
            (dg i r k + dg k r i - dg r k i)) * C.gComp x m q) := by
        rw [Finset.mul_sum]
    _ = (1 / 2 : ℝ) * (dg i q k + dg k q i - dg q k i) := by rw [h]

/-- Metric compatibility of the Levi-Civita connection for a symmetric derivative array `dg` on
the regular domain. -/
lemma leviCivitaOfDeriv_compatible {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hx : x ∈ C.domain)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hdg : ∀ k i j, dg k i j = dg k j i) :
    MetricCompatible C x dg (leviCivitaOfDeriv C x dg) := by
  intro k i j
  have h1 := leviCivita_mul_g C x hx dg k i j
  have h2 := leviCivita_mul_g C x hx dg k j i
  have h2' : (∑ m : Fin 1 ⊕ Fin d,
      leviCivitaOfDeriv C x dg m k j * C.gComp x i m) =
      (1 / 2) * (dg j i k + dg k i j - dg i k j) := by
    simp_rw [C.gComp_symm x i]
    exact h2
  rw [h1, h2', hdg i j k, hdg k j i, hdg j k i]
  ring

/-- Contorsion tensor built from `C : CoordinateMetric d` at `x : SpaceTime d` and torsion `T`:
`K^k_{ij} = ½ (T^k_{ij} + g^{km} (g_{ir} T^r_{mj} + g_{jr} T^r_{mi}))`. -/
noncomputable def contorsion {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (T : AffineConnection d) : AffineConnection d :=
  fun k i j => (1 / 2) * (T k i j
    + ∑ m : Fin 1 ⊕ Fin d, C.ginvComp x k m *
      (∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r m j
        + ∑ r : Fin 1 ⊕ Fin d, C.gComp x j r * T r m i))

/-- Contorsion reproduces the prescribed antisymmetric torsion tensor:
`torsion (contorsion C x T) = T`. -/
lemma contorsion_torsion {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (T : AffineConnection d) (hT : ∀ k i j, T k i j = -T k j i) :
    torsion (contorsion C x T) = T := by
  ext k i j
  simp only [torsion, contorsion]
  have h1 : ∀ m : Fin 1 ⊕ Fin d,
      (∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r m j
          + ∑ r : Fin 1 ⊕ Fin d, C.gComp x j r * T r m i)
        - (∑ r : Fin 1 ⊕ Fin d, C.gComp x j r * T r m i
          + ∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r m j) = 0 := fun _ => by ring
  have hs : (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x k m *
        (∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r m j
          + ∑ r : Fin 1 ⊕ Fin d, C.gComp x j r * T r m i))
      - (∑ m : Fin 1 ⊕ Fin d, C.ginvComp x k m *
        (∑ r : Fin 1 ⊕ Fin d, C.gComp x j r * T r m i
          + ∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r m j)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun m _ => by rw [← mul_sub, h1 m, mul_zero]
  have hT' := hT k i j
  linarith

/-- Contracting the contorsion tensor against the metric lowers its first index:
`∑ m, K^m_{ki} g_{mq} = ½ (g_{qm} T^m_{ki} + g_{kr} T^r_{qi} + g_{ir} T^r_{qk})`. -/
private lemma sum_contorsion_mul_g {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hx : x ∈ C.domain) (T : AffineConnection d) (k i q : Fin 1 ⊕ Fin d) :
    (∑ m : Fin 1 ⊕ Fin d, contorsion C x T m k i * C.gComp x m q) =
      (1 / 2) * ((∑ m : Fin 1 ⊕ Fin d, C.gComp x q m * T m k i)
        + ((∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r q i)
          + (∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r q k))) := by
  have hsplit : (∑ m : Fin 1 ⊕ Fin d, contorsion C x T m k i * C.gComp x m q) =
      (1 / 2) * ((∑ m : Fin 1 ⊕ Fin d, T m k i * C.gComp x m q)
        + (∑ m : Fin 1 ⊕ Fin d,
          (∑ p : Fin 1 ⊕ Fin d, C.ginvComp x m p *
            (∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r p i
              + ∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r p k)) * C.gComp x m q)) := by
    have hterm : ∀ m : Fin 1 ⊕ Fin d,
        contorsion C x T m k i * C.gComp x m q =
          (1 / 2 : ℝ) * (T m k i * C.gComp x m q
            + (∑ p : Fin 1 ⊕ Fin d, C.ginvComp x m p *
              (∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r p i
                + ∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r p k)) * C.gComp x m q) := by
      intro m
      simp only [contorsion]
      ring
    rw [Finset.sum_congr rfl fun m _ => hterm m, ← Finset.mul_sum,
      Finset.sum_add_distrib]
  have hfirst : (∑ m : Fin 1 ⊕ Fin d, T m k i * C.gComp x m q) =
      ∑ m : Fin 1 ⊕ Fin d, C.gComp x q m * T m k i := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C.gComp_symm x m q]
    ring
  have hsecond : (∑ m : Fin 1 ⊕ Fin d,
      (∑ p : Fin 1 ⊕ Fin d, C.ginvComp x m p *
        (∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r p i
          + ∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r p k)) * C.gComp x m q) =
      (∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r q i)
        + (∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r q k) :=
    sum_ginv_apply C hx q (fun p =>
      ∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r p i
        + ∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r p k)
  rw [hsplit, hfirst, hsecond]

/-- Lowering the first index makes the contorsion tensor antisymmetric in its outer-index
contraction with the metric when `T` is antisymmetric in its lower indices:
`∑ m, K^m_{ki} g_{mj} + ∑ m, K^m_{kj} g_{im} = 0`. -/
lemma contorsion_antisymm_outer {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hx : x ∈ C.domain) (T : AffineConnection d)
    (hT : ∀ k i j, T k i j = -T k j i) (k i j : Fin 1 ⊕ Fin d) :
    (∑ m : Fin 1 ⊕ Fin d, contorsion C x T m k i * C.gComp x m j)
      + (∑ m : Fin 1 ⊕ Fin d, contorsion C x T m k j * C.gComp x i m) = 0 := by
  have h1 := sum_contorsion_mul_g C x hx T k i j
  have h2 : (∑ m : Fin 1 ⊕ Fin d, contorsion C x T m k j * C.gComp x i m) =
      (1 / 2) * ((∑ m : Fin 1 ⊕ Fin d, C.gComp x i m * T m k j)
        + ((∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r i j)
          + (∑ r : Fin 1 ⊕ Fin d, C.gComp x j r * T r i k))) := by
    rw [← sum_contorsion_mul_g C x hx T k j i]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C.gComp_symm x i m]
  rw [h1, h2]
  have ha : (∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r j i)
      + (∑ r : Fin 1 ⊕ Fin d, C.gComp x k r * T r i j) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => by rw [hT r j i]; ring
  have hb : (∑ m : Fin 1 ⊕ Fin d, C.gComp x j m * T m k i)
      + (∑ r : Fin 1 ⊕ Fin d, C.gComp x j r * T r i k) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => by rw [hT r k i]; ring
  have hc : (∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * T r j k)
      + (∑ m : Fin 1 ⊕ Fin d, C.gComp x i m * T m k j) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => by rw [hT r j k]; ring
  linarith

/-- Torsion of `leviCivitaOfDeriv C x dg + contorsion C x T` equals `T`. -/
lemma leviCivita_add_contorsion_torsion {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hdg : ∀ k i j, dg k i j = dg k j i) (T : AffineConnection d)
    (hT : ∀ k i j, T k i j = -T k j i) :
    torsion (fun k i j => leviCivitaOfDeriv C x dg k i j + contorsion C x T k i j) = T := by
  ext k i j
  have hsym := leviCivitaOfDeriv_symm C x dg hdg k i j
  have hct := congrFun (congrFun (congrFun (contorsion_torsion C x T hT) k) i) j
  simp only [torsion] at hct ⊢
  linarith

/-- Existence of a metric-compatible connection with any prescribed antisymmetric torsion `T`:
`Γ = leviCivitaOfDeriv + contorsion` on the regular domain. -/
lemma leviCivita_add_contorsion_compatible {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hx : x ∈ C.domain)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hdg : ∀ k i j, dg k i j = dg k j i) (T : AffineConnection d)
    (hT : ∀ k i j, T k i j = -T k j i) :
    MetricCompatible C x dg
      (fun k i j => leviCivitaOfDeriv C x dg k i j + contorsion C x T k i j) := by
  intro k i j
  have hlc := leviCivitaOfDeriv_compatible C x hx dg hdg k i j
  have hco := contorsion_antisymm_outer C x hx T hT k i j
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

/-- Compatibility relates a metric contraction of any connection to its torsion:
`2 ∑ m, g_{km} Γ^m_{ij}` equals the metric-derivative terms plus the three torsion contractions. -/
private lemma sum_g_mul_gamma_eq {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (Γ : AffineConnection d) (hmc : MetricCompatible C x dg Γ) (k i j : Fin 1 ⊕ Fin d) :
    2 * (∑ m : Fin 1 ⊕ Fin d, C.gComp x k m * Γ m i j)
      = (dg j k i + dg i k j - dg k i j)
        + (∑ m : Fin 1 ⊕ Fin d, C.gComp x k m * torsion Γ m i j)
        + (∑ m : Fin 1 ⊕ Fin d, C.gComp x i m * torsion Γ m k j)
        + (∑ m : Fin 1 ⊕ Fin d, C.gComp x j m * torsion Γ m k i) := by
  have h1 := hmc j k i
  have h2 := hmc i k j
  have h3 := hmc k i j
  have hsym : ∀ a b c : Fin 1 ⊕ Fin d,
      (∑ m : Fin 1 ⊕ Fin d, Γ m a b * C.gComp x m c) =
        ∑ m : Fin 1 ⊕ Fin d, C.gComp x c m * Γ m a b := by
    intro a b c
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C.gComp_symm x m c]
    ring
  have hcomm : ∀ a b c : Fin 1 ⊕ Fin d,
      (∑ m : Fin 1 ⊕ Fin d, Γ m a b * C.gComp x c m) =
        ∑ m : Fin 1 ⊕ Fin d, C.gComp x c m * Γ m a b := by
    intro a b c
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hsym j k i, hcomm j i k] at h1
  rw [hsym i k j, hcomm i j k] at h2
  rw [hsym k i j, hcomm k j i] at h3
  have ht : ∀ a b c : Fin 1 ⊕ Fin d,
      (∑ m : Fin 1 ⊕ Fin d, C.gComp x a m * torsion Γ m b c) =
        (∑ m : Fin 1 ⊕ Fin d, C.gComp x a m * Γ m b c)
          - (∑ m : Fin 1 ⊕ Fin d, C.gComp x a m * Γ m c b) := by
    intro a b c
    simp only [torsion, mul_sub, Finset.sum_sub_distrib]
  rw [ht k i j, ht i k j, ht j k i]
  linarith

/-- Uniqueness of a metric-compatible connection on the regular domain: every such connection `Γ`
equals `leviCivitaOfDeriv C x dg + contorsion C x (torsion Γ)`. -/
lemma connection_unique {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hx : x ∈ C.domain)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (Γ : AffineConnection d) (hmc : MetricCompatible C x dg Γ) :
    Γ = fun k i j => leviCivitaOfDeriv C x dg k i j + contorsion C x (torsion Γ) k i j := by
  ext p i j
  have hsum : (∑ k : Fin 1 ⊕ Fin d,
      C.ginvComp x p k * (2 * (∑ m : Fin 1 ⊕ Fin d, C.gComp x k m * Γ m i j))) =
      2 * Γ p i j := by
    have hmul : (∑ k : Fin 1 ⊕ Fin d,
        C.ginvComp x p k * (2 * (∑ m : Fin 1 ⊕ Fin d,
          C.gComp x k m * Γ m i j))) =
        2 * ∑ k : Fin 1 ⊕ Fin d,
          C.ginvComp x p k * (∑ m : Fin 1 ⊕ Fin d,
            C.gComp x k m * Γ m i j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, C.contract_ginvComp_gComp hx p (fun k => Γ k i j)]
  have hdiv := congrArg (fun z => (1 / 2 : ℝ) * z) hsum
  have hrhs : (∑ k : Fin 1 ⊕ Fin d,
      C.ginvComp x p k * (2 * (∑ m : Fin 1 ⊕ Fin d,
        C.gComp x k m * Γ m i j))) =
      ∑ k : Fin 1 ⊕ Fin d, C.ginvComp x p k *
        ((dg j k i + dg i k j - dg k i j)
          + (∑ m : Fin 1 ⊕ Fin d, C.gComp x k m * torsion Γ m i j)
          + (∑ m : Fin 1 ⊕ Fin d, C.gComp x i m * torsion Γ m k j)
          + (∑ m : Fin 1 ⊕ Fin d, C.gComp x j m * torsion Γ m k i)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_g_mul_gamma_eq C x dg Γ hmc k i j]
  rw [hrhs] at hdiv
  have hsplit : (∑ k : Fin 1 ⊕ Fin d, C.ginvComp x p k *
      ((dg j k i + dg i k j - dg k i j)
        + (∑ m : Fin 1 ⊕ Fin d, C.gComp x k m * torsion Γ m i j)
        + (∑ m : Fin 1 ⊕ Fin d, C.gComp x i m * torsion Γ m k j)
        + (∑ m : Fin 1 ⊕ Fin d, C.gComp x j m * torsion Γ m k i)))
      = (∑ k : Fin 1 ⊕ Fin d,
          C.ginvComp x p k * (dg j k i + dg i k j - dg k i j))
        + (∑ k : Fin 1 ⊕ Fin d,
          C.ginvComp x p k * (∑ m : Fin 1 ⊕ Fin d,
            C.gComp x k m * torsion Γ m i j))
        + (∑ k : Fin 1 ⊕ Fin d, C.ginvComp x p k *
          (∑ r : Fin 1 ⊕ Fin d, C.gComp x i r * torsion Γ r k j
            + ∑ r : Fin 1 ⊕ Fin d, C.gComp x j r * torsion Γ r k i)) := by
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [hsplit, C.contract_ginvComp_gComp hx p (fun k => torsion Γ k i j)] at hdiv
  simp only [leviCivitaOfDeriv, contorsion]
  linarith

/-- Uniqueness of metric-compatible connections packaged on `EinsteinCartanData`:
`D.conn = leviCivitaOfDeriv D.M D.x dg + contorsion D.M D.x D.torsion`. -/
lemma EinsteinCartanData.connection_unique {d : ℕ} (D : EinsteinCartanData d)
    (dg : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ)
    (hmc : D.MetricCompatible dg) :
    D.conn = fun k i j =>
      leviCivitaOfDeriv D.M D.x dg k i j + contorsion D.M D.x D.torsion k i j :=
  EinsteinCartan.connection_unique D.M D.x D.hx dg D.conn hmc

end EinsteinCartan

end Modified

end GeneralRelativity
