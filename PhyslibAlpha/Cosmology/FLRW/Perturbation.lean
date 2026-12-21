/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Cosmology.FLRW.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!

# Linear scalar perturbations of an FLRW background

Linear scalar metric perturbations of a comoving FLRW background, their gauge-invariant Bardeen
potentials, and the gauge-invariant scalar field equations.

## i. Overview

The linear perturbations of an FLRW background split, by their behaviour under
the spatial rotation group, into scalar, vector and tensor sectors.  This module
formalises the **scalar sector only**; vector and tensor perturbations, and the
mode equations that couple them, are out of scope.

It fixes the scalar sector of a metric perturbation on a comoving FLRW
background `S`, in the "supplied gradient" idiom used elsewhere in the
development: the two scalar potentials `phi`, `psi` and the supplied first and
second spatial-gradient data `B`, `E` are given as fields, so no spatial
derivative operator is needed.  The perturbed metric is the background metric
plus the scalar perturbation, and the module proves that the perturbation
vanishes for the zero data (background recovery) and that the perturbation is
symmetric whenever the second-gradient data `E` is symmetric.  The gauge
transformation and the Bardeen potentials are proved invariant, and the
anisotropic (ij-traceless) sector of the perturbed field equations is described
by its gauge-invariant source `bardeenPhi - bardeenPsi`, so the two Bardeen
potentials coincide when the anisotropic stress vanishes.  The energy (00),
momentum (0i) and pressure (ij-trace) field equations are then stated in the
gauge-invariant Bardeen form and proved invariant under the scalar gauge
transformation.

## ii. Key results

- `ScalarPerturbation` : the scalar-sector data `(phi, psi, B, E)`.
- `ScalarKinematics`, `ScalarGauge` : pointwise scalar metric data and a scalar
  gauge transformation.
- `perturbationMetric`, `perturbedMetric` : the scalar perturbation and the
  perturbed FLRW metric.
- `perturbationMetric_zero`, `perturbedMetric_zero` : background recovery.
- `perturbationMetric_symm` : symmetry from a symmetric `E`.
- `bardeenPhi`, `bardeenPsi` : the gauge-invariant Bardeen potentials.
- `bardeenPhi_invariant`, `bardeenPsi_invariant` : gauge invariance.
- `anisotropicSource`, `anisotropicSource_eq_bardeen` : the gauge-invariant
  anisotropic (ij-traceless) source `bardeenPhi - bardeenPsi`.
- `bardeenPhi_eq_bardeenPsi_of_no_anisotropic` : the Bardeen potentials
  coincide when the anisotropic stress vanishes.
- `anisotropicSource_gauge` : gauge invariance of the anisotropic source.
- `ScalarStress`, `BardeenData` : the gauge-invariant stress and Bardeen data.
- `energyEquation`, `momentumEquation`, `pressureEquation` : the perturbed
  field equations in Bardeen form.
- `PerturbedFieldEq` : the bundle of the three equations.
- `bardeenData_gauge`, `perturbedFieldEq_gauge` : gauge invariance of the
  Bardeen data and of the field equations.
- `bardeenEvolution` : the Bardeen evolution (master) equation, obtained from
  the energy and pressure equations in a perfect fluid with no anisotropic
  stress.

## iii. Table of contents

- A. The scalar-sector data
- B. The perturbed metric
- C. The gauge transformation and the Bardeen potentials
- D. The perturbed field equations: the anisotropic sector
- E. The perturbed field equations: the energy, momentum and pressure sectors

## iv. References

* V. F. Mukhanov, *Physical Foundations of Cosmology*, Cambridge University Press, 2005, Ch. 7
  (Sec. 7.1.2, pp. 292-295) (https://doi.org/10.1017/CBO9780511790553). [ref: Mukhanov2005]
* S. Weinberg, *Cosmology*, Oxford University Press, 2008, Ch. 5 (Sec. 5.3, pp. 235-245)
  (https://doi.org/10.1093/oso/9780198526827.001.0001). [ref: Weinberg2008]
-/

@[expose] public section

open GeneralRelativity

namespace Cosmology

namespace FLRW

open FLRWSpacetime

/-! ## A. The scalar-sector data -/

/-- The scalar-sector data of a linear metric perturbation on an FLRW
background: the two scalar potentials `phi`, `psi` and the supplied first and
second spatial-gradient fields `B`, `E`. -/
structure ScalarPerturbation where
  /-- The lapse perturbation potential. -/
  phi : SpaceTime 3 → ℝ
  /-- The curvature perturbation potential. -/
  psi : SpaceTime 3 → ℝ
  /-- The supplied first spatial gradient of the shift potential. -/
  B : SpaceTime 3 → (Fin 1 ⊕ Fin 3 → ℝ)
  /-- The supplied second spatial gradient of the scalar potential. -/
  E : SpaceTime 3 → (Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ)

/-- The zero scalar perturbation. -/
def ScalarPerturbation.zero : ScalarPerturbation where
  phi := 0
  psi := 0
  B := 0
  E := 0

/-- The scalar kinematics of a point: the background scale factor `a` and its
conformal-time derivative `a1`, the metric potentials `phi`, `psi`, `B`, `E1`,
`B1`, `E2`, and the supplied conformal-time derivatives and Laplacians of the
Bardeen potentials. -/
structure ScalarKinematics where
  /-- The background scale factor. -/
  a : ℝ
  /-- The conformal-time derivative of the scale factor. -/
  a1 : ℝ
  /-- The first scalar potential `phi`. -/
  phi : ℝ
  /-- The second scalar potential `psi`. -/
  psi : ℝ
  /-- The supplied first spatial gradient `B`. -/
  B : ℝ
  /-- The supplied first spatial gradient `E'`. -/
  E1 : ℝ
  /-- The supplied conformal-time derivative `B'`. -/
  B1 : ℝ
  /-- The supplied second spatial gradient `E''`. -/
  E2 : ℝ
  /-- The conformal-time derivative of `phi`. -/
  phi1 : ℝ
  /-- The conformal-time derivative of `psi`. -/
  psi1 : ℝ
  /-- The second conformal-time derivative of `psi`. -/
  psi2 : ℝ
  /-- The supplied Laplacian of `phi`. -/
  lapPhi : ℝ
  /-- The supplied Laplacian of `psi`. -/
  lapPsi : ℝ

/-! ## B. The perturbed metric -/

/-- The scalar metric perturbation `delta g` in comoving components, built from
the lapse potential `phi`, the curvature potential `psi`, and the supplied
gradient data `B`, `E`:
`delta g_00 = -2 a^2 phi`, `delta g_0i = a^2 B_i`,
`delta g_ij = a^2 (-2 psi delta_ij + 2 E_ij)`. -/
noncomputable def perturbationMetric (S : FLRWSpacetime) (P : ScalarPerturbation)
    (x : SpaceTime 3) : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl _, Sum.inl _ => -2 * (S.a (time x)) ^ 2 * P.phi x
    | Sum.inl _, Sum.inr b => (S.a (time x)) ^ 2 * P.B x (Sum.inr b)
    | Sum.inr a, Sum.inl _ => (S.a (time x)) ^ 2 * P.B x (Sum.inr a)
    | Sum.inr a, Sum.inr b =>
        (S.a (time x)) ^ 2 *
          (-2 * P.psi x * (if a = b then 1 else 0) + 2 * P.E x (Sum.inr a) (Sum.inr b))

/-- The perturbed FLRW metric components `g + delta g`. -/
noncomputable def perturbedMetric (S : FLRWSpacetime) (P : ScalarPerturbation)
    (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) : ℝ :=
  gComp S x i j + perturbationMetric S P x i j

/-- The scalar perturbation vanishes for the zero data. -/
lemma perturbationMetric_zero (S : FLRWSpacetime) (x : SpaceTime 3) :
    perturbationMetric S ScalarPerturbation.zero x = 0 := by
  funext i j
  cases i with
  | inl i0 => cases j with
    | inl j0 => simp [perturbationMetric, ScalarPerturbation.zero]
    | inr j1 => simp [perturbationMetric, ScalarPerturbation.zero]
  | inr i1 => cases j with
    | inl j0 => simp [perturbationMetric, ScalarPerturbation.zero]
    | inr j1 => simp [perturbationMetric, ScalarPerturbation.zero]

/-- The perturbed metric reduces to the background for the zero data. -/
lemma perturbedMetric_zero (S : FLRWSpacetime) (x : SpaceTime 3)
    (i j : Fin 1 ⊕ Fin 3) : perturbedMetric S ScalarPerturbation.zero x i j = gComp S x i j := by
  cases i with
  | inl i0 => cases j with
    | inl j0 => simp [perturbedMetric, perturbationMetric, ScalarPerturbation.zero]
    | inr j1 => simp [perturbedMetric, perturbationMetric, ScalarPerturbation.zero]
  | inr i1 => cases j with
    | inl j0 => simp [perturbedMetric, perturbationMetric, ScalarPerturbation.zero]
    | inr j1 => simp [perturbedMetric, perturbationMetric, ScalarPerturbation.zero]

/-- The scalar perturbation is symmetric whenever the second-gradient data `E`
is symmetric. -/
lemma perturbationMetric_symm (S : FLRWSpacetime) (P : ScalarPerturbation)
    (hE : ∀ x i j, P.E x i j = P.E x j i) (x : SpaceTime 3) (i j : Fin 1 ⊕ Fin 3) :
    perturbationMetric S P x i j = perturbationMetric S P x j i := by
  cases i with
  | inl i0 => cases j with
    | inl j0 => rfl
    | inr j1 => rfl
  | inr i1 => cases j with
    | inl j0 => rfl
    | inr j1 =>
      show (S.a (time x)) ^ 2 *
          (-2 * P.psi x * (if i1 = j1 then 1 else 0) +
            2 * P.E x (Sum.inr i1) (Sum.inr j1)) =
        (S.a (time x)) ^ 2 *
          (-2 * P.psi x * (if j1 = i1 then 1 else 0) +
            2 * P.E x (Sum.inr j1) (Sum.inr i1))
      rw [hE x (Sum.inr i1) (Sum.inr j1)]
      congr 1
      by_cases h : i1 = j1
      · simp [h]
      · simp [h, Ne.symm h]

/-! ## C. The gauge transformation and the Bardeen potentials -/

/-- The scalar gauge transformation data: the time shift `ξ⁰` and its
conformal-time derivative `ξ⁰'`, and the spatial displacement `ξ` with its first
and second conformal-time derivatives `ξ'` and `ξ''`. -/
structure ScalarGauge where
  /-- The time shift `ξ⁰`. -/
  xi0 : ℝ
  /-- The conformal-time derivative `ξ⁰'` of the time shift. -/
  xi0_1 : ℝ
  /-- The spatial displacement `ξ`. -/
  xi : ℝ
  /-- The conformal-time derivative `ξ'` of the spatial displacement. -/
  xi1 : ℝ
  /-- The second conformal-time derivative `ξ''` of the spatial displacement. -/
  xi2 : ℝ

/-- The gauge-transformed lapse potential `phi - ξ⁰' - (a'/a) ξ⁰`. -/
noncomputable def gaugePhi (K : ScalarKinematics) (G : ScalarGauge) : ℝ :=
  K.phi - G.xi0_1 - (K.a1 / K.a) * G.xi0

/-- The gauge-transformed curvature potential `psi + (a'/a) ξ⁰`. -/
noncomputable def gaugePsi (K : ScalarKinematics) (G : ScalarGauge) : ℝ :=
  K.psi + (K.a1 / K.a) * G.xi0

/-- The gauge-transformed shift gradient `B + ξ⁰ - ξ'`. -/
noncomputable def gaugeB (K : ScalarKinematics) (G : ScalarGauge) : ℝ :=
  K.B + G.xi0 - G.xi1

/-- The gauge-transformed second-gradient scalar `E - ξ`. -/
noncomputable def gaugeE (K : ScalarKinematics) (G : ScalarGauge) : ℝ :=
  K.E1 - G.xi

/-- The Bardeen lapse potential `Phi = phi + (a'/a)(B - E') + (B' - E'')`. -/
noncomputable def bardeenPhi (K : ScalarKinematics) : ℝ :=
  K.phi + (K.a1 / K.a) * (K.B - K.E1) + (K.B1 - K.E2)

/-- The Bardeen curvature potential `Psi = psi - (a'/a)(B - E')`. -/
noncomputable def bardeenPsi (K : ScalarKinematics) : ℝ :=
  K.psi - (K.a1 / K.a) * (K.B - K.E1)

/-- The gauge transform of a kinematics point: the metric potentials transform
as above, while the background and the supplied Bardeen derivative data are
inert. -/
noncomputable def gaugeKinematics (K : ScalarKinematics) (G : ScalarGauge) : ScalarKinematics
  where
  a := K.a
  a1 := K.a1
  phi := gaugePhi K G
  psi := gaugePsi K G
  B := gaugeB K G
  E1 := K.E1 - G.xi1
  B1 := K.B1 + G.xi0_1 - G.xi2
  E2 := K.E2 - G.xi2
  phi1 := K.phi1
  psi1 := K.psi1
  psi2 := K.psi2
  lapPhi := K.lapPhi
  lapPsi := K.lapPsi

/-- The Bardeen lapse potential is invariant under the scalar gauge
transformation. -/
lemma bardeenPhi_invariant (K : ScalarKinematics) (G : ScalarGauge) (ha : K.a ≠ 0) :
    bardeenPhi (gaugeKinematics K G) = bardeenPhi K := by
  simp only [bardeenPhi, gaugeKinematics, gaugePhi, gaugeB]
  field_simp
  ring

/-- The Bardeen curvature potential is invariant under the scalar gauge
transformation. -/
lemma bardeenPsi_invariant (K : ScalarKinematics) (G : ScalarGauge) (ha : K.a ≠ 0) :
    bardeenPsi (gaugeKinematics K G) = bardeenPsi K := by
  simp only [bardeenPsi, gaugeKinematics, gaugePsi, gaugeB]
  field_simp
  ring

/-! ## D. The perturbed field equations: the anisotropic sector -/

/-- The gauge-invariant anisotropic (ij-traceless) source of the perturbed
field equations, `bardeenPhi - bardeenPsi`, written out in the metric data:
`(phi - psi) + 2 (a'/a)(B - E') + (B' - E'')`. -/
noncomputable def anisotropicSource (K : ScalarKinematics) : ℝ :=
  (K.phi - K.psi) + 2 * (K.a1 / K.a) * (K.B - K.E1) + (K.B1 - K.E2)

/-- The anisotropic source is the difference of the Bardeen potentials. -/
lemma anisotropicSource_eq_bardeen (K : ScalarKinematics) :
    anisotropicSource K = bardeenPhi K - bardeenPsi K := by
  simp only [anisotropicSource, bardeenPhi, bardeenPsi]
  ring

/-- When the anisotropic stress vanishes, the two Bardeen potentials coincide:
the ij-traceless field equation forces `Phi = Psi`. -/
lemma bardeenPhi_eq_bardeenPsi_of_no_anisotropic (K : ScalarKinematics) (κ sigma : ℝ)
    (h : anisotropicSource K = κ * sigma) (hs : sigma = 0) :
    bardeenPhi K = bardeenPsi K := by
  rw [hs, mul_zero] at h
  rw [anisotropicSource_eq_bardeen K] at h
  exact sub_eq_zero.mp h

/-- The anisotropic source is invariant under the scalar gauge transformation,
so the anisotropic field equation is gauge-invariant. -/
lemma anisotropicSource_gauge (K : ScalarKinematics) (G : ScalarGauge) (ha : K.a ≠ 0) :
    anisotropicSource (gaugeKinematics K G) = anisotropicSource K := by
  calc
    anisotropicSource (gaugeKinematics K G) =
        bardeenPhi (gaugeKinematics K G) - bardeenPsi (gaugeKinematics K G) :=
      anisotropicSource_eq_bardeen _
    _ = bardeenPhi K - bardeenPsi K := by
      rw [bardeenPhi_invariant K G ha, bardeenPsi_invariant K G ha]
    _ = anisotropicSource K := (anisotropicSource_eq_bardeen K).symm

/-! ## E. The perturbed field equations: the energy, momentum and pressure sectors -/

/-- The scalar-sector stress data of the perturbed matter, in the
gauge-invariant (Newtonian) form: the density and pressure perturbations
`deltaRho`, `deltaP`, the velocity potential `v`, and the anisotropic stress
`Pi`. -/
structure ScalarStress where
  /-- The density perturbation. -/
  deltaRho : ℝ
  /-- The pressure perturbation. -/
  deltaP : ℝ
  /-- The velocity potential. -/
  v : ℝ
  /-- The anisotropic stress. -/
  Pi : ℝ

/-- The gauge-invariant Bardeen data: the two Bardeen potentials `Phi`, `Psi`
and their supplied conformal-time derivatives and Laplacians. -/
@[ext]
structure BardeenData where
  /-- The Bardeen lapse potential. -/
  Phi : ℝ
  /-- The Bardeen curvature potential. -/
  Psi : ℝ
  /-- The conformal-time derivative of `Phi`. -/
  Phi1 : ℝ
  /-- The conformal-time derivative of `Psi`. -/
  Psi1 : ℝ
  /-- The second conformal-time derivative of `Psi`. -/
  Psi2 : ℝ
  /-- The Laplacian of `Phi`. -/
  lapPhi : ℝ
  /-- The Laplacian of `Psi`. -/
  lapPsi : ℝ

/-- The energy (00) field equation in Bardeen form,
`3 H (Psi' + H Phi) - lap Psi = -kappa a^2 deltaRho`. -/
def energyEquation (a H : ℝ) (D : BardeenData) (T : ScalarStress) (κ : ℝ) : Prop :=
  3 * H * (D.Psi1 + H * D.Phi) - D.lapPsi = -κ * a ^ 2 * T.deltaRho

/-- The momentum (0i) field equation in Bardeen form,
`Psi' + H Phi = kappa a^2 (rho + p) v`. -/
def momentumEquation (a H ρ p : ℝ) (D : BardeenData) (T : ScalarStress) (κ : ℝ) : Prop :=
  D.Psi1 + H * D.Phi = κ * a ^ 2 * (ρ + p) * T.v

/-- The pressure (ij-trace) field equation in Bardeen form,
`Psi'' + H (Phi' + 2 Psi') + (2 H' + H^2) Phi + (1/3) lap (Phi - Psi) =
kappa a^2 deltaP`. -/
def pressureEquation (a H H1 : ℝ) (D : BardeenData) (T : ScalarStress) (κ : ℝ) : Prop :=
  D.Psi2 + H * (D.Phi1 + 2 * D.Psi1) + (2 * H1 + H ^ 2) * D.Phi
    + (1 / 3) * (D.lapPhi - D.lapPsi) = κ * a ^ 2 * T.deltaP

/-- The perturbed field equations: the energy, momentum and pressure equations
in Bardeen form, bundled. -/
structure PerturbedFieldEq (a H H1 ρ p κ : ℝ) (D : BardeenData) (T : ScalarStress) : Prop where
  /-- The energy (00) equation. -/
  energy : energyEquation a H D T κ
  /-- The momentum (0i) equation. -/
  momentum : momentumEquation a H ρ p D T κ
  /-- The pressure (ij-trace) equation. -/
  pressure : pressureEquation a H H1 D T κ

/-- The Bardeen data of a kinematics point. -/
noncomputable def bardeenData (K : ScalarKinematics) : BardeenData where
  Phi := bardeenPhi K
  Psi := bardeenPsi K
  Phi1 := K.phi1
  Psi1 := K.psi1
  Psi2 := K.psi2
  lapPhi := K.lapPhi
  lapPsi := K.lapPsi

/-- The Bardeen data is invariant under the scalar gauge transformation. -/
lemma bardeenData_gauge (K : ScalarKinematics) (G : ScalarGauge) (ha : K.a ≠ 0) :
    bardeenData (gaugeKinematics K G) = bardeenData K := by
  ext
  · simp only [bardeenData]
    exact bardeenPhi_invariant K G ha
  · simp only [bardeenData]
    exact bardeenPsi_invariant K G ha
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The perturbed field equations are invariant under the scalar gauge
transformation. -/
lemma perturbedFieldEq_gauge (K : ScalarKinematics) (T : ScalarStress) (H H1 ρ p κ : ℝ)
    (G : ScalarGauge) (ha : K.a ≠ 0) :
    PerturbedFieldEq K.a H H1 ρ p κ (bardeenData (gaugeKinematics K G)) T ↔
      PerturbedFieldEq K.a H H1 ρ p κ (bardeenData K) T := by
  rw [bardeenData_gauge K G ha]

/-- The Bardeen evolution (master) equation: in a perfect fluid with sound
speed squared `c_s` (`deltaP = c_s^2 deltaRho`) and no anisotropic stress (so
`Phi = Psi`), with `H` the conformal Hubble rate and `H'` its conformal-time
derivative, the energy and pressure equations combine to
`Psi'' + 3 H (1 + c_s^2) Psi' + (2 H' + (1 + 3 c_s^2) H^2) Phi - c_s^2 lap Phi = 0`. -/
lemma bardeenEvolution (a H H1 κ c_s : ℝ) (D : BardeenData) (T : ScalarStress)
    (hPhi : D.Phi = D.Psi) (hPhi1 : D.Phi1 = D.Psi1) (hLap : D.lapPhi = D.lapPsi)
    (hcs : T.deltaP = c_s ^ 2 * T.deltaRho)
    (hE : energyEquation a H D T κ) (hP : pressureEquation a H H1 D T κ) :
    D.Psi2 + 3 * H * (1 + c_s ^ 2) * D.Psi1
      + (2 * H1 + (1 + 3 * c_s ^ 2) * H ^ 2) * D.Phi - c_s ^ 2 * D.lapPhi = 0 := by
  have hE' : 3 * H * (D.Psi1 + H * D.Phi) - D.lapPsi = -κ * a ^ 2 * T.deltaRho := hE
  have hP' : D.Psi2 + H * (D.Phi1 + 2 * D.Psi1) + (2 * H1 + H ^ 2) * D.Phi
      + (1 / 3) * (D.lapPhi - D.lapPsi) = κ * a ^ 2 * T.deltaP := hP
  rw [hPhi] at hE'
  rw [hPhi, hPhi1, hLap] at hP'
  rw [hcs] at hP'
  rw [hPhi, hLap]
  nlinarith [hE', hP']

end FLRW

end Cosmology