/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
import Mathlib.Tactic.Ring

/-!

# Einstein–Cartan connections and torsion

Affine connections, Einstein–Cartan data, and the torsion tensor.

## i. Overview

An affine connection `Γ^k_{ij}` carries torsion `T^k_{ij} = Γ^k_{ij} - Γ^k_{ji}`. This module
defines connections on the `(1 + d)`-dimensional Lorentz index set `Fin 1 ⊕ Fin d`,
Einstein–Cartan data pairing a `CoordinateMetric d` at a `SpaceTime d` point with a torsionful
connection, the torsion tensor, and its basic antisymmetry and vanishing properties.

## ii. Key results

- `AffineConnection`, `EinsteinCartanData` : affine connections on the spacetime index set and
  Einstein–Cartan data built from `CoordinateMetric` and `SpaceTime`.
- `torsion`, `EinsteinCartanData.torsion` : torsion of a connection.
- `torsion_antisymm`, `torsion_diag`, `torsion_eq_zero_of_symm` : torsion API.

## iii. Table of contents

- A. Affine connections and torsion tensor

## iv. References

* Élie Cartan, *Sur une généralisation de la notion de courbure de Riemann et les espaces à
  torsion*, *Comptes Rendus de l'Académie des Sciences (Paris)* 174, pp. 593-595 (1922)
  (https://gallica.bnf.fr/ark:/12148/bpt6k3127j/f593.item). [ref: Cartan1922]
* T. W. B. Kibble, *Lorentz Invariance and the Gravitational Field*, *Journal of Mathematical
  Physics* 2, pp. 212-221 (1961), Sec. 2-4 (https://doi.org/10.1063/1.1703702). [ref: Kibble1961]
* D. W. Sciama, *The Physical Structure of General Relativity*, *Reviews of Modern Physics* 36,
  pp. 463-469 (1964), Sec. 2 (https://doi.org/10.1103/RevModPhys.36.463). [ref: Sciama1964]
* I. L. Shapiro, *Physical Aspects of the Space-Time Torsion*, *Physics Reports* 357, pp. 113-213
  (2002), Sec. 2 (https://arxiv.org/pdf/hep-th/0103093#page=4). [ref: Shapiro2002torsion]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace EinsteinCartan

open CoordinateMetric

/-!

## A. Affine connections and torsion tensor

-/

/-- General `(1,2)` affine connection coefficients `Γ^k_{ij}` on the `(1 + d)`-dimensional
Lorentz index set `Fin 1 ⊕ Fin d`. -/
abbrev AffineConnection (d : ℕ) : Type :=
  Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ

/-- Riemann–Cartan spacetime data pairing a `CoordinateMetric d` at a base point `SpaceTime d`
with a (generally torsionful) affine connection. -/
structure EinsteinCartanData (d : ℕ) where
  /-- Nondegenerate spacetime metric on its coordinate chart. -/
  M : CoordinateMetric d
  /-- Base spacetime point at which component formulas are evaluated. -/
  x : SpaceTime d
  /-- Membership of the base point in the metric chart domain. -/
  hx : x ∈ M.domain
  /-- General `(1,2)` affine connection coefficients `Γ^k_{ij}`. -/
  conn : AffineConnection d

/-- Cartan torsion tensor `T^k_{ij} = Γ^k_{ij} - Γ^k_{ji}`. -/
def torsion {d : ℕ} (Γ : AffineConnection d) : AffineConnection d :=
  fun k i j => Γ k i j - Γ k j i

/-- Torsion tensor of the affine connection carried by an `EinsteinCartanData`. -/
def EinsteinCartanData.torsion {d : ℕ} (D : EinsteinCartanData d) : AffineConnection d :=
  EinsteinCartan.torsion D.conn

/-- Antisymmetry of torsion in its lower two indices: `T^k_{ij} = -T^k_{ji}`. -/
lemma torsion_antisymm {d : ℕ} (Γ : AffineConnection d)
    (k i j : Fin 1 ⊕ Fin d) : torsion Γ k i j = -torsion Γ k j i := by
  simp only [torsion]
  ring

/-- Vanishing diagonal components of torsion: `T^k_{ii} = 0`. -/
lemma torsion_diag {d : ℕ} (Γ : AffineConnection d) (k i : Fin 1 ⊕ Fin d) :
    torsion Γ k i i = 0 := by
  simp [torsion]

/-- Antisymmetry of the torsion of an `EinsteinCartanData` in its lower two indices. -/
lemma EinsteinCartanData.torsion_antisymm {d : ℕ} (D : EinsteinCartanData d)
    (k i j : Fin 1 ⊕ Fin d) :
    D.torsion k i j = -D.torsion k j i :=
  GeneralRelativity.Modified.EinsteinCartan.torsion_antisymm D.conn k i j

/-- Diagonal components of the torsion of an `EinsteinCartanData` vanish. -/
lemma EinsteinCartanData.torsion_diag {d : ℕ} (D : EinsteinCartanData d)
    (k i : Fin 1 ⊕ Fin d) : D.torsion k i i = 0 :=
  GeneralRelativity.Modified.EinsteinCartan.torsion_diag D.conn k i

/-- Any symmetric connection (such as Levi-Civita) has zero torsion. -/
lemma torsion_eq_zero_of_symm {d : ℕ} (Γ : AffineConnection d)
    (hs : ∀ k i j, Γ k i j = Γ k j i) : torsion Γ = 0 := by
  ext k i j
  simp [torsion, hs k i j]

/-- Adding a symmetric `(1,2)` tensor leaves torsion unchanged. -/
lemma torsion_add_symm {d : ℕ} (Γ S : AffineConnection d)
    (hs : ∀ k i j, S k i j = S k j i) :
    torsion (fun k i j => Γ k i j + S k i j) = torsion Γ := by
  ext k i j
  simp only [torsion, hs k i j]
  ring

end EinsteinCartan

end Modified

end GeneralRelativity
