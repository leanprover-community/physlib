/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Mathlib.Tactic.Ring
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.U1
public import Physlib.SpaceAndTime.Space.Module
public import PhyslibAlpha.LatticeQFT.WilsonLoop
public import PhyslibAlpha.Mathematics.GraphDivergence
/-!

# Open two-dimensional square lattice: discrete exterior calculus and U(1) plaquette loops

Sites, oriented links, elementary plaquettes, discrete exterior derivatives, summation by parts,
and U(1) plaquette Wilson loops on a finite open rectangular lattice.

## i. Overview

A finite open `(width + 1) × (height + 1)` square lattice `L : OpenSquareLattice` has sites
`L.Site`, oriented nearest-neighbor links `L.Link`, and oriented elementary plaquettes
`L.Plaquette`. Embedding the sites into Euclidean `Space 2` at lattice spacing `spacing` places
every nearest-neighbor pair at distance `|spacing|`.

We define the discrete site gradient `L.siteGradient` (`d₀`) and the oriented plaquette curl
`L.plaquetteCurl` (`d₁`). They form a cochain complex (`L.plaquetteCurl (L.siteGradient lam) = 0`),
and connectedness of the open grid implies that `L.siteGradient lam = 0` only for constant fields.
Pairing `L.siteGradient` against any link field satisfies discrete summation by parts via
`GraphDivergence.sum_link_mul_difference`.

Assigning a real link angle `α : L.Link → ℝ` defines U(1) link transporters `L.linkTransporter α`
in `GlobalGaugeGroup.U1.toSubgroup`. Under `L.siteGaugeTransformation ω`, link transporters
transform by `LatticeQFT.WilsonLoop.changeBasis`, corresponding to the additive shift
`α ↦ α + L.siteGradient ω`. For a general group `G`, changing site bases at the four corners of an
oriented plaquette conjugates its loop product (`plaquetteChangeBasis`). In the abelian group
`GlobalGaugeGroup.U1`, this implies that `L.plaquetteWilsonLoop α p` equals
`u1Exp (L.plaquetteCurl α p)` and is strictly gauge invariant.

## ii. Key results

- `OpenSquareLattice` : finite open `(width + 1) × (height + 1)` square lattice.
- `OpenSquareLattice.Site`, `OpenSquareLattice.Link`, `OpenSquareLattice.Plaquette` : sites,
  oriented links, and elementary plaquettes.
- `OpenSquareLattice.norm_sitePosition_linkTarget_sub_linkSource` : nearest-neighbor link
  displacement in `Space 2` has norm `|spacing|`.
- `OpenSquareLattice.siteGradient`, `OpenSquareLattice.plaquetteCurl`,
  `OpenSquareLattice.plaquetteCurl_siteGradient` : discrete exterior derivatives with `d₁ ∘ d₀ = 0`.
- `OpenSquareLattice.sum_mul_siteGradient_eq_sum_mul_linkDivergence` : summation by parts via
  `GraphDivergence.sum_link_mul_difference`.
- `OpenSquareLattice.plaquetteChangeBasis` : four-link plaquette conjugation under
  `LatticeQFT.WilsonLoop.changeBasis` for any group `G`.
- `OpenSquareLattice.linkTransporter_changeBasis`,
  `OpenSquareLattice.plaquetteWilsonLoop_eq_u1Exp_plaquetteCurl`,
  `OpenSquareLattice.plaquetteWilsonLoop_gauge_invariant` : U(1) link gauge covariance and
  plaquette Wilson-loop invariance.

## iii. Table of contents

- A. Sites, oriented links, plaquettes, and Euclidean embedding
- B. Discrete exterior derivatives and summation by parts
- C. U(1) link transporters, gauge transformations, and plaquette Wilson loops

## iv. References

* D. Tong, *Lectures on Gauge Theory*, Chapter 4 (Sections 4.1–4.2.2),
  https://davidtong.org/pdfs/teaching/gauge-theory/gauge4.pdf. [ref: tong_gauge_theory]
-/

@[expose] public section

namespace LatticeQFT

noncomputable section

open Complex Matrix
open scoped BigOperators

/-!

## A. Sites, oriented links, plaquettes, and Euclidean embedding

An `OpenSquareLattice` has `width + 1` columns and `height + 1` rows of sites, joined by
positively oriented horizontal and vertical nearest-neighbor links bounding `width * height`
elementary plaquettes.

-/

/-- A finite open `(width + 1) × (height + 1)` square lattice with `width` horizontal and
`height` vertical link intervals. -/
structure OpenSquareLattice where
  /-- Number of horizontal link intervals (the grid has `width + 1` columns of sites). -/
  width : ℕ
  /-- Number of vertical link intervals (the grid has `height + 1` rows of sites). -/
  height : ℕ

namespace OpenSquareLattice

variable (L : OpenSquareLattice)

/-- Sites of the open square lattice `L`, indexed by `(x, y)` in
`Fin (L.width + 1) × Fin (L.height + 1)`. -/
abbrev Site : Type := Fin (L.width + 1) × Fin (L.height + 1)

/-- The origin corner `(0, 0)` used as the reference base site for gauge fixing. -/
def baseSite : L.Site := (0, 0)

/-- Non-base sites of `L`, parametrizing gauge-fixed site fields vanishing at `L.baseSite`. -/
abbrev ReducedSite : Type := {s : L.Site // s ≠ L.baseSite}

/-- Oriented nearest-neighbor links of `L`. `Sum.inl (x, y)` is the horizontal link from `(x, y)`
to `(x + 1, y)`. `Sum.inr (x, y)` is the vertical link from `(x, y)` to `(x, y + 1)`. -/
abbrev Link : Type :=
  (Fin L.width × Fin (L.height + 1)) ⊕ (Fin (L.width + 1) × Fin L.height)

/-- Oriented elementary plaquettes (unit squares) of `L`. -/
abbrev Plaquette : Type := Fin L.width × Fin L.height

/-- Source site (tail) of an oriented link of `L`. -/
def linkSource : L.Link → L.Site
  | Sum.inl (x, y) => (x.castSucc, y)
  | Sum.inr (x, y) => (x, y.castSucc)

/-- Target site (head) of an oriented link of `L`. -/
def linkTarget : L.Link → L.Site
  | Sum.inl (x, y) => (x.succ, y)
  | Sum.inr (x, y) => (x, y.succ)

/-- Coordinate axis direction of an oriented link (`0` for horizontal, `1` for vertical). -/
def linkDirection : L.Link → Fin 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Position of a lattice site `(x, y)` in two-dimensional Euclidean `Space 2` at lattice spacing
`spacing`. -/
def sitePosition (spacing : ℝ) (s : L.Site) : Space 2 :=
  ⟨![spacing * (s.1.val : ℝ), spacing * (s.2.val : ℝ)]⟩

/-- The Euclidean displacement along any oriented link of `L` has length `|spacing|`. -/
lemma norm_sitePosition_linkTarget_sub_linkSource (spacing : ℝ) (ℓ : L.Link) :
    ‖L.sitePosition spacing (L.linkTarget ℓ) - L.sitePosition spacing (L.linkSource ℓ)‖ =
      |spacing| := by
  have hsq :
      ‖L.sitePosition spacing (L.linkTarget ℓ) - L.sitePosition spacing (L.linkSource ℓ)‖ ^ 2 =
        spacing ^ 2 := by
    rw [Space.norm_sq_eq, Fin.sum_univ_two]
    rcases ℓ with ⟨x, y⟩ | ⟨x, y⟩
    · simp only [sitePosition, linkTarget, linkSource, Space.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
        Nat.cast_one]
      ring
    · simp only [sitePosition, linkTarget, linkSource, Space.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
        Nat.cast_one]
      ring
  have hnorm := congrArg Real.sqrt hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using hnorm

/-- For positive lattice spacing `spacing`, every nearest-neighbor link has Euclidean length
`spacing`. -/
lemma norm_sitePosition_linkTarget_sub_linkSource_of_pos {spacing : ℝ} (hpos : 0 < spacing)
    (ℓ : L.Link) :
    ‖L.sitePosition spacing (L.linkTarget ℓ) - L.sitePosition spacing (L.linkSource ℓ)‖ =
      spacing := by
  rw [norm_sitePosition_linkTarget_sub_linkSource, abs_of_pos hpos]

/-- Extend a reduced site field `lam : L.ReducedSite → ℝ` to all sites by setting its value at
`L.baseSite` to `0`. -/
def extendZero : (L.ReducedSite → ℝ) →ₗ[ℝ] (L.Site → ℝ) where
  toFun lam s := if h : s = L.baseSite then 0 else lam ⟨s, h⟩
  map_add' lam₁ lam₂ := by
    ext s
    by_cases h : s = L.baseSite <;> simp [h]
  map_smul' c lam := by
    ext s
    by_cases h : s = L.baseSite <;> simp [h]

@[simp]
lemma extendZero_baseSite (lam : L.ReducedSite → ℝ) : L.extendZero lam L.baseSite = 0 := by
  simp [extendZero]

lemma extendZero_injective : Function.Injective L.extendZero := by
  intro lam₁ lam₂ h
  ext ⟨s, hs⟩
  have hval := congr_fun h s
  simpa [extendZero, hs] using hval

/-- Restrict a site field to `L.ReducedSite` by dropping its value at `L.baseSite`. -/
def restrictReduced : (L.Site → ℝ) →ₗ[ℝ] (L.ReducedSite → ℝ) where
  toFun ω s := ω s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma extendZero_restrictReduced {ω : L.Site → ℝ} (h0 : ω L.baseSite = 0) :
    L.extendZero (L.restrictReduced ω) = ω := by
  ext s
  by_cases h : s = L.baseSite
  · subst h
    simp [extendZero, h0]
  · simp [extendZero, restrictReduced, h]

/-!

## B. Discrete exterior derivatives and summation by parts

The site gradient `L.siteGradient` maps site fields to link fields by taking endpoint differences.
The plaquette curl `L.plaquetteCurl` maps link fields to plaquette fields by summing the four
oriented link angles counterclockwise around each elementary square.

-/

/-- Discrete site gradient `L.siteGradient lam ℓ = lam (L.linkTarget ℓ) - lam (L.linkSource ℓ)`. -/
def siteGradient : (L.Site → ℝ) →ₗ[ℝ] (L.Link → ℝ) where
  toFun lam ℓ := lam (L.linkTarget ℓ) - lam (L.linkSource ℓ)
  map_add' lam₁ lam₂ := by
    ext ℓ
    simp only [Pi.add_apply]
    ring
  map_smul' c lam := by
    ext ℓ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
lemma siteGradient_inl (lam : L.Site → ℝ) (x : Fin L.width) (y : Fin (L.height + 1)) :
    L.siteGradient lam (Sum.inl (x, y)) = lam (x.succ, y) - lam (x.castSucc, y) := rfl

@[simp]
lemma siteGradient_inr (lam : L.Site → ℝ) (x : Fin (L.width + 1)) (y : Fin L.height) :
    L.siteGradient lam (Sum.inr (x, y)) = lam (x, y.succ) - lam (x, y.castSucc) := rfl

/-- Connectedness of the open square lattice: a site field with vanishing `L.siteGradient` is
constant and equals its value at `L.baseSite`. -/
lemma eq_baseSite_of_siteGradient_eq_zero {lam : L.Site → ℝ} (h : L.siteGradient lam = 0) :
    ∀ s : L.Site, lam s = lam L.baseSite := by
  have hrow : ∀ x : Fin (L.width + 1), lam (x, 0) = lam (0, 0) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < L.width := Nat.lt_of_succ_lt_succ hk
      have hlink := congr_fun h (Sum.inl (⟨k, hk'⟩, (0 : Fin (L.height + 1))))
      simp only [siteGradient_inl, Pi.zero_apply, sub_eq_zero] at hlink
      have heq1 : (⟨k, hk'⟩ : Fin L.width).succ = ⟨k + 1, hk⟩ := rfl
      have heq2 : (⟨k, hk'⟩ : Fin L.width).castSucc = ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl
      rw [heq1, heq2] at hlink
      exact hlink.trans (ih (Nat.lt_of_succ_lt hk))
  intro ⟨x, ⟨j, hj⟩⟩
  induction j with
  | zero => exact hrow x
  | succ j ih =>
    have hj' : j < L.height := Nat.lt_of_succ_lt_succ hj
    have hlink := congr_fun h (Sum.inr (x, ⟨j, hj'⟩))
    simp only [siteGradient_inr, Pi.zero_apply, sub_eq_zero] at hlink
    have heq1 : (⟨j, hj'⟩ : Fin L.height).succ = ⟨j + 1, hj⟩ := rfl
    have heq2 : (⟨j, hj'⟩ : Fin L.height).castSucc = ⟨j, Nat.lt_of_succ_lt hj⟩ := rfl
    rw [heq1, heq2] at hlink
    exact hlink.trans (ih (Nat.lt_of_succ_lt hj))

/-- Gauge-fixed site gradient restricted to site fields vanishing at `L.baseSite`. -/
def reducedSiteGradient : (L.ReducedSite → ℝ) →ₗ[ℝ] (L.Link → ℝ) :=
  L.siteGradient.comp L.extendZero

/-- Fixing the potential to vanish at `L.baseSite` makes `L.reducedSiteGradient` injective. -/
lemma reducedSiteGradient_injective : Function.Injective L.reducedSiteGradient := by
  rw [injective_iff_map_eq_zero]
  intro lam h
  apply L.extendZero_injective
  ext s
  have hconst := L.eq_baseSite_of_siteGradient_eq_zero h s
  simpa [extendZero_baseSite] using hconst

/-- Oriented plaquette curl `L.plaquetteCurl`: counterclockwise sum of the four link angles around
plaquette `(x, y)`. -/
def plaquetteCurl : (L.Link → ℝ) →ₗ[ℝ] (L.Plaquette → ℝ) where
  toFun α p :=
    α (Sum.inl (p.1, p.2.castSucc)) + α (Sum.inr (p.1.succ, p.2)) -
      α (Sum.inl (p.1, p.2.succ)) - α (Sum.inr (p.1.castSucc, p.2))
  map_add' α₁ α₂ := by
    ext p
    simp only [Pi.add_apply]
    ring
  map_smul' c α := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
lemma plaquetteCurl_apply (α : L.Link → ℝ) (x : Fin L.width) (y : Fin L.height) :
    L.plaquetteCurl α (x, y) =
      α (Sum.inl (x, y.castSucc)) + α (Sum.inr (x.succ, y)) -
        α (Sum.inl (x, y.succ)) - α (Sum.inr (x.castSucc, y)) := rfl

/-- Exactness of the discrete cochain complex: `L.plaquetteCurl (L.siteGradient lam) = 0`. -/
@[simp]
lemma plaquetteCurl_siteGradient (lam : L.Site → ℝ) :
    L.plaquetteCurl (L.siteGradient lam) = 0 := by
  ext ⟨x, y⟩
  simp only [plaquetteCurl_apply, siteGradient_inl, siteGradient_inr, Pi.zero_apply]
  ring

/-- Operator form of exactness: `L.plaquetteCurl ∘ L.siteGradient = 0`. -/
lemma plaquetteCurl_comp_siteGradient : L.plaquetteCurl.comp L.siteGradient = 0 := by
  apply LinearMap.ext
  intro lam
  exact L.plaquetteCurl_siteGradient lam

/-- Discrete divergence of a link field at each site of `L`, given by
`GraphDivergence.discreteDivergence` with endpoints `L.linkSource` and `L.linkTarget`. -/
def linkDivergence (α : L.Link → ℝ) (s : L.Site) : ℝ :=
  GraphDivergence.discreteDivergence L.linkSource L.linkTarget α s

/-- Discrete summation by parts on the open square lattice: pairing a link field `α` with
`L.siteGradient lam` equals pairing `lam` with `L.linkDivergence α`. -/
lemma sum_mul_siteGradient_eq_sum_mul_linkDivergence (α : L.Link → ℝ) (lam : L.Site → ℝ) :
    (∑ ℓ : L.Link, α ℓ * L.siteGradient lam ℓ) =
      ∑ s : L.Site, lam s * L.linkDivergence α s :=
  GraphDivergence.sum_link_mul_difference L.linkSource L.linkTarget α lam

/-- Additivity of the discrete site divergence `L.linkDivergence` on link fields. -/
lemma linkDivergence_add (α β : L.Link → ℝ) (s : L.Site) :
    L.linkDivergence (α + β) s = L.linkDivergence α s + L.linkDivergence β s := by
  let δ : L.Site → ℝ := Pi.single s (1 : ℝ)
  have h1 := L.sum_mul_siteGradient_eq_sum_mul_linkDivergence (α + β) δ
  have h2 := L.sum_mul_siteGradient_eq_sum_mul_linkDivergence α δ
  have h3 := L.sum_mul_siteGradient_eq_sum_mul_linkDivergence β δ
  have hsum :
      (∑ ℓ : L.Link, (α + β) ℓ * L.siteGradient δ ℓ) =
        (∑ ℓ : L.Link, α ℓ * L.siteGradient δ ℓ) +
          ∑ ℓ : L.Link, β ℓ * L.siteGradient δ ℓ := by
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hsum] at h1
  simp [δ, Pi.single_apply] at h1 h2 h3
  linarith

/-!

## C. U(1) link transporters, gauge transformations, and plaquette Wilson loops

On a general gauge group `G`, transforming the four links of an oriented square plaquette by
`LatticeQFT.WilsonLoop.changeBasis` conjugates the plaquette loop at its base corner. Specializing
to `GlobalGaugeGroup.U1`, link transporters `L.linkTransporter α ℓ = u1Exp (α ℓ)` transform
additively in the angle (`α ↦ α + L.siteGradient ω`) and every plaquette Wilson loop equals
`u1Exp (L.plaquetteCurl α p)`.

-/

/-- For any gauge group `G`, transforming the four oriented links of a square plaquette by
`WilsonLoop.changeBasis` at its four corners `a, b, c, d` conjugates the plaquette loop
`uBottom * uRight * uTop⁻¹ * uLeft⁻¹` at the base corner `a`. -/
lemma plaquetteChangeBasis {G : Type*} [Group G] (a b c d uBottom uRight uTop uLeft : G) :
    WilsonLoop.changeBasis a uBottom b * WilsonLoop.changeBasis b uRight c *
        (WilsonLoop.changeBasis d uTop c)⁻¹ * (WilsonLoop.changeBasis a uLeft d)⁻¹ =
      a⁻¹ * (uBottom * uRight * uTop⁻¹ * uLeft⁻¹) * a := by
  simp only [WilsonLoop.changeBasis]
  group

/-- The U(1) group element `exp(i θ)` in `GlobalGaugeGroup.U1.toSubgroup` associated with a real
phase angle `θ`. -/
def u1Exp (θ : ℝ) : GlobalGaugeGroup.U1.toSubgroup :=
  GlobalGaugeGroup.U1.groupEquiv ⟨Complex.exp (I * (θ : ℂ)), by
    rw [Unitary.mem_iff]
    have hstar : star (Complex.exp (I * (θ : ℂ))) = Complex.exp (-(I * (θ : ℂ))) := by
      rw [RCLike.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [hstar, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, add_neg_cancel,
      Complex.exp_zero]
    exact ⟨rfl, rfl⟩⟩

@[simp]
lemma u1Exp_zero : u1Exp 0 = 1 := by
  rw [u1Exp, ← map_one GlobalGaugeGroup.U1.groupEquiv]
  congr 1
  apply Subtype.ext
  simp

lemma u1Exp_add (θ₁ θ₂ : ℝ) : u1Exp (θ₁ + θ₂) = u1Exp θ₁ * u1Exp θ₂ := by
  rw [u1Exp, u1Exp, u1Exp, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Submonoid.coe_mul, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma u1Exp_neg (θ : ℝ) : u1Exp (-θ) = (u1Exp θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← u1Exp_add, neg_add_cancel, u1Exp_zero]

lemma u1Exp_sub (θ₁ θ₂ : ℝ) : u1Exp (θ₁ - θ₂) = u1Exp θ₁ * (u1Exp θ₂)⁻¹ := by
  rw [sub_eq_add_neg, u1Exp_add, u1Exp_neg]

lemma u1Exp_mul_comm (θ₁ θ₂ : ℝ) : u1Exp θ₁ * u1Exp θ₂ = u1Exp θ₂ * u1Exp θ₁ := by
  rw [← u1Exp_add, add_comm, u1Exp_add]

/-- The U(1) link transporter `exp(i α ℓ)` on oriented link `ℓ`, valued in
`GlobalGaugeGroup.U1.toSubgroup`. -/
def linkTransporter (α : L.Link → ℝ) (ℓ : L.Link) : GlobalGaugeGroup.U1.toSubgroup :=
  u1Exp (α ℓ)

/-- The U(1) site gauge transformation `exp(i ω s)` at site `s`, valued in
`GlobalGaugeGroup.U1.toSubgroup`. -/
def siteGaugeTransformation (ω : L.Site → ℝ) (s : L.Site) : GlobalGaugeGroup.U1.toSubgroup :=
  u1Exp (ω s)

/-- Changing site bases by `L.siteGaugeTransformation ω` via `WilsonLoop.changeBasis` shifts the
real link angles by `+ L.siteGradient ω`. -/
lemma linkTransporter_changeBasis (α : L.Link → ℝ) (ω : L.Site → ℝ) (ℓ : L.Link) :
    WilsonLoop.changeBasis
        (L.siteGaugeTransformation ω (L.linkSource ℓ))
        (L.linkTransporter α ℓ)
        (L.siteGaugeTransformation ω (L.linkTarget ℓ)) =
      L.linkTransporter (α + L.siteGradient ω) ℓ := by
  simp only [WilsonLoop.changeBasis, siteGaugeTransformation, linkTransporter, Pi.add_apply,
    siteGradient, LinearMap.coe_mk, AddHom.coe_mk, ← u1Exp_neg, ← u1Exp_add]
  congr 1
  ring

/-- Changing site bases by `L.siteGaugeTransformation (-ω)` via `WilsonLoop.changeBasis` shifts the
real link angles by `- L.siteGradient ω`. -/
lemma linkTransporter_changeBasis_neg (α : L.Link → ℝ) (ω : L.Site → ℝ) (ℓ : L.Link) :
    WilsonLoop.changeBasis
        (L.siteGaugeTransformation (-ω) (L.linkSource ℓ))
        (L.linkTransporter α ℓ)
        (L.siteGaugeTransformation (-ω) (L.linkTarget ℓ)) =
      L.linkTransporter (α - L.siteGradient ω) ℓ := by
  rw [linkTransporter_changeBasis, map_neg, sub_eq_add_neg]

/-- The oriented U(1) plaquette Wilson loop `U_bottom * U_right * U_top⁻¹ * U_left⁻¹` around
elementary plaquette `p = (x, y)`. -/
def plaquetteWilsonLoop (α : L.Link → ℝ) (p : L.Plaquette) : GlobalGaugeGroup.U1.toSubgroup :=
  L.linkTransporter α (Sum.inl (p.1, p.2.castSucc)) *
    L.linkTransporter α (Sum.inr (p.1.succ, p.2)) *
    (L.linkTransporter α (Sum.inl (p.1, p.2.succ)))⁻¹ *
    (L.linkTransporter α (Sum.inr (p.1.castSucc, p.2)))⁻¹

/-- The U(1) plaquette Wilson loop equals `u1Exp` of the unwrapped plaquette flux
`L.plaquetteCurl α p`. -/
lemma plaquetteWilsonLoop_eq_u1Exp_plaquetteCurl (α : L.Link → ℝ) (p : L.Plaquette) :
    L.plaquetteWilsonLoop α p = u1Exp (L.plaquetteCurl α p) := by
  simp only [plaquetteWilsonLoop, linkTransporter, plaquetteCurl, LinearMap.coe_mk, AddHom.coe_mk,
    ← u1Exp_neg, ← u1Exp_add, sub_eq_add_neg]

/-- Every U(1) plaquette Wilson loop is strictly invariant under gauge shifts
`α ↦ α + L.siteGradient ω`. -/
lemma plaquetteWilsonLoop_gauge_invariant (α : L.Link → ℝ) (ω : L.Site → ℝ) (p : L.Plaquette) :
    L.plaquetteWilsonLoop (α + L.siteGradient ω) p = L.plaquetteWilsonLoop α p := by
  rw [plaquetteWilsonLoop_eq_u1Exp_plaquetteCurl, plaquetteWilsonLoop_eq_u1Exp_plaquetteCurl,
    map_add, plaquetteCurl_siteGradient, add_zero]

/-- Changing site bases at all four corners of plaquette `p` via `WilsonLoop.changeBasis` leaves
the U(1) plaquette Wilson loop invariant. -/
lemma plaquetteWilsonLoop_changeBasis (α : L.Link → ℝ) (ω : L.Site → ℝ) (p : L.Plaquette) :
    WilsonLoop.changeBasis
        (L.siteGaugeTransformation ω (p.1.castSucc, p.2.castSucc))
        (L.linkTransporter α (Sum.inl (p.1, p.2.castSucc)))
        (L.siteGaugeTransformation ω (p.1.succ, p.2.castSucc)) *
      WilsonLoop.changeBasis
        (L.siteGaugeTransformation ω (p.1.succ, p.2.castSucc))
        (L.linkTransporter α (Sum.inr (p.1.succ, p.2)))
        (L.siteGaugeTransformation ω (p.1.succ, p.2.succ)) *
      (WilsonLoop.changeBasis
        (L.siteGaugeTransformation ω (p.1.castSucc, p.2.succ))
        (L.linkTransporter α (Sum.inl (p.1, p.2.succ)))
        (L.siteGaugeTransformation ω (p.1.succ, p.2.succ)))⁻¹ *
      (WilsonLoop.changeBasis
        (L.siteGaugeTransformation ω (p.1.castSucc, p.2.castSucc))
        (L.linkTransporter α (Sum.inr (p.1.castSucc, p.2)))
        (L.siteGaugeTransformation ω (p.1.castSucc, p.2.succ)))⁻¹ =
      L.plaquetteWilsonLoop α p := by
  rw [plaquetteChangeBasis, ← plaquetteWilsonLoop, plaquetteWilsonLoop_eq_u1Exp_plaquetteCurl,
    siteGaugeTransformation, ← u1Exp_neg, ← u1Exp_add, ← u1Exp_add]
  congr 1
  ring

end OpenSquareLattice

end

end LatticeQFT
