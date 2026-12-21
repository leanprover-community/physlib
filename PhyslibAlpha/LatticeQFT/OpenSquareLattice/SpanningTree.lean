/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Mathlib.Tactic.Linarith
public import PhyslibAlpha.LatticeQFT.OpenSquareLattice.Basic
/-!

# Comb spanning tree and maximal-tree gauge fixing on an open square lattice

Explicit comb spanning tree, tree/co-tree link bijection, maximal-tree gauge fixing, discrete
Poincaré lemma, and trivialization of U(1) tree link transporters on an open square lattice.

## i. Overview

On a finite open `(width + 1) × (height + 1)` square lattice `L : OpenSquareLattice`, the comb
spanning tree rooted at `L.baseSite = (0, 0)` consists of all bottom-row horizontal links and all
vertical links (`L.isTreeLink`). The remaining horizontal links on rows `1, …, height` are the
co-tree seam links, which are in bijection with the elementary plaquettes `L.Plaquette`. This
gives an explicit bijection `L.treeSplitEquiv : L.ReducedSite ⊕ L.Plaquette ≃ L.Link` proving
`|V| - 1 + |P| = |E|`.

For any real link configuration `α : L.Link → ℝ`, `L.treePhase α` sums the link angles along the
unique comb-tree path from `L.baseSite` to each site. Subtracting `L.siteGradient (L.treePhase α)`
sets every tree link to `0` and replaces every co-tree link by the negative column sum of
enclosed plaquette fluxes `L.cutLinkOfFlux (L.plaquetteCurl α)`. This simultaneously establishes:

1. Surjectivity of `L.plaquetteCurl` (`L.plaquetteCurl (L.cutLinkOfFlux f) = f`).
2. Trivial first cohomology on the open grid: every curl-free link field is an exact gradient
   (`L.plaquetteCurl α = 0 → α = L.siteGradient (L.treePhase α)`).
3. Maximal-tree gauge fixing for U(1) link transporters via `LatticeQFT.WilsonLoop.changeBasis`:
   every tree link transporter becomes `1`, generalizing `LatticeQFT.WilsonLoop.finiteOpenChain`
   from one-dimensional chains to two-dimensional open grids while leaving all plaquette Wilson
   loops invariant.

## ii. Key results

- `OpenSquareLattice.isTreeLink`, `OpenSquareLattice.treeSplitEquiv` : comb spanning tree and
  explicit bijection `L.ReducedSite ⊕ L.Plaquette ≃ L.Link`.
- `OpenSquareLattice.treePhase` : path sum of link angles along the comb spanning tree from
  `L.baseSite`.
- `OpenSquareLattice.cutLinkOfFlux`, `OpenSquareLattice.plaquetteCurl_cutLinkOfFlux` : canonical
  flux-determined co-tree configuration and exact right inverse to `L.plaquetteCurl`.
- `OpenSquareLattice.sub_siteGradient_treePhase_eq_cutLinkOfFlux` : exact spanning-tree gauge
  fixing `α - L.siteGradient (L.treePhase α) = L.cutLinkOfFlux (L.plaquetteCurl α)`.
- `OpenSquareLattice.eq_siteGradient_treePhase_of_plaquetteCurl_eq_zero` : trivial first
  cohomology (`ker d₁ = im d₀`) on the open square lattice.
- `OpenSquareLattice.treePhase_reducedSiteGradient` : recovery of gauge-fixed site potentials
  along the comb tree (`L.treePhase (L.reducedSiteGradient lam) = L.extendZero lam`).
- `OpenSquareLattice.linkTransporter_changeBasis_treePhase_eq_one_of_isTreeLink` : trivialization
  of all tree link transporters to `1` under `LatticeQFT.WilsonLoop.changeBasis`.

## iii. Table of contents

- A. The comb spanning tree and tree/co-tree link bijection
- B. Spanning-tree phase and maximal-tree gauge fixing
- C. Trivialization of U(1) tree link transporters

## iv. References

* N. E. Ligterink, N. R. Walet, and R. F. Bishop, *Towards a Many-Body Treatment of Hamiltonian
  Lattice SU(N) Gauge Theory*, Ann. Phys. 284 (2000), 215–262,
  https://arxiv.org/pdf/hep-lat/0001028. [ref: ligterink_walet_bishop_2000]
-/

@[expose] public section

namespace LatticeQFT.OpenSquareLattice

noncomputable section

open scoped BigOperators

variable (L : OpenSquareLattice)

/-!

## A. The comb spanning tree and tree/co-tree link bijection

The comb spanning tree rooted at `L.baseSite = (0, 0)` contains every bottom-row horizontal link
`Sum.inl (x, 0)` and every vertical link `Sum.inr (x, y)`.

-/

/-- Predicate characterizing links belonging to the comb spanning tree rooted at `L.baseSite`:
all bottom-row horizontal links and all vertical links. -/
def isTreeLink : L.Link → Prop
  | Sum.inl (_, y) => y = 0
  | Sum.inr _ => True

lemma isTreeLink_bottom (x : Fin L.width) : L.isTreeLink (Sum.inl (x, 0)) := rfl

lemma isTreeLink_vertical (x : Fin (L.width + 1)) (y : Fin L.height) :
    L.isTreeLink (Sum.inr (x, y)) := trivial

lemma not_isTreeLink_cotree (x : Fin L.width) (y : Fin L.height) :
    ¬ L.isTreeLink (Sum.inl (x, y.succ)) :=
  Fin.succ_ne_zero y

/-- Canonical bijection splitting `L.Link` into comb-tree links (indexed by `L.ReducedSite`) and
co-tree horizontal seam links (indexed by `L.Plaquette`). -/
def treeSplitEquiv : L.ReducedSite ⊕ L.Plaquette ≃ L.Link where
  toFun
    | Sum.inl ⟨(x, y), hne⟩ =>
        if hy : y = 0 then
          have hx : x ≠ 0 := fun hx0 => hne (Prod.ext hx0 hy)
          Sum.inl (x.pred hx, 0)
        else
          Sum.inr (x, y.pred hy)
    | Sum.inr (x, y) => Sum.inl (x, y.succ)
  invFun
    | Sum.inl (x, y) =>
        if hy : y = 0 then
          Sum.inl ⟨(x.succ, 0), fun h => Fin.succ_ne_zero x (congrArg Prod.fst h)⟩
        else
          Sum.inr (x, y.pred hy)
    | Sum.inr (x, y) =>
        Sum.inl ⟨(x, y.succ), fun h => Fin.succ_ne_zero y (congrArg Prod.snd h)⟩
  left_inv z := by
    rcases z with ⟨⟨x, y⟩, hne⟩ | ⟨x, y⟩
    · by_cases hy : y = 0
      · subst hy
        simp [Fin.succ_pred]
      · simp [hy, Fin.succ_pred]
    · simp [Fin.succ_ne_zero]
  right_inv ℓ := by
    rcases ℓ with ⟨x, y⟩ | ⟨x, y⟩
    · by_cases hy : y = 0
      · subst hy
        simp
      · simp [hy, Fin.succ_pred]
    · simp

/-- Link count identity on the open square lattice: `|ReducedSite| + |Plaquette| = |Link|`. -/
lemma card_reducedSite_add_card_plaquette :
    Fintype.card L.ReducedSite + Fintype.card L.Plaquette = Fintype.card L.Link := by
  simpa only [Fintype.card_sum] using Fintype.card_congr L.treeSplitEquiv

/-!

## B. Spanning-tree phase and maximal-tree gauge fixing

Summing link angles along the unique comb-tree path from `L.baseSite = (0, 0)` to each site defines
`L.treePhase α`. Subtracting its gradient removes every tree link angle and expresses every
co-tree seam link as a column sum of enclosed plaquette fluxes.

-/

/-- Sum of link angles along the comb spanning-tree path from `L.baseSite = (0, 0)` to `(x, y)`:
move right along row `0` from `(0, 0)` to `(x, 0)`, then up along column `x` to `(x, y)`. -/
def treePhase : (L.Link → ℝ) →ₗ[ℝ] (L.Site → ℝ) where
  toFun α s :=
    (∑ x' ∈ Finset.univ.filter (fun x' : Fin L.width => x'.val < s.1.val),
        α (Sum.inl (x', 0))) +
      (∑ y' ∈ Finset.univ.filter (fun y' : Fin L.height => y'.val < s.2.val),
        α (Sum.inr (s.1, y')))
  map_add' α₁ α₂ := by
    ext s
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c α := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

@[simp]
lemma treePhase_baseSite (α : L.Link → ℝ) : L.treePhase α L.baseSite = 0 := by
  simp [treePhase, baseSite]

/-- Along every bottom-row horizontal tree link, `L.siteGradient (L.treePhase α)` equals `α`. -/
lemma siteGradient_treePhase_bottom (α : L.Link → ℝ) (x : Fin L.width) :
    L.siteGradient (L.treePhase α) (Sum.inl (x, 0)) = α (Sum.inl (x, 0)) := by
  simp only [siteGradient_inl, treePhase, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero,
    Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
  have hsub :
      Finset.univ.filter (fun x' : Fin L.width => x'.val < x.succ.val) =
        insert x (Finset.univ.filter (fun x' : Fin L.width => x'.val < x.castSucc.val)) := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]
    tauto
  have hnotmem : x ∉ Finset.univ.filter (fun x' : Fin L.width => x'.val < x.castSucc.val) := by
    simp
  rw [hsub, Finset.sum_insert hnotmem]
  ring

/-- Along every vertical tree link, `L.siteGradient (L.treePhase α)` equals `α`. -/
lemma siteGradient_treePhase_vertical (α : L.Link → ℝ) (x : Fin (L.width + 1))
    (y : Fin L.height) :
    L.siteGradient (L.treePhase α) (Sum.inr (x, y)) = α (Sum.inr (x, y)) := by
  simp only [siteGradient_inr, treePhase, LinearMap.coe_mk, AddHom.coe_mk]
  have hsub :
      Finset.univ.filter (fun y' : Fin L.height => y'.val < y.succ.val) =
        insert y (Finset.univ.filter (fun y' : Fin L.height => y'.val < y.castSucc.val)) := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]
    tauto
  have hnotmem : y ∉ Finset.univ.filter (fun y' : Fin L.height => y'.val < y.castSucc.val) := by
    simp
  rw [hsub, Finset.sum_insert hnotmem]
  ring

/-- Along every comb-tree link, `L.siteGradient (L.treePhase α)` reproduces `α`. -/
lemma siteGradient_treePhase_of_isTreeLink (α : L.Link → ℝ) {ℓ : L.Link} (hℓ : L.isTreeLink ℓ) :
    L.siteGradient (L.treePhase α) ℓ = α ℓ := by
  rcases ℓ with ⟨x, y⟩ | ⟨x, y⟩
  · have hy : y = 0 := hℓ
    subst hy
    exact L.siteGradient_treePhase_bottom α x
  · exact L.siteGradient_treePhase_vertical α x y

/-- Canonical co-tree link configuration determined purely by plaquette fluxes `f`. It vanishes on
every comb-tree link and equals `- ∑_{y' ≤ y} f (x, y')` on co-tree link `Sum.inl (x, y.succ)`. -/
def cutLinkOfFlux : (L.Plaquette → ℝ) →ₗ[ℝ] (L.Link → ℝ) where
  toFun f
    | Sum.inl (x, y) =>
        Fin.cases 0
          (fun y₀ =>
            -(∑ y' ∈ Finset.univ.filter (fun y' : Fin L.height => y' ≤ y₀), f (x, y'))) y
    | Sum.inr _ => 0
  map_add' f₁ f₂ := by
    ext ℓ
    rcases ℓ with ⟨x, y⟩ | ⟨x, y⟩
    · refine Fin.cases ?_ ?_ y
      · simp
      · intro y₀
        simp only [Pi.add_apply, Fin.cases_succ, Finset.sum_add_distrib]
        ring
    · simp
  map_smul' c f := by
    ext ℓ
    rcases ℓ with ⟨x, y⟩ | ⟨x, y⟩
    · refine Fin.cases ?_ ?_ y
      · simp
      · intro y₀
        simp [Finset.mul_sum]
    · simp

@[simp]
lemma cutLinkOfFlux_bottom (f : L.Plaquette → ℝ) (x : Fin L.width) :
    L.cutLinkOfFlux f (Sum.inl (x, 0)) = 0 := rfl

@[simp]
lemma cutLinkOfFlux_vertical (f : L.Plaquette → ℝ) (x : Fin (L.width + 1)) (y : Fin L.height) :
    L.cutLinkOfFlux f (Sum.inr (x, y)) = 0 := rfl

@[simp]
lemma cutLinkOfFlux_cotree (f : L.Plaquette → ℝ) (x : Fin L.width) (y : Fin L.height) :
    L.cutLinkOfFlux f (Sum.inl (x, y.succ)) =
      -(∑ y' ∈ Finset.univ.filter (fun y' : Fin L.height => y' ≤ y), f (x, y')) := by
  simp [cutLinkOfFlux]

/-- The flux-determined configuration `L.cutLinkOfFlux f` vanishes on every comb-tree link. -/
lemma cutLinkOfFlux_of_isTreeLink (f : L.Plaquette → ℝ) {ℓ : L.Link} (hℓ : L.isTreeLink ℓ) :
    L.cutLinkOfFlux f ℓ = 0 := by
  rcases ℓ with ⟨x, y⟩ | ⟨x, y⟩
  · have hy : y = 0 := hℓ
    subst hy
    exact L.cutLinkOfFlux_bottom f x
  · exact L.cutLinkOfFlux_vertical f x y

/-- `L.cutLinkOfFlux` is an exact right inverse to `L.plaquetteCurl`:
`L.plaquetteCurl (L.cutLinkOfFlux f) = f`. -/
@[simp]
lemma plaquetteCurl_cutLinkOfFlux (f : L.Plaquette → ℝ) :
    L.plaquetteCurl (L.cutLinkOfFlux f) = f := by
  ext ⟨x, ⟨k, hk⟩⟩
  simp only [plaquetteCurl_apply, cutLinkOfFlux_vertical, cutLinkOfFlux_cotree, add_zero, sub_zero]
  cases k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin L.height).castSucc = (0 : Fin (L.height + 1)) := rfl
    rw [h0, cutLinkOfFlux_bottom]
    have hf : Finset.univ.filter (fun y' : Fin L.height => y' ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
      ext ⟨m, hm⟩
      simp [Fin.le_iff_val_le_val, Fin.ext_iff]
    rw [hf, Finset.sum_singleton]
    ring
  | succ k =>
    have hk' : k < L.height := Nat.lt_of_succ_lt hk
    have hcs : (⟨k + 1, hk⟩ : Fin L.height).castSucc = (⟨k, hk'⟩ : Fin L.height).succ := rfl
    rw [hcs, cutLinkOfFlux_cotree]
    have hsub :
        Finset.univ.filter (fun y' : Fin L.height => y' ≤ ⟨k + 1, hk⟩) =
          insert ⟨k + 1, hk⟩
            (Finset.univ.filter (fun y' : Fin L.height => y' ≤ ⟨k, hk'⟩)) := by
      ext ⟨m, hm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff, Nat.le_succ_iff_eq_or_le]
    have hnotmem : (⟨k + 1, hk⟩ : Fin L.height) ∉
        Finset.univ.filter (fun y' : Fin L.height => y' ≤ ⟨k, hk'⟩) := by
      simp [Fin.le_iff_val_le_val]
    rw [hsub, Finset.sum_insert hnotmem]
    ring

/-- The plaquette curl `L.plaquetteCurl` is surjective on an open square lattice. -/
lemma plaquetteCurl_surjective : Function.Surjective L.plaquetteCurl :=
  fun f => ⟨L.cutLinkOfFlux f, L.plaquetteCurl_cutLinkOfFlux f⟩

/-- Exact maximal-tree gauge fixing on the open square lattice: subtracting
`L.siteGradient (L.treePhase α)` sets every tree link to `0` and leaves
`L.cutLinkOfFlux (L.plaquetteCurl α)` on the co-tree links. -/
lemma sub_siteGradient_treePhase_eq_cutLinkOfFlux (α : L.Link → ℝ) :
    α - L.siteGradient (L.treePhase α) = L.cutLinkOfFlux (L.plaquetteCurl α) := by
  set β : L.Link → ℝ := α - L.siteGradient (L.treePhase α)
  have hβ_bot : ∀ x : Fin L.width, β (Sum.inl (x, 0)) = 0 := by
    intro x
    simp only [β, Pi.sub_apply, siteGradient_treePhase_bottom, sub_self]
  have hβ_vert : ∀ (x : Fin (L.width + 1)) (y : Fin L.height), β (Sum.inr (x, y)) = 0 := by
    intro x y
    simp only [β, Pi.sub_apply, siteGradient_treePhase_vertical, sub_self]
  have hd1β : L.plaquetteCurl β = L.plaquetteCurl α := by
    simp [β, map_sub, plaquetteCurl_siteGradient]
  have hcotree : ∀ (x : Fin L.width) (y : Fin L.height),
      β (Sum.inl (x, y.succ)) = L.cutLinkOfFlux (L.plaquetteCurl α) (Sum.inl (x, y.succ)) := by
    intro x ⟨k, hk⟩
    induction k with
    | zero =>
      have hpl := congr_fun hd1β (x, ⟨0, hk⟩)
      rw [plaquetteCurl_apply, hβ_vert, hβ_vert, add_zero, sub_zero] at hpl
      have h0 : (⟨0, hk⟩ : Fin L.height).castSucc = (0 : Fin (L.height + 1)) := rfl
      rw [h0, hβ_bot, zero_sub] at hpl
      rw [cutLinkOfFlux_cotree]
      have hf : Finset.univ.filter (fun y' : Fin L.height => y' ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
        ext ⟨m, hm⟩
        simp [Fin.le_iff_val_le_val, Fin.ext_iff]
      rw [hf, Finset.sum_singleton]
      linarith
    | succ k ih =>
      have hk' : k < L.height := Nat.lt_of_succ_lt hk
      have hpl := congr_fun hd1β (x, ⟨k + 1, hk⟩)
      rw [plaquetteCurl_apply, hβ_vert, hβ_vert, add_zero, sub_zero] at hpl
      have hcs : (⟨k + 1, hk⟩ : Fin L.height).castSucc = (⟨k, hk'⟩ : Fin L.height).succ := rfl
      rw [hcs, ih hk', cutLinkOfFlux_cotree] at hpl
      rw [cutLinkOfFlux_cotree]
      have hsub :
          Finset.univ.filter (fun y' : Fin L.height => y' ≤ ⟨k + 1, hk⟩) =
            insert ⟨k + 1, hk⟩
              (Finset.univ.filter (fun y' : Fin L.height => y' ≤ ⟨k, hk'⟩)) := by
        ext ⟨m, hm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff, Nat.le_succ_iff_eq_or_le]
      have hnotmem : (⟨k + 1, hk⟩ : Fin L.height) ∉
          Finset.univ.filter (fun y' : Fin L.height => y' ≤ ⟨k, hk'⟩) := by
        simp [Fin.le_iff_val_le_val]
      rw [hsub, Finset.sum_insert hnotmem]
      linarith
  ext ℓ
  rcases ℓ with ⟨x, y⟩ | ⟨x, y⟩
  · refine Fin.cases ?_ ?_ y
    · simp [hβ_bot]
    · intro y₀
      exact hcotree x y₀
  · simp [hβ_vert]

/-- Discrete Poincaré lemma (trivial first cohomology) on the open square lattice: every
curl-free link field `α` is the exact gradient `L.siteGradient (L.treePhase α)`. -/
lemma eq_siteGradient_treePhase_of_plaquetteCurl_eq_zero {α : L.Link → ℝ}
    (h : L.plaquetteCurl α = 0) :
    α = L.siteGradient (L.treePhase α) := by
  have hsub := L.sub_siteGradient_treePhase_eq_cutLinkOfFlux α
  rw [h, map_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Along the comb spanning tree, `L.treePhase` of a gauge-fixed gradient
`L.reducedSiteGradient lam` recovers `L.extendZero lam`. -/
lemma treePhase_reducedSiteGradient (lam : L.ReducedSite → ℝ) :
    L.treePhase (L.reducedSiteGradient lam) = L.extendZero lam := by
  have h0 : L.plaquetteCurl (L.reducedSiteGradient lam) = 0 :=
    L.plaquetteCurl_siteGradient (L.extendZero lam)
  have hgrad : L.siteGradient (L.treePhase (L.reducedSiteGradient lam)) =
      L.siteGradient (L.extendZero lam) :=
    (L.eq_siteGradient_treePhase_of_plaquetteCurl_eq_zero h0).symm
  ext s
  have hsub : L.siteGradient (L.treePhase (L.reducedSiteGradient lam) - L.extendZero lam) = 0 := by
    rw [map_sub, hgrad, sub_self]
  have hconst := L.eq_baseSite_of_siteGradient_eq_zero hsub s
  simp only [Pi.sub_apply, treePhase_baseSite, extendZero_baseSite, sub_self] at hconst
  linarith

/-!

## C. Trivialization of U(1) tree link transporters

Applying `LatticeQFT.WilsonLoop.changeBasis` with the comb-tree gauge transformation
`L.siteGaugeTransformation (-L.treePhase α)` sets every tree link transporter to `1` and encodes
all gauge-invariant magnetic flux on the co-tree links.

-/

/-- Under the comb-tree gauge transformation `L.siteGaugeTransformation (-L.treePhase α)`, every
U(1) link transporter transforms into the flux-determined transporter
`L.linkTransporter (L.cutLinkOfFlux (L.plaquetteCurl α))`. -/
lemma linkTransporter_changeBasis_treePhase (α : L.Link → ℝ) (ℓ : L.Link) :
    WilsonLoop.changeBasis
        (L.siteGaugeTransformation (-L.treePhase α) (L.linkSource ℓ))
        (L.linkTransporter α ℓ)
        (L.siteGaugeTransformation (-L.treePhase α) (L.linkTarget ℓ)) =
      L.linkTransporter (L.cutLinkOfFlux (L.plaquetteCurl α)) ℓ := by
  rw [linkTransporter_changeBasis_neg, sub_siteGradient_treePhase_eq_cutLinkOfFlux]

/-- Maximal-tree trivialization of U(1) link variables: the comb-tree gauge transformation maps
every tree link transporter to the identity `1` in `GlobalGaugeGroup.U1.toSubgroup`. -/
lemma linkTransporter_changeBasis_treePhase_eq_one_of_isTreeLink (α : L.Link → ℝ) {ℓ : L.Link}
    (hℓ : L.isTreeLink ℓ) :
    WilsonLoop.changeBasis
        (L.siteGaugeTransformation (-L.treePhase α) (L.linkSource ℓ))
        (L.linkTransporter α ℓ)
        (L.siteGaugeTransformation (-L.treePhase α) (L.linkTarget ℓ)) = 1 := by
  rw [linkTransporter_changeBasis_treePhase, linkTransporter, cutLinkOfFlux_of_isTreeLink _ _ hℓ,
    u1Exp_zero]

end

end LatticeQFT.OpenSquareLattice
