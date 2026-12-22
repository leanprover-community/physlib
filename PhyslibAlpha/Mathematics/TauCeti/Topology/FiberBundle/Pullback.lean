/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Pullbacks of fibre bundles

Actions on the fibres, the canonical lift and the coordinate changes of a pullback bundle.

## i. Overview

Four facts about Mathlib's pullback bundle `f *ᵖ E`, whose fibre over `x` is the fibre of `E` over
`f x`, needed to pull back bundles with extra structure on their fibres or on their atlas.

* The fibres of `f *ᵖ E` carry the scalar operations and monoid actions on the fibres of `E`
  (`Bundle.Pullback.instSMul`, `Bundle.Pullback.instMulAction`), as Mathlib already does for
  module structures. This is what makes the pullback of a principal bundle again carry a right
  action on its fibres.
* The coordinate change between the pullbacks `e.pullback f` and `e'.pullback f` of two
  trivializations, over a point `x` with `f x` in the base set of `e`, is the coordinate change
  between `e` and `e'` over `f x` (`Bundle.Trivialization.coordChange_pullback`). This transfers
  regularity of the coordinate changes of `E` to those of `f *ᵖ E`.
* The canonical lift `Bundle.Pullback.lift f : TotalSpace F (f *ᵖ E) → TotalSpace F E` has range
  `(π F E) ⁻¹' Set.range f` and inherits injectivity, inducingness, and topological (or open /
  closed) embedding properties from `f` (`Bundle.Pullback.isEmbedding_lift`). A point of the
  total space of `f *ᵖ E` is determined by its projection and its lift
  (`Bundle.Pullback.totalSpace_ext`).
* A map into the total space of `f *ᵖ E` is continuous exactly when its projection and its lift to
  the total space of `E` are (`Bundle.Pullback.continuous_iff`).

## ii. Key results

- `Bundle.Pullback.instMulAction` : the fibres of a pullback carry the actions on the fibres of
  the original bundle.
- `Bundle.Pullback.isEmbedding_lift` : along an embedding, the canonical lift is an embedding.
- `Bundle.Pullback.continuous_iff` : continuity of maps into the total space of a pullback.
- `Bundle.Trivialization.coordChange_pullback` : coordinate changes of pulled back
  trivializations.

## iii. Table of contents

- A. Actions on the fibres of a pullback
- B. The canonical lift
- C. Trivializations of a pullback

## iv. References

* Vendored from Tau Ceti, release `v4.36.0`, file `TauCeti/Topology/FiberBundle/Pullback.lean`,
  https://github.com/TauCetiProject/TauCeti.

-/

public section

open Bundle Set Topology

variable {B B' : Type*}

/-! ## A. Actions on the fibres of a pullback -/

/-- The fibres of a pullback bundle inherit scalar multiplication from the original fibres. -/
instance Bundle.Pullback.instSMul {M : Type*} {E : B → Type*}
    [i : ∀ b, SMul M (E b)] (f : B' → B) (x : B') : SMul M ((f *ᵖ E) x) :=
  i (f x)

/-- The fibres of a pullback bundle `f *ᵖ E` carry the actions on the fibres of `E`: the fibre over
`x` is the fibre of `E` over `f x`. -/
instance Bundle.Pullback.instMulAction {M : Type*} [Monoid M] {E : B → Type*}
    [i : ∀ b, MulAction M (E b)] (f : B' → B) (x : B') : MulAction M ((f *ᵖ E) x) :=
  i (f x)

/-- Scalar multiplication on a fibre of a pullback bundle `f *ᵖ E` agrees with the scalar
multiplication on the corresponding fibre of `E`. -/
lemma Bundle.Pullback.smul_eq {M : Type*} {E : B → Type*} [∀ b, SMul M (E b)] (f : B' → B)
    (x : B') (m : M) (v : (f *ᵖ E) x) :
    m • v = @HSMul.hSMul M (E (f x)) (E (f x)) _ m v :=
  rfl

/-! ## B. The canonical lift -/

section Lift

variable {F : Type*} {E : B → Type*}

/-- The canonical lift from the pullback total space `f *ᵖ E` to `E` has image equal to the
part of `E` lying over the range of `f`. -/
@[simp]
lemma Bundle.Pullback.range_lift (f : B' → B) :
    range (Pullback.lift (F := F) (E := E) f) = π F E ⁻¹' range f := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.proj, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, ?_⟩, ?_⟩
    · exact cast (congrArg E hx.symm) w.2
    · cases w with | mk b v => cases hx; rfl

/-- If `f` is injective, the canonical lift `Pullback.lift f` on total spaces is injective. -/
lemma Bundle.Pullback.lift_injective {f : B' → B} (hf : Function.Injective f) :
    Function.Injective (Pullback.lift (F := F) (E := E) f) := by
  rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ h
  obtain rfl : x₁ = x₂ := hf (congrArg (π F E) h)
  exact TotalSpace.ext rfl (TotalSpace.ext_iff.mp h).2

/-- Two points of the total space of a pullback bundle are equal when they have the same base
point and the same lift to the original total space. -/
lemma Bundle.Pullback.totalSpace_ext {f : B' → B} {z z' : TotalSpace F (f *ᵖ E)}
    (h : z.proj = z'.proj) (h' : Pullback.lift f z = Pullback.lift f z') : z = z' := by
  obtain ⟨y, a⟩ := z
  obtain ⟨y', a'⟩ := z'
  obtain rfl : y = y' := h
  exact congrArg (TotalSpace.mk y) (TotalSpace.mk_injective (F := F) (E := E) (f y) h')

variable [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace (TotalSpace F E)]

omit [TopologicalSpace B] in
/-- A map into the total space of a pullback bundle `f *ᵖ E` is continuous exactly when its
projection to the new base and its lift to the total space of `E` are continuous. -/
lemma Bundle.Pullback.continuous_iff {Z : Type*} [TopologicalSpace Z] {f : B' → B}
    {g : Z → TotalSpace F (f *ᵖ E)} :
    Continuous g ↔ Continuous (fun z ↦ (g z).proj) ∧ Continuous (fun z ↦ Pullback.lift f (g z)) :=
  (inducing_pullbackTotalSpaceEmbedding F E f).continuous_iff.trans continuous_prodMk

/-- If `f` is a topological inducing map and the projection `π F E` is continuous, then
`Pullback.lift f` is a topological inducing map. -/
lemma Bundle.Pullback.isInducing_lift_of_continuous_proj {f : B' → B} (hf : IsInducing f)
    (hπ : Continuous (π F E)) :
    IsInducing (Pullback.lift (F := F) (E := E) f) :=
  IsInducing.of_comp (Pullback.continuous_lift F E f) (hπ.prodMk continuous_id)
    ((hf.prodMap .id).comp (inducing_pullbackTotalSpaceEmbedding F E f))

variable [TopologicalSpace F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- Along a topological inducing map `f`, the canonical lift `Pullback.lift f` of a fibre bundle
is a topological inducing map. -/
lemma Bundle.Pullback.isInducing_lift {f : B' → B} (hf : IsInducing f) :
    IsInducing (Pullback.lift (F := F) (E := E) f) :=
  isInducing_lift_of_continuous_proj hf (FiberBundle.continuous_proj F E)

/-- Along a topological embedding `f`, the canonical lift `Pullback.lift f` of a fibre bundle is a
topological embedding. -/
lemma Bundle.Pullback.isEmbedding_lift {f : B' → B} (hf : IsEmbedding f) :
    IsEmbedding (Pullback.lift (F := F) (E := E) f) :=
  ⟨isInducing_lift hf.isInducing, lift_injective hf.injective⟩

/-- Along a closed embedding `f`, the canonical lift `Pullback.lift f` of a fibre bundle is a
closed embedding. -/
lemma Bundle.Pullback.isClosedEmbedding_lift {f : B' → B} (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (Pullback.lift (F := F) (E := E) f) :=
  ⟨isEmbedding_lift hf.isEmbedding,
    (range_lift (F := F) (E := E) f).symm ▸
      hf.isClosed_range.preimage (FiberBundle.continuous_proj F E)⟩

/-- Along an open embedding `f`, the canonical lift `Pullback.lift f` of a fibre bundle is an open
embedding. -/
lemma Bundle.Pullback.isOpenEmbedding_lift {f : B' → B} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (Pullback.lift (F := F) (E := E) f) :=
  ⟨isEmbedding_lift hf.isEmbedding,
    (range_lift (F := F) (E := E) f).symm ▸
      hf.isOpen_range.preimage (FiberBundle.continuous_proj F E)⟩

end Lift

/-! ## C. Trivializations of a pullback -/

variable {F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, Nonempty (E b)] {K : Type*} [FunLike K B' B]
  [ContinuousMapClass K B' B]

/-- The fibre coordinate in a pullback chart is the original chart's fibre coordinate at the
canonical lift. -/
lemma Bundle.Pullback.trivializationAt_snd [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    (f : K) (x₀ : B') (z : TotalSpace F ((f : B' → B) *ᵖ E)) :
    (trivializationAt F ((f : B' → B) *ᵖ E) x₀ z).2 =
      (trivializationAt F E (f x₀) (Pullback.lift f z)).2 := by
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_apply]

/-- The coordinate change between the pullbacks of two trivializations, over a point `x` whose
image `f x` lies in the base set of the first, is the coordinate change between the
trivializations over `f x`. -/
lemma Bundle.Trivialization.coordChange_pullback (e e' : Trivialization F (π F E)) (f : K)
    {x : B'} (hx : f x ∈ e.baseSet) (v : F) :
    (e.pullback f).coordChange (e'.pullback f) x v = e.coordChange e' (f x) v := by
  rw [Trivialization.coordChange, Trivialization.coordChange, Trivialization.pullback_apply,
    ← e.mk_symm hx]
  -- By construction, the inverse of `e.pullback f` sends `(x, v)` to the point `e.symm (f x) v` of
  -- the fibre over `x`, and `Pullback.lift f` sends that point to `⟨f x, e.symm (f x) v⟩`.
  rfl
