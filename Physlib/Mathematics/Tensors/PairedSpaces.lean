/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Physlib.Mathematics.Tensors.Species
/-!

# Paired vector spaces

The vector spaces of a species built from two families of existing types, one for the upper and
one for the lower indices.

## i. Overview

A species takes its vector spaces as a family `V : Color K → Type`, one vector space for each
color. For real Lorentz tensors these vector spaces already exist as two types, `Lorentz.Vector d`
for an upper index and `Lorentz.CoVector d` for a lower one. `PairedSpaces W W'` builds the family
from two such families: `W κ` at `⟨κ, up⟩` and `W' κ` at `⟨κ, down⟩`.

`PairedSpaces` is defined by cases on the color and is reducible, so `PairedSpaces W W' ⟨κ, up⟩` is
`W κ` itself and adds no type. A vector of the real Lorentz tensors at `.up` is a
`Lorentz.Vector d`, and lemmas on `Lorentz.Vector d` apply to it unchanged. The instances of
`PairedSpaces W W'` are given by cases on the color.

## ii. Key results

- `Species.PairedSpaces` : the vector spaces `W κ` up and `W' κ` down.

## iii. Table of contents

- A. Paired vector spaces

## iv. References

None.

-/

@[expose] public section

namespace Tensor.Species

/-!

## A. Paired vector spaces

-/

variable {k : Type} [RCLike k] {K : Type}

/-- The vector spaces `W κ` at `⟨κ, up⟩` and `W' κ` at `⟨κ, down⟩`. -/
@[reducible] def PairedSpaces (W W' : K → Type) : Color K → Type
  | ⟨κ, .up⟩ => W κ
  | ⟨κ, .down⟩ => W' κ

variable {W W' : K → Type}

/-- The vector spaces of `PairedSpaces` are additive groups. -/
instance [∀ κ, AddCommGroup (W κ)] [∀ κ, AddCommGroup (W' κ)] :
    ∀ c, AddCommGroup (PairedSpaces W W' c)
  | ⟨κ, .up⟩ => inferInstanceAs (AddCommGroup (W κ))
  | ⟨κ, .down⟩ => inferInstanceAs (AddCommGroup (W' κ))

/-- The vector spaces of `PairedSpaces` are modules over `k`. -/
instance [∀ κ, AddCommGroup (W κ)] [∀ κ, AddCommGroup (W' κ)] [∀ κ, Module k (W κ)]
    [∀ κ, Module k (W' κ)] : ∀ c, Module k (PairedSpaces W W' c)
  | ⟨κ, .up⟩ => inferInstanceAs (Module k (W κ))
  | ⟨κ, .down⟩ => inferInstanceAs (Module k (W' κ))

/-- The vector spaces of `PairedSpaces` are finite-dimensional. -/
instance [∀ κ, AddCommGroup (W κ)] [∀ κ, AddCommGroup (W' κ)] [∀ κ, Module k (W κ)]
    [∀ κ, Module k (W' κ)] [∀ κ, Module.Finite k (W κ)] [∀ κ, Module.Finite k (W' κ)] :
    ∀ c, Module.Finite k (PairedSpaces W W' c)
  | ⟨κ, .up⟩ => inferInstanceAs (Module.Finite k (W κ))
  | ⟨κ, .down⟩ => inferInstanceAs (Module.Finite k (W' κ))

end Tensor.Species
