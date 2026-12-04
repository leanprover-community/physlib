/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.StarProjection

/-!
# When a sum of idempotents, or of star projections, is again one

Characterize when the sum of two projections is a projection.

## i. Overview

A sum of orthogonal star projections is again a star projection. The converse follows
from the anticommutation criterion for idempotents.

## ii. Key results

- `IsIdempotentElem.add_iff_mul_eq_zero` characterizes sums of idempotents by anticommutation.
- `IsStarProjection.add_iff_mul_eq_zero` characterizes sums of orthogonal projections.

## iii. Table of contents

- A. Sums of idempotents
- B. Sums of orthogonal projections

## iv. References

Ported from or4nge19/lgt-ym at `0671122046fa`,
`EuclideanQFT/ToMathlib/Algebra/Star/StarProjection.lean`, with the author's permission.
-/

@[expose] public section

variable {R : Type*} {p q : R}

/-! ## A. Sums of idempotents -/

namespace IsIdempotentElem

/-- A sum of idempotents is idempotent exactly when the two are orthogonal, on both sides.

Both conditions are needed: `a * b = 0` alone does not give `b * a = 0` for idempotents in a
general ring. -/
lemma add_iff_mul_eq_zero [NonUnitalRing R] [HasUniqueDiv R] {a b : R}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    IsIdempotentElem (a + b) ↔ a * b = 0 ∧ b * a = 0 := by
  rw [ha.add_iff hb]
  refine ⟨fun h => ⟨ha.mul_eq_zero_of_anticommute h,
    hb.mul_eq_zero_of_anticommute (by rw [add_comm]; exact h)⟩, ?_⟩
  rintro ⟨h1, h2⟩
  rw [h1, h2, add_zero]

end IsIdempotentElem

/-! ## B. Sums of orthogonal projections -/

namespace IsStarProjection

/-- A sum of star projections is a star projection exactly when they are orthogonal.

The forward direction is `IsStarProjection.add`; this is the characterisation, matching
`IsStarProjection.sub_iff_mul_eq_left` for differences.  Only one of the two orthogonality
conditions of `IsIdempotentElem.add_iff_mul_eq_zero` is needed here, by
`IsStarProjection.mul_eq_zero_comm`. -/
lemma add_iff_mul_eq_zero [NonUnitalRing R] [StarRing R] [HasUniqueDiv R]
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarProjection (p + q) ↔ p * q = 0 :=
  ⟨fun h => ((hp.isIdempotentElem.add_iff_mul_eq_zero hq.isIdempotentElem).mp
      h.isIdempotentElem).1,
    hp.add hq⟩

end IsStarProjection
