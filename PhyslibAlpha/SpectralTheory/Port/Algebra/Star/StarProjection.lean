/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.StarProjection

/-!
# When a sum of idempotents, or of star projections, is again one

`IsIdempotentElem.add_iff` characterises idempotency of `a + b` by the anticommutation relation
`a * b + b * a = 0` and `IsIdempotentElem.mul_eq_zero_of_anticommute` extracts `a * b = 0` from
it.  The characterisation one actually wants is by orthogonality and it is obtained by using the
second on `a, b` and on `b, a`:

`IsIdempotentElem.add_iff_mul_eq_zero` states it.  Under a star operation the two orthogonality
conditions coincide, since `b * a = star (star a * star b) = star (a * b)` and the star form
`IsStarProjection.add_iff_mul_eq_zero` needs only one of them -- matching
`IsStarProjection.sub_iff_mul_eq_left` and `sub_iff_mul_eq_right` for differences, for which
mathlib records the characterisation but for sums records only the one implication
`IsStarProjection.add`.

## Main results

* `IsIdempotentElem.add_iff_mul_eq_zero`
* `IsStarProjection.mul_eq_zero_comm`
* `IsStarProjection.add_iff_mul_eq_zero`

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Algebra/Star/StarProjection.lean`, with the author's permission.
-/

@[expose] public section

variable {R : Type*} {p q : R}

namespace IsIdempotentElem

/-- A sum of idempotents is idempotent exactly when the two are orthogonal, on both sides.

Both conditions are needed: `a * b = 0` alone does not give `b * a = 0` for idempotents in a
general ring. -/
theorem add_iff_mul_eq_zero [NonUnitalRing R] [HasUniqueDiv R] {a b : R}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    IsIdempotentElem (a + b) ↔ a * b = 0 ∧ b * a = 0 := by
  rw [ha.add_iff hb]
  refine ⟨fun h => ⟨ha.mul_eq_zero_of_anticommute h,
    hb.mul_eq_zero_of_anticommute (by rw [add_comm]; exact h)⟩, ?_⟩
  rintro ⟨h1, h2⟩
  rw [h1, h2, add_zero]

end IsIdempotentElem

namespace IsStarProjection

/-- Orthogonality of star projections is symmetric. -/
theorem mul_eq_zero_comm [NonUnitalSemiring R] [StarRing R]
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p * q = 0 ↔ q * p = 0 := by
  constructor <;> intro h <;>
    simpa [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congr(star $(h))

/-- A sum of star projections is a star projection exactly when they are orthogonal.

The forward direction is `IsStarProjection.add`; this is the characterisation, matching
`IsStarProjection.sub_iff_mul_eq_left` for differences.  Only one of the two orthogonality
conditions of `IsIdempotentElem.add_iff_mul_eq_zero` is needed here, by
`IsStarProjection.mul_eq_zero_comm`. -/
theorem add_iff_mul_eq_zero [NonUnitalRing R] [StarRing R] [HasUniqueDiv R]
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarProjection (p + q) ↔ p * q = 0 :=
  ⟨fun h => ((hp.isIdempotentElem.add_iff_mul_eq_zero hq.isIdempotentElem).mp
      h.isIdempotentElem).1,
    hp.add hq⟩

end IsStarProjection
