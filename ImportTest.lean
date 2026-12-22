/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

import Batteries
import Lean
import Mathlib
import Physlib
import QuantumInfo
import Std

/-!
# Import clash test

This file imports `Physlib` and `QuantumInfo` alongside `Mathlib`, `Batteries`, `Std`, and `Lean`
to ensure there are no declaration name clashes with upstream libraries.
-/
