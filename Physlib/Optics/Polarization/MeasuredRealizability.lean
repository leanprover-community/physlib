/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.MuellerChoi
public import Physlib.Optics.Polarization.MuellerPassivity
public import Physlib.Optics.Polarization.Polarimetry

/-!

# Physical realizability from polarimetry data

Pair sums and Choi positivity characterize exact scans of incoherent Jones mixtures.

## i. Overview

The four probes supply twenty-four intensities. For each probe, all complementary
analyzer pairs must give the same total. Together with positivity of the reconstructed
Choi matrix these equalities characterize exact data of a finite incoherent Jones
mixture. Passivity can be imposed separately on the aggregate response.

## ii. Key results

- `Optics.Polarimetry.compatible_iff` gives the test directly on observations.
- `Optics.Polarimetry.compatible_iff_unique` characterizes uniqueness of the Mueller action.
- `Optics.Polarimetry.compatible_passive_iff` adds a bound on the first row.

## iii. Table of contents

- A. Realizability and uniqueness
- B. Passive realizations

## iv. References

The coordinate and sign conventions follow `Physlib.Optics.Polarization.Mueller`.

-/

@[expose] public section

open scoped Matrix ComplexOrder

noncomputable section

namespace Optics
namespace Polarimetry

/-!

## A. Realizability and uniqueness

-/

open MuellerMatrix

/-- Both tests depend only on measured intensities. -/
def Compatible (d : Data) : Prop :=
  (∀ k, Balanced (d k)) ∧ (rawChoi (rebuild d)).PosSemidef

/-- Necessary and sufficient conditions including the redundant pair sums. -/
lemma compatible_iff (d : Data) :
    Compatible d ↔ ∃ M : MuellerMatrix, scan M = d ∧ IsMixture M := by
  constructor
  · rintro ⟨hb, hp⟩
    obtain ⟨M, he, hj⟩ := (rawChoi_posSemidef_iff _).mp hp
    exact ⟨M, (scan_eq_iff M d).mpr ⟨hb, he⟩, hj⟩
  · rintro ⟨M, rfl, hj⟩
    refine ⟨fun _ => balanced_readings _, ?_⟩
    rw [rebuild_scan, rawChoi_mat]
    exact hj.choi_posSemidef

/-- The physical implementation can use four terms, including possible zero terms. -/
lemma compatible_iff_four (d : Data) :
    Compatible d ↔ ∃ J : Fin 4 → JonesMatrix, scan (∑ k, (J k).toMueller) = d := by
  rw [compatible_iff]
  constructor
  · rintro ⟨M, hd, hj⟩
    obtain ⟨J, rfl⟩ := exists_four_jones hj.choi_posSemidef
    exact ⟨J, hd⟩
  · rintro ⟨J, rfl⟩
    exact ⟨_, rfl, 4, fun _ => 1, J, by simp⟩

/-- The scan determines the action uniquely even when the Jones realization is nonunique. -/
lemma compatible_iff_unique (d : Data) :
    Compatible d ↔ ∃! M : MuellerMatrix, scan M = d ∧ IsMixture M := by
  rw [compatible_iff]
  constructor
  · rintro ⟨M, hd, hm⟩
    exact ⟨M, ⟨hd, hm⟩, fun _ hn => scan_injective (hn.1.trans hd.symm)⟩
  · exact ExistsUnique.exists

/-!

## B. Passive realizations

-/

/-- Additional first-row test for passivity of the aggregate optical response. -/
lemma compatible_passive_iff (d : Data) :
    Compatible d ∧ peakGain (rebuild d) ≤ 1 ↔
      ∃ M : MuellerMatrix, scan M = d ∧ IsMixture M ∧ IsPassive M := by
  rw [compatible_iff]
  constructor
  · rintro ⟨⟨M, rfl, hj⟩, hp⟩
    rw [rebuild_scan] at hp
    exact ⟨M, rfl, hj, (isPassive_iff_peakGain M).mpr hp⟩
  · rintro ⟨M, rfl, hj, hp⟩
    exact ⟨⟨M, rfl, hj⟩, by rw [rebuild_scan]; exact (isPassive_iff_peakGain M).mp hp⟩

end Polarimetry
end Optics

end
