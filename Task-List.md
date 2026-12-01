# Physlib `riemann-tensor` Branch — Handbook Alignment Task List

> [!CAUTION]
> **DO NOT MERGE THIS FILE.**
> `Task-List.md` is a temporary cross-session tracking checklist for the `riemann-tensor` branch.
> It **can be committed on `riemann-tensor`** to preserve state across sessions, and **MUST be
> removed (`git rm Task-List.md`) before merging** a PR into `leanprover-community/physlib`.

- **Branch:** `riemann-tensor`
- **Base (`leanprover/master`):** `f7f50d69` (merged via fast-forward from `be8a47ab`)
- **Commits on `riemann-tensor`:**
  - `b164caeb` — `feat(PhyslibAlpha/Relativity/General/Riemann): add RiemannTensor, CoordinateMetric, christoffel, and CoordinateMetric.riemann`
  - `3161ea3b` — `chore(wip): add temporary riemann-tensor Task-List.md (DO NOT MERGE)`
  - `5a9b0dc9` — `refactor(PhyslibAlpha/Relativity/General): split CoordinateMetric and Riemann, add C² Riemann symmetries and API-map`
  - `fa8e95e7` — `chore(wip): update temporary riemann-tensor Task-List.md (DO NOT MERGE)`
  - `00edb2c6` — `refactor(PhyslibAlpha/Relativity/General): separate RiemannOfConnection, CovariantRiemann, and ToRiemannTensor; add christoffel_differentiableAt and polish docs/refs`
  - `6336174a` — `chore(wip): update temporary riemann-tensor Task-List.md for v4 (DO NOT MERGE)`
  - `4b32d1d2` — `refactor(PhyslibAlpha/Relativity/General): add ginv_differentiableAt, const/minkowski metrics, pair_symm_of_skew, and move ToRiemannTensor`
- **Handbook reports (scratch):**
  - `v1` (`2026-12-01`): `handbook-riemann-v1/report.md`
  - `v2` (`2026-12-01`, `b164caeb`): `handbook-riemann-v2/report.md`
  - `v3` (`2026-12-01`, `5a9b0dc9`): `handbook-riemann-v3/report.md`
  - `v4` (`2026-12-01`, `00edb2c6`): `handbook-riemann-v4/report.md`
- **Current files in scope (`4b32d1d2`):**
  - `PhyslibAlpha.lean` *(modified — 7 public imports)*
  - `PhyslibAlpha/Relativity/General/RiemannOfConnection.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Basic.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Christoffel.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/CovariantRiemann.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/ToRiemannTensor.lean` *(moved from `Riemann/ToRiemannTensor.lean`)*
  - `PhyslibAlpha/Relativity/General/Riemann/Basic.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/API-map.md`
- **Score history:**
  - `v1`: Basic `3/5` *(10)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(10)* | Organization `2/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(3)* | Scope `4/5` *(1)* — **31 suggestions**
  - `v2` (`b164caeb`): Basic `3/5` *(7)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `4/5` *(7)* | Organization `3/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(1)* | Scope `4/5` *(4)* — **25 suggestions**
  - `v3` (`5a9b0dc9`): Basic `4/5` *(6)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(8)* | Organization `3/5` *(4)* | Proofs `4/5` *(2)* | References `4/5` *(2)* | Scope `4/5` *(3)* — **25 suggestions**
  - `v4` (`00edb2c6`): Basic `3/5` *(6)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(9)* | Organization `4/5` *(3)* | Proofs `3/5` *(4)* | References `5/5` *(0)* | Scope `4/5` *(2)* — **24 suggestions**

---

## Session status

- **Completed `v5` iteration (`2026-12-01`, committed in `4b32d1d2`):**
  - Addressed all 24 `v4` suggestions across `Basic` (6), `Documentation` (9), `Organization` (3), `Proofs` (4), and `Scope` (2).
  - **Verified (`2026-12-01`):**
    - `lake build` on all 7 modules passed (5477 jobs).
    - `lake exe api_map_lint` passed (`PhyslibAlpha/Relativity/General/Riemann/API-map.md`: `18 done, 2 TODO, 61 names ok, 0 need-Lean`).
    - `lint-style.py` passed on all 7 `.lean` files (`STYLE:0`).
    - `alphaFileImports.py` passed (`All 863 .lean files ... imported`).
    - `noAlphaImports.py` passed.
    - `module_doc_lint` and `scripts/lint/optional/check_references.py`: 0 issues in `CoordinateMetric` / `Riemann`.
    - `git diff --check`: clean.
- **Note on PR #968:** Checked open [PR #968](https://github.com/leanprover-community/physlib/pull/968) (`feat(Pseudo-Riemannian/Lorentzian): major refactor / add Lorentzian metric`); operates strictly at the coordinate-free bundle/manifold layer (`PseudoInnerProductSpace`, `IsLorentzian`, `LeviCivita`) and stays out of scope (`[TODO]` in `API-map.md`).

---

## 1. v5 Organization (`Organization: 1., 3.`)

- [x] **1.1 Move `ToRiemannTensor.lean` under `CoordinateMetric/`**
  Moved `PhyslibAlpha/Relativity/General/Riemann/ToRiemannTensor.lean` to `PhyslibAlpha/Relativity/General/CoordinateMetric/ToRiemannTensor.lean`, updated sorted imports in `PhyslibAlpha.lean`, and updated `PhyslibAlpha/Relativity/General/Riemann/API-map.md`.
- [x] **1.2 Reorder definitions cleanly**
  - `CoordinateMetric/ToRiemannTensor.lean`: placed `toRiemannTensor` and `toRiemannTensor_comp` first, then `toRiemannTensorOfC2` (built via `toRiemannTensor`), then `toRiemannTensorOfLocallyConst` and concrete flat-metric examples.
  - `Riemann/Basic.lean`: placed `RiemannTensor.flat` and `flat_comp` right after `ofSkew` before the symmetry lemmas.

---

## 2. v5 Reusable Foundations, Proofs & Scope (`Basic`, `Proofs`, `Scope`)

- [x] **2.1 Prove `CoordinateMetric.ginv_differentiableAt` and remove extra `hΓD` parameters (`Basic: 2.`)**
  Proved `ginv_differentiableAt` on `C.domain ∈ nhds x` from metric differentiability in `Christoffel.lean`, dropped `hginvD` from `christoffel_differentiableAt`, and derived `hΓD` internally in `CovariantRiemann.lean` and `CoordinateMetric/ToRiemannTensor.lean`.
- [x] **2.2 Extract `RiemannTensor.pair_symm_of_skew` and replace 12-fact `linarith` (`Basic: 2.`, `Proofs: 4., 5.`)**
  Extracted `pair_symm_of_skew` in `Riemann/Basic.lean` with the explicit 4-equation cyclic combination, used it in `ofSkew`, and called it in `covariantRiemann_pair_symm`.
- [x] **2.3 Extract `riemannOfConnection_first_bianchi` (`Basic: 6.`, `Proofs: 4.`)**
  Proved `riemannOfConnection_first_bianchi` under torsion-free symmetry of `G` and `dG` in `RiemannOfConnection.lean` and delegated `CoordinateMetric.riemann_first_bianchi` to it.
- [x] **2.4 Refactor `CovariantRiemann.lean` helpers (`Proofs: 4.`)**
  Moved `sum_weighted_swap` and `sum_metric_cross_swap` into private helpers in `CovariantRiemann.lean`, replaced `hr` with `mul_comm (C.g x _ _)`, and made `coordDeriv_coordDeriv_g` public with a docstring.
- [x] **2.5 Add concrete `CoordinateMetric.const` & `CoordinateMetric.minkowski` + worked examples (`Basic: 3.`)**
  Added `CoordinateMetric.const` and `CoordinateMetric.minkowski` in `CoordinateMetric/Basic.lean` (via `Physlib.Relativity.MinkowskiMatrix`) and proved `const_toRiemannTensorOfLocallyConst_eq_flat` and `minkowski_toRiemannTensorOfC2_eq_flat` in `CoordinateMetric/ToRiemannTensor.lean`.
- [x] **2.6 Rename congruence lemmas & clarify `riemannOfConnection` scope (`Scope: 2.`)**
  Renamed `riemann_of_connection` → `riemann_eq_riemannOfConnection_of_eq` and `riemann_of_connection_eventuallyEq` → `riemann_eq_riemannOfConnection_of_eventuallyEq`, and explained the unbundled role of `riemannOfConnection` in its docstring.

---

## 3. v5 Documentation & API-map Polish (`Documentation`, `Basic: 9., 10.`)

- [x] **3.1 Clean up `CoordinateMetric/Basic.lean` rationale & docstrings (`Basic: 9., 10.`, `Documentation: 1., 3.`)**
  Moved the design note into module documentation, fixed `"on its regular coordinate \`domain\`"`, replaced `` `ginv * g = I` `` with `g^{-1}(x) g(x) = I`, and removed `"follows by matrix commutation of one-sided inverses"`.
- [x] **3.2 Polish docstrings across `Riemann/Basic.lean`, `Christoffel.lean`, `Riemann.lean`, `ToRiemannTensor.lean` (`Documentation: 1., 2., 3., 4.`, `Basic: 10.`)**
  Replaced `"algebraic Riemann tensor"` with `"covariant Riemann tensor"`, replaced `"collapse the contraction"`, removed `"This is a total coordinate function using \`coordDeriv\`"`, eliminated dangling `"that point"` / `"the point"` antecedents, fixed `swap_mixed` / `zero_of_repeated_*`, rewrote `metric_compatibility_nhds` and `riemann_eq_riemannOfConnection_of_eventuallyEq` cleanly, and replaced `"Component projection of ..."` + `"via \`RiemannTensor.ofSkew\`"`.
- [x] **3.3 Update and tighten `PhyslibAlpha/Relativity/General/Riemann/API-map.md` (`Documentation: 3.`)**
  Synced paths and declaration names, replaced non-standard terminology, and broke up long run-on sentences in `## Content (Alpha)`.

---

## 4. Build, Linters & Pre-Merge Verification

- [x] **4.1 Build all 7 modules with `lake build` (5477 jobs)**
- [x] **4.2 Verify linters (`api_map_lint`, `lint-style.py`, `alphaFileImports.py`, `noAlphaImports.py`, `module_doc_lint`, `check_references.py`, `git diff --check`)**
- [ ] **4.3 Re-run `handbook-alignment` (`v5`) and final full-repo checks (`lake build`, `theorem_lint`, `lint-style.sh`, `alphaPythonLinters.sh`)**
- [ ] **4.4 Delete `Task-List.md` (`git rm Task-List.md`) before merging PR — NEVER merge this file into `master`**
