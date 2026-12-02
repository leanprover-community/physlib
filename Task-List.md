# Physlib `riemann-tensor` Branch — Handbook Alignment Task List

> [!CAUTION]
> **DO NOT MERGE THIS FILE.**
> `Task-List.md` is a temporary cross-session tracking checklist for the `riemann-tensor` branch.
> It **can be committed on `riemann-tensor`** to preserve state across sessions, and **MUST be
> removed (`git rm Task-List.md`) before merging** a PR into `leanprover-community/physlib`.

- **Branch:** `riemann-tensor`
- **Base (`leanprover/master`):** `74dc1613`
- **Recent commits on `riemann-tensor`:**
  - `40e6bdf0` — `feat(PhyslibAlpha/Relativity/General/Riemann): add RiemannTensor, CoordinateMetric, christoffel, and CoordinateMetric.riemann`
  - `330beccc` — `refactor(PhyslibAlpha/Relativity/General): split CoordinateMetric and Riemann, add C² Riemann symmetries and API-map`
  - `67e916f0` — `refactor(PhyslibAlpha/Relativity/General): separate RiemannOfConnection, CovariantRiemann, and ToRiemannTensor; add christoffel_differentiableAt and polish docs/refs`
  - `9c77d072` — `refactor(PhyslibAlpha/Relativity/General): add ginv_differentiableAt, const/minkowski metrics, pair_symm_of_skew, and move ToRiemannTensor`
  - `4ae480f6` — `remove Task-List for PR`
  - `80b6c64a` — `refactor(PhyslibAlpha/Relativity/General): extract MatrixDeriv, fix Carroll PDF anchors, and polish placement and docs`
- **Handbook reports (scratch):**
  - `v1` (`2026-12-01`): `handbook-riemann-v1/report.md`
  - `v2` (`2026-12-01`): `handbook-riemann-v2/report.md`
  - `v3` (`2026-12-01`): `handbook-riemann-v3/report.md`
  - `v4` (`2026-12-01`): `handbook-riemann-v4/report.md`
  - `v5` (`2026-12-02`): `handbook-riemann-v5/report.md`
- **Current files in scope (`80b6c64a`):**
  - `PhyslibAlpha.lean` *(modified — 8 public imports)*
  - `docs/references-physlibAlpha.bib` *(added `magnus_neudecker_2019`)*
  - `PhyslibAlpha/Mathematics/Calculus/MatrixDeriv.lean` *(matrix determinant/adjugate/inverse differentiability)*
  - `PhyslibAlpha/Relativity/General/RiemannOfConnection.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Basic.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Christoffel.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/CovariantRiemann.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/ToRiemannTensor.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/Basic.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/API-map.md`
- **Score history:**
  - `v1`: Basic `3/5` *(10)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(10)* | Organization `2/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(3)* | Scope `4/5` *(1)* — **31 suggestions**
  - `v2`: Basic `3/5` *(7)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `4/5` *(7)* | Organization `3/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(1)* | Scope `4/5` *(4)* — **25 suggestions**
  - `v3`: Basic `4/5` *(6)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(8)* | Organization `3/5` *(4)* | Proofs `4/5` *(2)* | References `4/5` *(2)* | Scope `4/5` *(3)* — **25 suggestions**
  - `v4`: Basic `3/5` *(6)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(9)* | Organization `4/5` *(3)* | Proofs `3/5` *(4)* | References `5/5` *(0)* | Scope `4/5` *(2)* — **24 suggestions**
  - `v5`: Basic `3/5` *(7)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(9)* | Organization `4/5` *(3)* | Proofs `4/5` *(4)* | References `4/5` *(8)* | Scope `4/5` *(3)* — **34 suggestions**

---

## Session status

- **Completed `v6` iteration (`2026-12-02`, committed in `80b6c64a`):**
  - Addressed the `v5` findings across `References` (+7 Carroll PDF page offset), `Basic` (`MatrixDeriv.lean`, pointwise `riemannOfConnection`, `toRiemannTensorOfC2_eq_flat_of_const`, inline sum helpers, variable-free docstrings), `Organization` (moved `ginv_differentiableAt` and `coordDeriv_coordDeriv_g` upstream), `Proofs` (removed `change`, extracted `ginv_eq_inv`, `matrix_adjugate`, `coordDeriv_christoffel_mul_g`), `Documentation`, and `Scope`.
  - Checked Mathlib (`Topology/Instances/Matrix.lean`, `Analysis/Calculus/FDeriv/Mul.lean`) and Physlib: Mathlib has continuity for plain matrices (`Continuous.matrix_det`, `continuousAt_matrix_inv`) and `DifferentiableAt.inverse` only for `[NormedRing R]`, not entrywise differentiability of `Matrix.det`/`adjugate`/`inv`, and Mathlib carries no literature references there — so `MatrixDeriv.lean` cites Magnus & Neudecker (2019) in `docs/references-physlibAlpha.bib` and open-access Carroll (1997) Ch. 2 (`#page=54`).
  - **Verified (`2026-12-02`):**
    - `lake build` across all 8 modules passed (`5479 jobs`).
    - `lake exe api_map_lint` passed (`PhyslibAlpha/Relativity/General/Riemann/API-map.md`: `19 done, 2 TODO, 64 names ok, 0 need-Lean`).
    - `lint-style.py` passed on all 8 `.lean` files (`STYLE:0`).
    - `alphaFileImports.py` passed (`All 864 .lean files ... imported`).
    - `noAlphaImports.py` passed.
    - `module_doc_lint` and `scripts/lint/optional/check_references.py`: 0 issues across `MatrixDeriv` / `CoordinateMetric` / `Riemann` / `magnus_neudecker_2019`.
    - `git diff --check`: clean.
- **Note on Maxwell branch:** The `gravity` branch's Maxwell stress-energy relies on `MetricTensor` (`Tensor2` + `MetricTrace`), which on `riemann-tensor` was superseded by `Matrix` + `CoordinateMetric`; merge `riemann-tensor` first (or branch `maxwell-tensor` from clean `80b6c64a`) so Maxwell uses `CoordinateMetric` directly.

---

## 1. v6 Organization, Reusable Foundations & Proofs (`Basic`, `Organization`, `Proofs`)

- [x] **1.1 Extract `MatrixDeriv.lean` under `PhyslibAlpha/Mathematics/Calculus/` (`Basic: 7.`, `Proofs: 3.`)**
  Moved `matrix_det_differentiableAt` out of `Christoffel.lean` into `PhyslibAlpha/Mathematics/Calculus/MatrixDeriv.lean` with `DifferentiableAt.matrix_det`, `DifferentiableAt.matrix_adjugate`, and `DifferentiableAt.matrix_inv`, added sorted import in `PhyslibAlpha.lean`, and added references in `docs/references-physlibAlpha.bib`.
- [x] **1.2 Move `ginv_eq_inv` & `ginv_differentiableAt` to `CoordinateMetric/Basic.lean` (`Basic: 6.`, `Organization: 1.`, `Proofs: 3.`)**
  Moved `ginv_differentiableAt` out of `Christoffel.lean`, extracted `ginv_eq_inv`, and removed the two `change` calls in `CoordinateMetric.minkowski` (`Proofs: 2.`).
- [x] **1.3 Move `coordDeriv_coordDeriv_g` & extract `coordDeriv_christoffel_mul_g` into `Christoffel.lean` (`Basic: 6.`, `Organization: 1.`, `Proofs: 4.`)**
  Extracted `coordDeriv_christoffel_mul_g` and moved `coordDeriv_coordDeriv_g` to `Christoffel.lean` right after `metric_compatibility_nhds`.
- [x] **1.4 Inline `sum_weighted_swap` / `sum_metric_cross_swap` in `CovariantRiemann.lean` (`Basic: 7.`)**
  Kept `CovariantRiemann.lean` free of single-use private finite-sum helper declarations at module scope.
- [x] **1.5 Simplify `riemannOfConnection` to pointwise arguments (`Basic: 2.`)**
  Removed the unused coordinate-point parameter `(x : Fin n → ℝ)` from `riemannOfConnection` and its lemmas in `RiemannOfConnection.lean`, updating `CoordinateMetric/Riemann.lean` accordingly.
- [x] **1.6 Add `toRiemannTensorOfC2_eq_flat_of_const` (`Basic: 2.`, `Proofs: 3.`)**
  Proved `toRiemannTensorOfC2_eq_flat_of_const` in `CoordinateMetric/ToRiemannTensor.lean` and derived `minkowski_toRiemannTensorOfC2_eq_flat` from it without repeating `ext`.

---

## 2. v6 References, Documentation & Scope (`References`, `Documentation`, `Basic: 10.`, `Scope`)

- [x] **2.1 Fix Carroll (`gr-qc/9712019`) PDF page anchors (`References: 5.`)**
  Adjusted anchors for the 7 frontmatter pages across all `.lean` files and `API-map.md` (`#page=54`, `#page=66`, `#page=80`/`#page=82`/`#page=83`/`#page=85`).
- [x] **2.2 Polish docstrings & remove Lean-implementation phrasing (`Documentation`, `Basic: 10.`, `Scope: 2.`)**
  Updated `CoordinateMetric/Basic.lean`, `Christoffel.lean`, `RiemannOfConnection.lean`, `CoordinateMetric/Riemann.lean`, `Riemann/Basic.lean`, `CoordinateMetric/ToRiemannTensor.lean`, and `Riemann/API-map.md`.

---

## 3. Build, Linters & Pre-Merge Verification

- [x] **3.1 Build all 8 modules with `lake build` (5479 jobs)**
- [x] **3.2 Verify linters (`api_map_lint`, `lint-style.py`, `alphaFileImports.py`, `noAlphaImports.py`, `module_doc_lint`, `check_references.py`, `git diff --check`)**
- [ ] **3.3 Re-run `handbook-alignment` (`v6`)**
- [ ] **3.4 Run full-repo checks (`lake build`, `theorem_lint`, `lint-style.sh`, `alphaPythonLinters.sh`, `runPhyslibAlphaLinters`) and `git rm Task-List.md` before merging PR**
