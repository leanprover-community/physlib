# Physlib `riemann-tensor` Branch — Handbook Alignment Task List

> [!CAUTION]
> **DO NOT MERGE THIS FILE.**
> `Task-List.md` is a temporary cross-session tracking checklist for the `riemann-tensor` branch.
> It **can be committed on `riemann-tensor`** to preserve state across sessions, and **MUST be
> removed (`git rm Task-List.md`) before merging** a PR into `leanprover-community/physlib`.

- **Branch:** `riemann-tensor`
- **Base (`leanprover/master`):** `f7f50d69` (merged via fast-forward from `be8a47ab`)
- **Audit date:** `2026-12-01`
- **Full report (scratch):** `handbook-riemann-v1/report.md`
- **Current files in scope:**
  - `PhyslibAlpha.lean` *(modified — adds 4 `PhyslibAlpha.Relativity.General.Riemann.*` public imports)*
  - `PhyslibAlpha/Relativity/General/Riemann/Basic.lean` *(new — algebraic `RiemannTensor` and `flat`)*
  - `PhyslibAlpha/Relativity/General/Riemann/CoordinateMetric.lean` *(new — `CoordinateMetric` structure)*
  - `PhyslibAlpha/Relativity/General/Riemann/Christoffel.lean` *(new — `CoordinateMetric.christoffel` + API)*
  - `PhyslibAlpha/Relativity/General/Riemann/CoordinateRiemann.lean` *(new — `riemannOfConnection`, `CoordinateMetric.riemann`, `loweredRiemann`, `toRiemannTensor`)*
- **Baseline scores (`2026-12-01`, pre-refactor):**
  Basic `3/5` *(10)* | CodeSafety `5/5` *(0)* | CopyrightAndAuthors `5/5` *(0)* | Documentation `3/5` *(10)* | Organization `2/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(3)* | Scope `4/5` *(1)* — **31 total suggestions**

---

## Session status

- **Merged `leanprover/master` (`be8a47ab..f7f50d69`):** Fast-forwarded cleanly on `2026-12-01`, bringing in `#2208` (`docs/ContributionHandbook/CodeSafety.md`), `#2249`, `#2250`, `#2253`, `#2256`, `#2257`, and `#2198`.
- **Refactored Riemann tensor modules (`2026-12-01`, uncommitted):**
  - Removed the 5 disconnected files under `PhyslibAlpha/Relativity/Tensors/Riemann/`.
  - Reorganized into 4 cohesive modules under `PhyslibAlpha/Relativity/General/Riemann/`: `Basic.lean` (with `flat`), `CoordinateMetric.lean`, `Christoffel.lean`, and `CoordinateRiemann.lean` (including `riemannOfConnection` and the lowering bridge to `RiemannTensor`), adapted strictly for Riemann-only scope without pulling in Ricci/Einstein/Geodesics/Tensor2 from `gravity`.
  - Updated `PhyslibAlpha.lean` imports cleanly in alphabetical order.
- **Verified (`2026-12-01`):**
  - `lake build PhyslibAlpha.Relativity.General.Riemann.Basic PhyslibAlpha.Relativity.General.Riemann.CoordinateMetric PhyslibAlpha.Relativity.General.Riemann.Christoffel PhyslibAlpha.Relativity.General.Riemann.CoordinateRiemann` succeeded (4419 jobs).
  - `lake exe module_doc_lint`: 0 issues in `PhyslibAlpha/Relativity/General/Riemann/*.lean`.
  - `python scripts/lint/required/lint-style.py`: 0 issues across all 4 files.
  - `python scripts/lint/required/alpha/alphaFileImports.py`: passed (all 860 `.lean` files imported).
  - `python scripts/lint/required/alpha/noAlphaImports.py`: passed.
  - `python scripts/lint/optional/check_references.py`: 0 issues in `Riemann` files.
  - `git diff --check`: clean.

---

## 1. Organization, Scope & Module Structure

- [x] **1.1 Move modules out of `Relativity/Tensors/` (`Organization: 1. Directory Organization`)**
  Moved to `PhyslibAlpha/Relativity/General/Riemann/` (matching `namespace GeneralRelativity`).

- [x] **1.2 Connect the two hierarchies (`Organization: 1.`, `Basic: 4. Contribute in small coherent steps`)**
  Connected via `CoordinateMetric.loweredRiemann`, `toRiemannTensor`, and `toRiemannTensorConst` in `CoordinateRiemann.lean`.

- [x] **1.3 Decide file granularity for `Flat.lean` and `RiemannFromData.lean` (`Basic: 6. Placement of lemmas`)**
  Merged `flat` / `flat_comp` into `Basic.lean` and `riemannOfConnection` into `CoordinateRiemann.lean`, yielding 4 cohesive files.

- [x] **1.4 Rename `Curvature.lean` to match what it defines (`Organization: 4. Name files after what they define`)**
  Renamed to `CoordinateRiemann.lean` inside `PhyslibAlpha/Relativity/General/Riemann/`.

- [x] **1.5 Introduce a core `structure` for coordinate curvature (`Organization: 2.`, `Basic: 5. Use structures`)**
  Added `CoordinateMetric` in `CoordinateMetric.lean` (`g`, `ginv`, `domain`, `symm`, `inv_left`, `inv_right`) and defined `christoffel`, `riemann`, `loweredRiemann`, and `toRiemannTensor` on `CoordinateMetric`.

- [x] **1.6 Rename `riemannFromData` to a physics-descriptive name (`Scope: 2. Declaration name recognition`)**
  Renamed to `riemannOfConnection` and added physics motivation in `CoordinateRiemann.lean`.

---

## 2. Reusable Foundations & API (`Basic`)

- [x] **2.1 Bridge `CoordinateMetric.riemann` to `RiemannTensor n` (`Basic: 2. Build reusable foundations`)**
  Added `loweredRiemann`, `loweredRiemann_skew_last`, `toRiemannTensor`, `loweredRiemann_const`, `toRiemannTensorConst`, and `toRiemannTensorConst_eq_flat` in `CoordinateRiemann.lean`. *(Proving pair symmetry and the first Bianchi identity from `C²` regularity is deferred so scope stays focused on the core Riemann tensor + algebraic bridge.)*

- [x] **2.2 Add core Christoffel and Riemann algebraic lemmas (`Basic: 2. Build reusable foundations`)**
  Added `CoordinateMetric.christoffel_symm`, `CoordinateMetric.christoffel_congr_nhds`, `riemannOfConnection_skew_last`, and `CoordinateMetric.riemann_skew_last`.

- [x] **2.3 Consolidate `riemann_eq_riemannFromData_of_eventuallyEq` and `riemann_of_christoffel_data` (`Basic: 2.`)**
  Consolidated into `CoordinateMetric.riemann_of_connection` and `CoordinateMetric.riemann_of_connection_eventuallyEq` requiring only the pointwise `hG` match and the two component partial derivatives at `(ρ, ν, σ)` and `(ρ, μ, σ)`.

- [x] **2.4 Simplify `christoffel_const` and `riemann_const` (`Basic: 2.`)**
  Dropped global matrix `G` and weakened constancy hypothesis to `hg : ∀ᶠ y in nhds x, C.g y = C.g x` in both `christoffel_const` and `riemann_const`.

- [ ] **2.5 Add/update `API-map.md` (`Basic: 3. Let API design and formalization inform each other`)** *(Intentionally deferred to keep scope strictly focused on the Riemann tensor without adding an `API-map.md`.)*

---

## 3. Proofs Polish (`Proofs`)

- [x] **3.1 Avoid unfolding `riemannFromData` (`Proofs: 3. Build API instead of unfolding definitions`)**
  Extended `riemannOfConnection_congr` to cover both `G` and `dG`; `riemann_of_connection` and `riemann_of_connection_eventuallyEq` rewrite via `riemann_eq_riemannOfConnection` and apply `riemannOfConnection_congr` directly.

- [x] **3.2 Prove `riemann_const` via connection-data API (`Proofs: 3. Build API instead of unfolding definitions`)**
  `CoordinateMetric.riemann_const` now rewrites via `riemann_of_connection_eventuallyEq` (zero `G` and `dG`) and `riemannOfConnection_zero`.

- [x] **3.3 Deduplicate constant-derivative helper steps (`Proofs: 4. Split the physics out of long proofs`)**
  Removed duplicated `h1`/`h2`/`h3` blocks in `riemann_const` via the unified `hc` neighborhood lemma and `riemann_of_connection_eventuallyEq`.

---

## 4. Documentation & Physics Terminology (`Documentation`, `Basic`)

- [x] **4.1 Fix `Basic.lean` summary and `skew_first` docstring (`Documentation: 1., 4.`, `Basic: 9.`)**
  `Basic.lean` now includes `flat` matching the summary, and `skew_first` uses direct physics wording (`last pair` consistently).

- [x] **4.2 Clean up `Christoffel.lean` prose and docstrings (`Documentation: 2., 4.`, `Basic: 10.`)**
  Replaced software jargon with physics phrasing, made `christoffel_formula`'s docstring self-contained, and explained `christoffel_diag` in prose without unexplained parameter names.

- [x] **4.3 Clean up `CoordinateRiemann.lean` prose, conventions, and docstrings (`Documentation: 1., 2.`, `Basic: 9.`)**
  Documented `[∇_μ, ∇_ν] V^ρ = R^ρ_{σμν} V^σ` and `R_{ρσμν} = g_{ρλ} R^λ_{σμν}` explicitly, replaced software jargon (`component API`, `derivative table`, `entry point`, `unfolding`), and explained `riemannOfConnection_congr` in physical terms.

- [x] **4.4 Trim `Flat` repetition (`Documentation: 3. Keep it clear and concise`)**
  Folded `flat` / `flat_comp` concisely into `Basic.lean` Section `A.2` without unsupported contraction claims.

- [x] **4.5 Clean up `riemannOfConnection` prose (`Documentation: 1., 2.`, `Basic: 10.`)**
  Rewrote section and declaration docs for `riemannOfConnection` in concise physics language.

---

## 5. References (`References`)

- [x] **5.1 Ensure open-access page-linked `[ref: Carroll1997]` in every file (`References: 4.`)**
  Included in all 4 files (`#page=58`, `#page=63`, `#page=72`).

- [x] **5.2 Fix `Carroll1997` subsection label in `Christoffel.lean` (`References: 2.`)**
  Removed `(Sec. 3.3)` and cited `Ch. 3, The Christoffel Connection (#page=63)`.

- [x] **5.3 Narrow chapter-only citations across all files (`References: 2.`)**
  Narrowed MTW (`Ch. 8, Sec. 8.4/8.5`, `Ch. 11, Sec. 11.4`, `Ch. 13, Sec. 13.1/13.5`) and O'Neill (`Ch. 3, Metric Tensors / The Levi-Civita Connection / Curvature`) citations alongside Wald (`Sec. 3.1` / `Sec. 3.2`).

---

## 6. Pre-PR Verification & Cleanup

- [x] **6.1 Stage/verify `PhyslibAlpha.lean` imports stay sorted & no `CodeSafety` / `Copyright` regressions**
- [ ] **6.2 Run full-repo build & commit-based linters:**
  - Already verified on the 4 new modules: `lake build` of all 4 modules, `module_doc_lint` (0 issues in Riemann files), `lint-style.py`, `alphaFileImports.py`, `noAlphaImports.py`, `check_references.py` (0 issues in Riemann files), `git diff --check`.
  - Remaining before PR (run on committed branch state):
    - `lake build` (full target)
    - `lake exe theorem_lint`
    - `lake exe runPhyslibAlphaLinters`
    - `./scripts/lint/required/lint-style.sh`
    - `./scripts/lint/required/alpha/alphaPythonLinters.sh`
- [ ] **6.3 Re-run `handbook-alignment` check before opening PR**
- [ ] **6.4 Delete `Task-List.md` (`git rm Task-List.md`) before merging PR — NEVER merge this file into `master`**
