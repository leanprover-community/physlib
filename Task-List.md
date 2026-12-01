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
- **Handbook reports (scratch):**
  - `v1` (`2026-12-01`): `handbook-riemann-v1/report.md`
  - `v2` (`2026-12-01`, `b164caeb`): `handbook-riemann-v2/report.md`
  - `v3` (`2026-12-01`, `5a9b0dc9`): `handbook-riemann-v3/report.md`
- **Current files in scope (v4 iteration, uncommitted):**
  - `PhyslibAlpha.lean` *(modified — 7 public imports)*
  - `PhyslibAlpha/Relativity/General/RiemannOfConnection.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Basic.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Christoffel.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/CovariantRiemann.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/Basic.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/ToRiemannTensor.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/API-map.md`
- **Score history:**
  - `v1`: Basic `3/5` *(10)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(10)* | Organization `2/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(3)* | Scope `4/5` *(1)* — **31 suggestions**
  - `v2` (`b164caeb`): Basic `3/5` *(7)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `4/5` *(7)* | Organization `3/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(1)* | Scope `4/5` *(4)* — **25 suggestions**
  - `v3` (`5a9b0dc9`): Basic `4/5` *(6)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(8)* | Organization `3/5` *(4)* | Proofs `4/5` *(2)* | References `4/5` *(2)* | Scope `4/5` *(3)* — **25 suggestions**

---

## Session status

- **Completed `v3` audit (`2026-12-01`):** `Basic` improved to `4/5` (`Proofs`, `References`, `Scope` at `4/5`; `CodeSafety` and `CopyrightAndAuthors` at `5/5`).
- **Completed `v4` polish iteration (`2026-12-01`, uncommitted):**
  - Addressed all 25 `v3` suggestions across `Organization`, `Documentation`, `Basic`, `Proofs`, `References`, and `Scope`.
  - Checked open [PR #968](https://github.com/leanprover-community/physlib/pull/968) (`feat(Pseudo-Riemannian/Lorentzian): major refactor / add Lorentzian metric`) for Task 2: operates strictly at the coordinate-free bundle/manifold layer (`PseudoInnerProductSpace`, `IsLorentzian`, `LeviCivita`), does not define Christoffel symbols or curvature tensors, and stays out of scope (`[TODO]` in `API-map.md`).
  - **Verified (`2026-12-01`):**
    - `lake build` on all 7 modules passed (4811 jobs).
    - `lake exe api_map_lint` passed (`PhyslibAlpha/Relativity/General/Riemann/API-map.md`: `11 done, 2 TODO, 53 names ok, 0 need-Lean`).
    - `lint-style.py` passed on all 7 `.lean` files (0 issues).
    - `alphaFileImports.py` passed (all 863 `.lean` files imported in `PhyslibAlpha.lean`).
    - `noAlphaImports.py` passed.
    - `module_doc_lint` and `check_references.py`: 0 issues in `CoordinateMetric` / `Riemann`.
    - `git diff --check`: clean.

---

## 1. v4 Organization (`Organization: 1., 3., 4.`)

- [x] **1.1 Move `RiemannOfConnection.lean` out of `CoordinateMetric/`**
  Moved to `PhyslibAlpha/Relativity/General/RiemannOfConnection.lean`, since it never imports or depends on `CoordinateMetric`.
- [x] **1.2 Split `CovariantRiemann` and the `RiemannTensor` bridge by dependency hierarchy**
  - Moved `CoordinateMetric.covariantRiemann` and its component lemmas into `PhyslibAlpha/Relativity/General/CoordinateMetric/CovariantRiemann.lean`.
  - Created dedicated `PhyslibAlpha/Relativity/General/Riemann/ToRiemannTensor.lean` for `toRiemannTensorOfC2`, `toRiemannTensor`, and `toRiemannTensorOfLocallyConst`.

---

## 2. v4 Reusable Foundations, Scope Names & Proofs (`Basic`, `Proofs`, `Scope`)

- [x] **2.1 Add `CoordinateMetric.christoffel_differentiableAt` (`Basic: 2.`)**
  Derived `DifferentiableAt ℝ (fun y => C.christoffel y k i j) x` in `Christoffel.lean` from `hgC2` and differentiability of `C.ginv`.
- [x] **2.2 Use standard physics declaration names (`Scope: 2.`)**
  - Renamed `bianchi` → `first_bianchi` (and `riemann_bianchi` → `riemann_first_bianchi`, `covariantRiemann_bianchi` → `covariantRiemann_first_bianchi`).
  - Renamed `coordDeriv_g_eq` → `metric_compatibility` and `coordDeriv_g_eq_nhds` → `metric_compatibility_nhds`.
  - Renamed `toRiemannTensorOfContDiff` → `toRiemannTensorOfC2` and explained why `toRiemannTensor` exists separately.
- [x] **2.3 Refactor `CovariantRiemann.lean` proofs (`Basic: 7.`, `Proofs: 4.`)**
  - Inlined `sum_swap` and `sum_cross` locally inside `covariantRiemann_add_swap_eq_comm` (removing stray private math lemmas).
  - Factored the repeated `hm1`/`hm2` expansion inside `coordDeriv_coordDeriv_g` into one shared `have hm` helper.
  - Extracted `covariantRiemann_add_swap_eq_comm` so `covariantRiemann_skew_first` reduces to 4 lines applying `coordDeriv_comm`.

---

## 3. v4 Documentation & References (`Documentation`, `Basic`, `References`)

- [x] **3.1 Remove Lean-implementation phrasing and unexplained variables (`Documentation: 1., 2., 3., 4.`, `Basic: 3., 9., 10.`)**
  - `CoordinateMetric/Basic.lean`: moved Lean-engineering details (subtypes, `Matrix.inv`, `minkowskiMatrix`) from `CoordinateMetric`'s docstring into a `--` comment; removed dangling `x` in field docstrings.
  - `RiemannOfConnection.lean`: rewrote docstring purely in physics terms without duplicating Section A prose.
  - `Christoffel.lean` & `Riemann.lean`: noted totality/regular-domain interpretation on `christoffel` and `riemann`; fixed declarative `riemann_eq_riemannOfConnection` and tightened `riemann_of_connection_eventuallyEq` docstrings.
  - `Riemann/Basic.lean`: rewrote Section A prose around physical interdependence of Riemann symmetries, trimmed redundant `bianchi` explanation on `RiemannTensor`, clarified `swap_mixed` (`R_{ijkl} = R_{jilk}`), and removed unexplained variables from `flat_comp`.
  - `CovariantRiemann.lean` & `ToRiemannTensor.lean`: replaced `"on an open neighborhood of the regular domain"` with `"in the interior of the regular domain"`, dropped `"unconditional"`, and wrote a clear physics progression story across `toRiemannTensor*`.
  - `API-map.md`: replaced `"locally flat backgrounds"` with `"locally constant metrics"` and clarified `"vanishing identically around points where the metric is locally constant"`.
- [x] **3.2 Fix Carroll (1997) page links (`References: 5.`)**
  - `CoordinateMetric/Basic.lean`: updated Carroll (1997) citation to `Ch. 2, The Metric Again (https://arxiv.org/pdf/gr-qc/9712019#page=48)`.
  - `Riemann/API-map.md`: linked Carroll (1997) directly to the arXiv PDF anchors for Ch. 2 and Ch. 3 (`#page=48`, `#page=63`, `#page=72`).

---

## 4. Build, Linters & Pre-Merge Verification

- [x] **4.1 Build all 7 modules with `lake build` (4811 jobs)**
- [x] **4.2 Verify linters (`api_map_lint`, `lint-style.py`, `alphaFileImports.py`, `noAlphaImports.py`, `module_doc_lint`, `check_references.py`, `git diff --check`)**
- [ ] **4.3 Commit v4 changes, verify commit-based linters, and re-run `handbook-alignment` (`v4`)**
- [ ] **4.4 Delete `Task-List.md` (`git rm Task-List.md`) before merging PR — NEVER merge this file into `master`**
