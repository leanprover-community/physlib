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
- **Handbook reports (scratch):**
  - `v1` (`2026-12-01`, initial 5 files): `handbook-riemann-v1/report.md`
  - `v2` (`2026-12-01`, commit `b164caeb`): `handbook-riemann-v2/report.md`
- **Current files in scope (v3 refactor + `2.5` + `2.6`, uncommitted):**
  - `PhyslibAlpha.lean` *(modified — adds 6 `CoordinateMetric.*` + `Riemann.*` public imports)*
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Basic.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Christoffel.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/RiemannOfConnection.lean`
  - `PhyslibAlpha/Relativity/General/CoordinateMetric/Riemann.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/Basic.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/CovariantRiemann.lean`
  - `PhyslibAlpha/Relativity/General/Riemann/API-map.md`
- **Score history:**
  - `v1`: Basic `3/5` *(10)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `3/5` *(10)* | Organization `2/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(3)* | Scope `4/5` *(1)* — **31 suggestions**
  - `v2` (`b164caeb`): Basic `3/5` *(7)* | CodeSafety `5/5` | CopyrightAndAuthors `5/5` | Documentation `4/5` *(7)* | Organization `3/5` *(4)* | Proofs `4/5` *(3)* | References `4/5` *(1)* | Scope `4/5` *(4)* — **25 suggestions**

---

## Session status

- **Completed `v2` audit (`2026-12-01`):** Reduced total handbook suggestions from 31 (`v1`) to 25 (`v2`) and raised `Documentation` (`3 → 4`) and `Organization` (`2 → 3`).
- **Completed `v3` refactor + Task `2.5` + Task `2.6` (`2026-12-01`, uncommitted):**
  - Reorganized into 6 single-definition modules aligned with the dependency hierarchy (`CoordinateMetric/{Basic,Christoffel,RiemannOfConnection,Riemann}.lean` and `Riemann/{Basic,CovariantRiemann}.lean`) plus `PhyslibAlpha/Relativity/General/Riemann/API-map.md`.
  - Added global skill `physlib-handbook-authoring` at `~/.gemini/config/skills/physlib-handbook-authoring/SKILL.md`.
  - **Verified (`2026-12-01`):**
    - `lake build` on all 6 modules passed (4809 jobs).
    - `lake exe api_map_lint` passed (`PhyslibAlpha/Relativity/General/Riemann/API-map.md`: `10 done, 2 TODO, 51 names ok, 0 need-Lean`).
    - `lint-style.py` passed on all 6 `.lean` files (0 issues).
    - `alphaFileImports.py` passed (all 862 `.lean` files imported in `PhyslibAlpha.lean`).
    - `noAlphaImports.py` passed.
    - `module_doc_lint` and `check_references.py`: 0 issues in `CoordinateMetric` / `Riemann`.
    - `git diff --check`: clean.

---

## 1. v3 Organization & Naming (`Organization`, `Scope`, `Basic`)

- [x] **1.1 Move upstream metric & connection modules out of `Riemann/` (`Organization: 1.`)**
  Moved to `PhyslibAlpha/Relativity/General/CoordinateMetric/{Basic,Christoffel}.lean` so `Riemann/` only houses `RiemannTensor` (`Basic.lean`) and the metric-lowering bridge (`CovariantRiemann.lean`).

- [x] **1.2 Split `CoordinateRiemann.lean` into single-definition files (`Organization: 3., 4.`)**
  Split into `CoordinateMetric/RiemannOfConnection.lean` (`riemannOfConnection`), `CoordinateMetric/Riemann.lean` (`CoordinateMetric.riemann`), and `Riemann/CovariantRiemann.lean` (`CoordinateMetric.covariantRiemann` & `toRiemannTensor`).

- [x] **1.3 Physics-descriptive bridge names (`Scope: 2.`)**
  Renamed `loweredRiemann` → `covariantRiemann` and `toRiemannTensorConst` → `toRiemannTensorOfLocallyConst`, and added purpose explanations directly in the docstrings of `CoordinateMetric`, `riemannOfConnection`, and `toRiemannTensorOfLocallyConst`.

---

## 2. v3 Reusable Foundations & Proofs (`Basic`, `Proofs`)

- [x] **2.1 Add `CoordinateMetric` API lemmas (`Basic: 2.`)**
  Added `ofInvLeft`, `ginv_symm`, `sum_g_mul_ginv`, and `sum_ginv_mul_g` in `CoordinateMetric/Basic.lean`.

- [x] **2.2 Add `RiemannTensor.ofSkew` constructor (`Basic: 2.`)**
  Added `RiemannTensor.ofSkew` in `Riemann/Basic.lean` deriving `pair_symm` from `skew_first`, `skew_last`, and `bianchi`.

- [x] **2.3 Extract `christoffel_eventuallyEq_zero_of_const` (`Basic: 6.`, `Proofs: 4.`)**
  Extracted out of `riemann_const` into `CoordinateMetric/Christoffel.lean` next to `christoffel_const`, and moved `covariantRiemann_const` right next to `covariantRiemann_skew_last`.

- [x] **2.4 Avoid definition unfolding in `RiemannOfConnection` and `CovariantRiemann` (`Proofs: 3.`)**
  Rewrote `riemannOfConnection_congr` and `riemannOfConnection_zero` via `riemannOfConnection_formula`; added `covariantRiemann_formula`, `@[simp] toRiemannTensor_comp`, and `@[simp] toRiemannTensorOfLocallyConst_comp`.

- [x] **2.5 Prove `C²` + `domain` geometric Riemann symmetries (`Basic: 2.`)**
  Added `sum_christoffel_mul_g`, `coordDeriv_g_eq`, and `coordDeriv_g_eq_nhds` in `Christoffel.lean`, unconditional `riemann_bianchi` in `Riemann.lean`, and `covariantRiemann_bianchi`, `covariantRiemann_skew_first`, `toRiemannTensorOfContDiff`, `toRiemannTensorOfContDiff_comp`, and `covariantRiemann_pair_symm` in `CovariantRiemann.lean`.

- [x] **2.6 Add/update `API-map.md` (`Basic: 3.`)**
  Added `PhyslibAlpha/Relativity/General/Riemann/API-map.md` (`lake exe api_map_lint`: `10 done, 2 TODO, 51 names ok, 0 need-Lean`).

---

## 3. v3 Documentation & References (`Documentation`, `Basic`, `References`)

- [x] **3.1 Clean Lean jargon and unexplained symbols in docs (`Documentation: 1., 2., 3., 4.`, `Basic: 9., 10.`)**
  - Moved `CoordinateMetric` design rationale out of Overview into `CoordinateMetric`'s docstring (explaining total fields + `domain` + explicit `ginv` + `CoordDeriv`/`MinkowskiMatrix`).
  - Explained in `Riemann/Basic.lean` why `(skew_last, pair_symm, bianchi)` are primitive vs `ofSkew`; replaced `Fin n` prose with "in `n` dimensions"; rephrased `ext` docstring.
  - Used `g^{kl}` / `∂_μ g_{ij}` in `Christoffel.lean`, tightened `christoffel_diag`, made `Riemann.lean` docstrings declarative, and removed bare free parameter names (`C`, `G`, `dG`, `x`).

- [x] **3.2 Fix Wald reference in `CoordinateMetric/Basic.lean` (`References: 2.`)**
  Updated `Ch. 3, Sec. 3.1` → `Ch. 2, Sec. 2.3`.

---

## 4. Build, Linters & Pre-Merge Cleanup

- [x] **4.1 Fix `CoordinateMetric/Basic.lean` and verify `lake build` on all 6 modules**
- [x] **4.2 Verify linters on final v3 state (`api_map_lint`, `lint-style.py`, `alphaFileImports.py`, `noAlphaImports.py`, `module_doc_lint`, `check_references.py`, `git diff --check`)**
- [ ] **4.3 Commit v3 changes, run full `lake build` + commit-based linters (`theorem_lint`, `runPhyslibAlphaLinters`, `lint-style.sh`, `alphaPythonLinters.sh`), and run `v3` `handbook-alignment` check**
- [ ] **4.4 Delete `Task-List.md` (`git rm Task-List.md`) before merging PR — NEVER merge this file into `master`**
