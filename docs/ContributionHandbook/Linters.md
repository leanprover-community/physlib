# Linters

This page says exactly what each linter run on pull-requests checks, so you can check your own
changes before opening a pull-request. A pull-request cannot be merged until all of these pass.
How to run the linters locally, and the optional linters, are described in
[scripts/README.md](../../scripts/README.md).

## Contents

1. [What CI runs](#what-ci-runs)
2. [The build](#the-build)
3. [Line-based style](#line-based-style)
4. [Lean linters on declarations](#lean-linters-on-declarations)
5. [`theorem` and `lemma`](#theorem-and-lemma)
6. [Module documentation](#module-documentation)
7. [Imports](#imports)
8. [TODO tags](#todo-tags)
9. [The `pseudo` attribute](#the-pseudo-attribute)
10. [API maps](#api-maps)
11. [Auxiliary scripts](#auxiliary-scripts)
12. [Spelling](#spelling)

<a id="what-ci-runs"></a>

## 1. What CI runs

The workflow `.github/workflows/build.yml` has three jobs.

- **Lean based style linters**: builds `Physlib` (with `QuantumInfo`) and then runs
  `check_file_imports`, `check_dup_tags`, `pseudo_lint Physlib QuantumInfo`,
  `theorem_lint Physlib QuantumInfo`, `module_doc_lint`, `api_map_lint` and `runPhyslibLinters`.
  It then builds `PhyslibAlpha` and runs `runPhyslibAlphaLinters`, `theorem_lint PhyslibAlpha`,
  `pseudo_lint PhyslibAlpha`, `noAlphaImports`, `alphaFileImports`, `forMathlib_lint` and
  `auxillary_script_test`. Each is run as `lake exe <name>`.
- **Python based style linter**: runs `./scripts/lint/required/lint-style.sh` and
  `./scripts/lint/required/alpha/alphaPythonLinters.sh`.
- **Check for spelling errors**: runs `codespell`.

`lake exe lint_all` is not run by CI. It is a local shortcut which runs several of the checks
above in one go.

<a id="the-build"></a>

## 2. The build

CI builds with `lake build --iofail`, which fails if the build logs anything, so a pull-request
must build with no warnings and no output from commands such as `#eval` or `#check`. Check a
single file with `lake env lean <file>`. All three libraries are
built with `weak.says.verify=true`, so every `says` must still produce the tactic written after
it. `PhyslibAlpha` is also built with `weak.linter.style.multiGoal=true`, which warns when a
tactic acts on more than one goal without a focusing dot `·`.

<a id="line-based-style"></a>

## 3. Line-based style

`lint-style.sh` runs `lint-style.py` on the files in `Physlib/` and `QuantumInfo/`, except those
listed in `scripts/lint/exemptions/LinterExemption.txt`. `alphaPythonLinters.sh` runs the same
script on `PhyslibAlpha/`. It reads the committed files (`git ls-files`), so commit your changes
before running it locally. Each error has a code:

- `ERR_COP`: the file must start with a `/- … -/` comment containing `Copyright`, `Apache` and a
  line starting `Authors: `.
- `ERR_AUT`: the authors line must be `Authors: Name One, Name Two`, with no `and`, no double
  space and no full stop at the end.
- `ERR_MOD`: after the copyright comment only `module`, `public`, `meta`, `import` and `--`
  lines may come before the module docstring `/-!`.
- `ERR_LIN`: no line may be longer than 100 characters. Lines containing `http` or `#align`,
  and lines starting with `public import`, are exempt.
- `ERR_IND`: if the statement of a `def`, `lemma` or `theorem` continues onto a second line,
  that line is indented 4 spaces, or 2 if it starts with `| ` or the first line ends in `where`.
- `ERR_IBY`: `by` may not stand alone on a line, unless the previous line ends with `,` or
  `, fun … =>`.
- `ERR_DOT`: use `·`, not `.`, as the focusing dot, and do not leave a dot alone on a line.
- `ERR_SEM`: no space before `;`.
- `ERR_CLN`: no line may start with `:`. Put `:` and `:=` at the end of the line before.
- `ERR_ARR`: put a space after `←`.
- `ERR_NSP`: a line which is only `simp` must not be followed by another tactic at the same
  indentation (a non-terminal `simp`), unless that line contains `rfl`. Replace it by the
  `simp only [...]` that `simp?` suggests. Only a bare `simp` is checked.
- `ERR_OPT`: no `set_option` for options starting `pp`, `profiler` or `trace`.
- `ERR_TAC`: do not import `Mathlib.Tactic` as a whole.
- `ERR_WIN` and `ERR_TWS`: no Windows line endings and no trailing whitespace.
- `ERR_NUM_LIN`: a file longer than 1500 lines must be split, unless it has an entry in
  `scripts/lint/exemptions/style-exceptions.txt`.
- `ERR_ERW`: no `erw`, in `PhyslibAlpha` too; see
  [Avoid change and erw](Proofs.md#avoid-change-and-erw). A file which used `erw` when this
  check was added has an entry in
  `scripts/lint/exemptions/style-exceptions.txt` giving its count. The count must match, so the
  file fails if it uses more, and also if it uses fewer until the entry is lowered (or removed at
  zero). The allowance therefore only goes down.

Both scripts also fail if a `.lean` file has the executable bit set, or if two files in the
repository have names which differ only in upper and lower case.

<a id="lean-linters-on-declarations"></a>

## 4. Lean linters on declarations

`runPhyslibLinters` (for `Physlib` and `QuantumInfo`) and `runPhyslibAlphaLinters` (for
`PhyslibAlpha`) run the environment linters of Batteries and Mathlib on every declaration:

- `docBlame`: every `def`, `inductive`, `structure` and `class`, and every field of a structure
  which is not a proposition, needs a doc-string. Instances, lemmas and `private` declarations
  are not checked.
- `simpNF`: the left-hand side of a `@[simp]` lemma must be in simp-normal form, and the lemma
  must not be provable by `simp` from other simp lemmas.
- `simpComm`: a `@[simp]` lemma must not be a commutativity lemma, which would loop.
- `unusedArguments`: no hypothesis or argument may be unused.
- `unusedHavesSuffices`: no unused `have` or `suffices` in a term-mode proof.
- `defsWithUnderscore`: definition names must not contain underscores (they are
  `lowerCamelCase`). Physlib exempts names Lean generates itself and informal results.
- `checkType`, `deprecatedNoSince`, `impossibleInstance`, `nonClassInstance`,
  `structureInType`, `subsetDotNotationLinter`, `synTaut`, `tacticAlt` and `tacticDocs`:
  the remaining checks of the same set, on types, deprecations, instances, `⊆` notation,
  syntactic tautologies and tactic documentation.

Declarations in files listed in `scripts/lint/exemptions/LinterExemption.txt` are skipped.

<a id="theorem-and-lemma"></a>

## 5. `theorem` and `lemma`

`theorem_lint` checks that the keyword `theorem` is used exactly for the results listed in
`scripts/lint/exemptions/Theorems.txt`, in the section for their library. Every other result
must use `lemma`. Every `theorem` must have a doc-string. To add a `theorem`, add its fully
qualified name to that file.

<a id="module-documentation"></a>

## 6. Module documentation

`module_doc_lint` checks the headings of the module documentation (`/-! … -/` blocks) of every
file in `Physlib`, `QuantumInfo` and `PhyslibAlpha`. The structure it requires is described in
[Documentation](Documentation.md#module-documentation-structure). It reads the source
files, so it does not need a build. Files listed in
`scripts/lint/exemptions/module_doc_no_lint.txt` are not checked, and new files may not be added
to that list.

<a id="imports"></a>

## 7. Imports

- `check_file_imports`: `Physlib.lean` and `QuantumInfo.lean` import every file of their
  library, and their imports are sorted.
- `alphaFileImports`: `PhyslibAlpha.lean` has a line containing `import` for every file in
  `PhyslibAlpha/`. A file which does not build may be commented out there, but its line must stay.
- `noAlphaImports`: no file in `Physlib/` or `QuantumInfo/` imports a file from `PhyslibAlpha/`.
- `forMathlib_lint`: no file in `Physlib/Mathematics/ForMathlib/` or
  `PhyslibAlpha/Mathematics/ForMathlib/` imports a file of `Physlib`, `PhyslibAlpha` or
  `QuantumInfo` from outside these two directories, and every file in them is imported, directly
  or through other `ForMathlib` files, by a file outside them (library root files such as
  `Physlib.lean` do not count).

<a id="todo-tags"></a>

## 8. TODO tags

`check_dup_tags` checks that no two `TODO` items, informal results or semiformal results in
`Physlib` and `QuantumInfo` share the same tag.

<a id="the-pseudo-attribute"></a>

## 9. The `pseudo` attribute

`pseudo_lint` checks that a declaration is marked `@[pseudo]` exactly when it depends on the
axiom `Lean.ofReduceBool` (for example through `native_decide`).

<a id="api-maps"></a>

## 10. API maps

`api_map_lint` checks every `API-map.md` against [docs/API_MAP_GUIDE.md](../API_MAP_GUIDE.md):
the headings, that each citation `[n]` in the prose has an entry in `## Lean References` and the
other way around, that links only appear in `## References`, and that every cited declaration is
in the file it is attributed to.

<a id="auxiliary-scripts"></a>

## 11. Auxiliary scripts

`auxillary_script_test` runs the scripts which generate the website data (`make_tag`,
`TODO_to_yml`, `stats`, `informal` and `api_map_index`). One of them imports `Physlib`,
`QuantumInfo` and `PhyslibAlpha` together, so this fails if a declaration in one library has the
same name as a declaration in another.

<a id="spelling"></a>

## 12. Spelling

`codespell` checks every file in the repository, except
`scripts/lint/exemptions/spellingWords.txt` and `scripts/lint/exemptions/physlibNoShake.json`,
for common misspellings. It also reads identifiers, so a short hypothesis name which happens
to be a common misspelling of an English word is flagged; rename the hypothesis. Words to
ignore are listed in `.codespellignore`.
