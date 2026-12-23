# lean-sourcecheck

Source-level verification companion to [`lean-bincheck`](https://github.com/leanplusplus/lean-bincheck):

- **Robot-friendly CLI** (all commands support `--json`): proof/declaration/axiom/dependency inspection, multi-language LOC & CRAP (`crap/`, bundled `clocrap`), and Lean 4 AST branch coverage, Cognitive CRAP, mutation testing, & fuzzing (`cov/`, bundled `leancov`).
- **Pure-Lean GUI (`app/`)**: built with [LeanNative](https://github.com/LeanNative/leannative) (Mac Catalyst, zero Swift, zero TUI), formally checked with `LeanNative.Spec` (`SourceCheckApp.Spec`, zero `sorry`).

## Build

```bash
./bin/lean-sourcecheck build
```

This builds `crap/` (`clocrap`), `cov/` (`leancov`), the root `sourcecheck` CLI, and the `app/` LeanNative GUI package (`SourceCheckApp`, `ios-project`, `sourcecheck-app-test`).

## CLI (for robots & CI)

```bash
# Inside any built Lean 4 project (`lake build`):
lean-sourcecheck index --json
lean-sourcecheck show My.Decl --json
lean-sourcecheck tree My.Decl --depth 3 --json
lean-sourcecheck axioms --strict --json
lean-sourcecheck trust-points --json
lean-sourcecheck trust-points My.Entry --project-only --strict --json

# Multi-language LOC & CRAP:
lean-sourcecheck crap --json --lcov lcov.info .

# Lean 4 branch coverage, Cognitive CRAP, and AST mutation testing:
lean-sourcecheck cov --version

# Unified snapshot combining index + clocrap + leancov:
lean-sourcecheck snapshot /path/to/project --out snapshot.json
lean-sourcecheck summary snapshot.json --json
lean-sourcecheck query snapshot.json --kind theorem --search sound --json
lean-sourcecheck query snapshot.json --over-threshold --json
```

`SourceCheck/Inspect.lean` imports only `Lean`, so it runs against whatever Lean toolchain the target project pins with zero edits to that project's `lakefile` or imports.

## GUI (LeanNative, Mac Catalyst)

```bash
lean-sourcecheck gui /path/to/project
```

Explores the unified `Snapshot` JSON across five tabs (**Overview**, **Explore**, **Axioms**, **CRAP & Coverage**, and **Trust Points**) with clickable declaration navigation through dependencies, dependents, and trust-point witness paths. `SourceCheckApp.Spec` proves `tab < 5`, `kindFilter < 5`, `trustCategoryFilter < 6`, and connects `auditClean` directly to `IndexSnapshot.sorries.isEmpty ∧ IndexSnapshot.nonStandardAxiomDecls.isEmpty`.

## License

Licensed under **GNU AGPL-3.0-or-later** (`LICENSE`). All code in `SourceCheck/` and `app/` is original; `crap/` and `cov/` are bundled from [`leanplusplus/clocrap`](https://github.com/leanplusplus/clocrap) and [`leanplusplus/leancov`](https://github.com/leanplusplus/leancov).
