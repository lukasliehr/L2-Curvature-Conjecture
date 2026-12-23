# Lean formalization of the bounded curvature theorems

Both main theorems are proved, [thm:main](Curvature/Final/Continuation/MainResult.lean) as `Curvature.Final.main_theorem` and
[thm:given-development](Curvature/Final/Continuation/GivenResult.lean) as `Curvature.Final.given_development`. The statement for
readers is [Showcase.lean](Showcase.lean), see [below](#the-statement-for-readers). The full kernel replay
of all 11,990 modules and of both showcase files has passed. The statements in
[Part 1](../part01.tex) and the [formalization order](../review/third-assessment.md#formalization-order)
govern the translation. Start with the [handoff](HANDOFF.md) and [ledger](ledger.tsv).
For a new Codex session, see the [restart instructions and prompt](RESUME.md).
The configured Xeonhetzner checkout uses [Worldstream](WORLDSTREAM.md)
for all Lean commands, including verification. The local instructions below
also describe the checks performed on the builder.

## The statement for readers

[Showcase.lean](Showcase.lean) imports only mathlib and defines everything else that the two
theorems need. The proofs are `sorry` in this file. [Showcase_WithProofs.lean](Showcase_WithProofs.lean)
has the same definitions and statements, the proofs from the library and a
section that identifies the definitions with their copy in the library.

```sh
lake build Showcase Showcase_WithProofs
CURVATURE_AXIOMS=1 lake env lean scripts/Compare.lean
```

[Compare.lean](scripts/Compare.lean) requires that every definition and both statements agree in
the two files. With the variable it also collects the axioms of both proofs from
their terms and accepts only `propext`, `Classical.choice` and `Quot.sound`.
[The notes](docs/showcase.md) list the theorems behind the correspondence.

## Reproduce the checks

Run these commands from this directory with Elan, Git and Python 3.10 or later.
Lake uses the committed manifest. The first run downloads the pinned dependencies.

```sh
lean --version
lake exe cache get
python3 scripts/check.py --checkpoint
```

Lean is pinned to 4.32.1 and mathlib to
`520045ab14e26149ee970e2e617ca04b09bde5d6`. Use `lake build` for incremental
compilation and `lake build Curvature.Bootstrap.FirstLoss` for a single module.
Do not update dependencies during ordinary verification.

The checkpoint builds [Curvature.lean](Curvature.lean) with Lake, compares
the installed revisions with the manifest, verifies that every project
source is integrated and checks the ledger against the schedule.
[Dependencies.lean](scripts/Dependencies.lean) reads project declarations
in parallel groups and records their direct project references in import
order. It includes private helpers and generated declarations. The checkpoint
also builds and compares the two showcase files.

### Incremental verification

During development build the edited modules. Lake reuses the compiled
imports in `.lake/`. The number of jobs includes cached results.
For a checkpoint run `python3 scripts/check.py --checkpoint` once,
then inspect the report and run the local summary. No separate replay,
second comparison or axiom audit is part of this workflow. The proof
requirements in [AGENTS.md](../AGENTS.md) still apply. Review the
mathematical content and every substantive TeX correction.

Use `python3 scripts/check.py` for the full kernel replay of the library
and both showcase files. It also checks the axioms of both theorems and
compares the saved dependency report. The replay runs one checker on each of
three quarters of the cores, or as many as `CURVATURE_REPLAY_JOBS` says, and requires
that they check every module exactly once. The optional `--incremental` replay uses cached hashes of the
project artifacts, toolchain, Lake configuration, manifest and checker
sources. The cache in `.lake/build/curvature-replay.json` is disposable.

## Read coverage

`python3 scripts/check.py --summary` prints the last recorded label counts and
the first unfinished entry without building. The percentage counts verified
labels divided by all scheduled labels. Partial labels contribute zero. A short
definition and a long theorem have equal weight, so this is not a time estimate.

## Maintain the correspondence

* [ledger.tsv](ledger.tsv) follows [order.tsv](../review/order.tsv) exactly. An
  `open` row has no formal result claimed. A `partial` row names proved fragments
  and records the remaining work. A `verified` row is a human assessment that
  the checked declarations cover the mathematical unit. This includes definitions
  and background remarks. The check cannot establish correspondence to TeX.
* [verified.tsv](verified.tsv) is generated. It records each mapped declaration's
  actual module. The last column follows types and
  bodies through unlabelled helpers to the next mapped declarations on each
  path. A dash denotes an empty list. Full direct edges, including internal
  and generated declarations, are written locally to
  `.lake/build/curvature-dependencies.json`. For the separate TeX dependency graph use
  `python3 ../review/review.py refs LABEL`.
* Add a module to the import graph, update the corresponding ledger rows with
  space-separated qualified names, and run `python3 scripts/check.py --checkpoint`.
  Inspect the diff. The checkpoint rejects files outside the root import
  graph. A partial label contributes zero even if its proved fragments
  are already included in the report.

Keep every source and scratch file under this directory. Use `.lake/` for
discardable experiments. Include the TeX label in the source docstring.
