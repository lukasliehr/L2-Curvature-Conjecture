# Lean formalization of the bounded curvature theorems

This is a work in progress. Both main theorems are open. The statements in
[Part 1](../part01.tex) and the [formalization order](../review/third-assessment.md#formalization-order)
govern the translation. Start with the [handoff](HANDOFF.md) and [ledger](ledger.tsv).
For a new Codex session, see the [restart instructions and prompt](RESUME.md).
The configured Xeonhetzner checkout uses [Worldstream](WORLDSTREAM.md)
for all Lean commands, including verification. The local instructions below
also describe the checks performed on the builder.

## Reproduce the checks

Run these commands from this directory with Elan, Git and Python 3.10 or later.
Lake uses the committed manifest. The first run downloads the pinned dependencies.

```sh
lean --version
lake exe cache get
python3 scripts/check.py
```

Lean is pinned to 4.32.1 and mathlib to
`520045ab14e26149ee970e2e617ca04b09bde5d6`. Use `lake build` for incremental
compilation and `lake build Curvature.Bootstrap.FirstLoss` for a single module.
Do not update dependencies during ordinary verification.

The check builds [Curvature.lean](Curvature.lean), compares the installed revisions
with the manifest, and runs Lean's kernel replay tool on the project. The separate
[Audit.lean](scripts/Audit.lean) checks every declaration of every imported project
module by module of origin, including private helpers and generated declarations.
It rejects project axioms and any transitive axiom outside `propext`,
`Classical.choice` and `Quot.sound`. This includes the axiom emitted by an
unfinished proof. Kernel replay uses the same Lean installation and relies on
the pinned imports.

### Incremental verification

Lake reuses the compiled `.olean` files in `.lake/`. The number of Lake jobs
includes cached results. During development, run the following command
to reuse successful kernel replays as well.

```sh
python3 scripts/check.py --incremental
```

This still runs the build, pin checks, whole-project transitive axiom audit,
source coverage check and ledger comparison. The first run without a cache
performs full replay. Later runs compare hashes of the local project
`.olean` files, including private and server parts, and Lake's dependency
hash for each module. This covers source changes and the transitive imports
recorded in Lake's build trace. Changes to the checker script, manifest,
toolchain pin or Lake configuration invalidate the cache too.

The pinned `leanchecker` accepts module prefixes. Selecting a changed module
also replays any modules below its prefix. Import-only modules have no
declarations to replay. The cache in `.lake/build/curvature-replay.json`
is local and disposable. Use the default `python3 scripts/check.py` for
a full replay independent of that cache at milestones and before handoff.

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
  actual module and transitive axiom set. The last column follows types and
  bodies through unlabelled helpers to the next mapped declarations on each
  path. A dash denotes an empty list. Full direct edges, including internal
  and generated declarations, are written locally to
  `.lake/build/curvature-audit.json`. For the separate TeX dependency graph use
  `python3 ../review/review.py refs LABEL`.
* Add a module to the import graph, update the corresponding ledger rows with
  space-separated qualified names, and run `python3 scripts/check.py --record`.
  Inspect the diff, then run `python3 scripts/check.py`. During concurrent
  drafting, `--imports-only` allows extra source files outside the root's
  import graph. The default check rejects such files.

Keep every source and scratch file under this directory. Use `.lake/` for
discardable experiments. Include the TeX label in the source docstring.
