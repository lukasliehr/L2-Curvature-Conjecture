# Formalization handoff

The root imports 88 modules including the root and contains 1,691 audited
declarations. The ledger records 42 complete labels and 13 partial labels.
Neither main theorem has been formalized. See [the build instructions](README.md)
for reproduction. All paths below are relative to `LeanCode/` unless stated otherwise.

## Resume in schedule order

1. Run `git status --short` and `python3 scripts/check.py`. Use the first
   non-verified line of [ledger.tsv](ledger.tsv) together with
   `python3 ../review/review.py unit LABEL` and `refs LABEL`.
2. Entries 1–27 are checked, including the full [factor-three calculation](docs/arrays.md),
   [one-sided sphere inequality](Curvature/Angular/Upper.lean), Euclidean
   polar density and shortest arcs. Use the actual tangent inclusion in
   `Curvature/Angular/Arc/Differential.lean` for the sphere differential.
   Continue with the sphere inverse, chord bounds and area Jacobian at
   entries 28, 29 and 31. The determinant and frame results at 30 are ready.
   The [transported mask](Curvature/Angular/CrossMask.lean) at 32 takes the
   Borel change of variables as a hypothesis as in TeX.
3. Entry 33 is checked. Next prove the within-interval calculus at 34 and 39
   and the shrinking cone argument through 46. Entries 35 and 38 are checked.
   [Sobolev notes](docs/sobolev.md) and [measure notes](docs/measure.md)
   describe the class and integration conventions.
4. See [geometry notes](docs/geometry.md) for what the local calculations
   supply and what still needs to be proved globally. Check partial rows
   before relying on them.

## Shared conventions

* Use the actual real interval subtype for time and `ℝ≥0∞` for sizes.
  `firstLoss` works with a nonuniform right-hand extension and an attained
  terminal time. A singleton has no intrinsic time jet. Keep the extension
  from its parent slab. See `Geometry/CapJets.lean`.
* Use Euclidean spaces with `Fin d` coordinates. Distinguish the spacetime
  tangent fibre at a leaf point from the leaf tangent fibre. Prepend the
  newest derivative direction. Explicit components on `Fin 4` are for a
  chosen frame. Their ordinary function-space norm is not the observer norm.
* Keep measures explicit. Work with `MemLp` representatives or `Lp` classes
  as appropriate. Pass between completed and Borel measures using
  `Measure/Completion.lean`. Ordinary Bochner integration requires a complete
  target. Extend operators from a dense core before applying them to classes.
* For first-linear complex pairings reverse mathlib's two inner product
  arguments. The Sobolev weight has square `1 + 4π²‖ξ‖²`. A norm-equivalence
  result alone does not give the required normalization.

## Main statements

Keep the carrier universes arbitrary. Choose time, low bound and the entire
positive sequence of higher constants before the carriers and data. For
`thm:given-development` bound the given interval intersected with the low
time window. Assume only the single requested initial order for each higher
estimate. No extension of the interval is available. For `thm:main` require
all intrinsic initial orders and construct one solution through the closed
cap, with one compact end core and the labelled comparison. Keep the two
proof routes independent. Both statements and all their outstanding
geometric and analytic inputs remain in the blueprint.
