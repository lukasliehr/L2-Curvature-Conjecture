# Formalization handoff

The root imports 34 modules including the root and contains 834 audited
declarations. The ledger records 22 complete labels and 13 partial labels.
Neither main theorem has been formalized. See [the build instructions](README.md)
for reproduction. All paths below are relative to `LeanCode/` unless stated otherwise.

## Resume in schedule order

1. Run `git status --short` and `python3 scripts/check.py`. Use the first
   non-verified line of [ledger.tsv](ledger.tsv) together with
   `python3 ../review/review.py unit LABEL` and `refs LABEL`.
2. Entries 1–16 are checked, including the full [factor-three calculation](docs/arrays.md)
   and the sphere measure and product bounds. In 17–23 use the angular types
   in `Curvature/Angular/Sphere.lean` and `Forms.lean`. Use `MemLp X 2 σ`,
   `Tangent X`, `lpNorm X 2 σ` for representatives. Keep the final estimate
   one-sided. The separation mask is only completed-measurable.
3. Entry 24 is checked. Entry 25 has the polar map and dimension-one case.
   Prove the chart density. Entry 26 is checked. Continue with 27–32.
4. See [geometry notes](docs/geometry.md) for what the local calculations
   supply and what still needs to be proved globally. The weak derivative,
   Fourier and completion tests are under `Curvature/Sobolev/`. Check the
   partial rows of the ledger before relying on any of them.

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
