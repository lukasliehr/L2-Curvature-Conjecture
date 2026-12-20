# Formalization handoff

The last checked root imports 17 modules including the root and contains 254
kernel-audited declarations. The ledger records 18 complete labels and two
partial labels. Neither main theorem has been formalized. See [the build
instructions](README.md) for reproduction. All paths below are relative to
`LeanCode/` unless stated otherwise.

## Resume in schedule order

1. Run `git status --short` and `python3 scripts/check.py`. Use the first
   non-verified line of [ledger.tsv](ledger.tsv) together with
   `python3 ../review/review.py unit LABEL` and `refs LABEL`.
2. Entries 1–9 are checked. Complete 122.6 (`st:cartan-wave:factor-three`)
   in `Curvature/Algebra/`. Use the exact block definitions in `Components`,
   the spatial reconstruction in `ThreeDimensional`, `B_W` in `Blocks`,
   and `M_time` and `M_space` in `Square`. Prove reconstruction, vanishing
   Ricci trace, polarization, the weighted sum and the wedge estimate. A
   linear combination need not itself have Weyl symmetries.
3. Entries 11–13 are checked. Continue with 14–23 on the sphere using
   `Measure.toSphere`, the Schur lemma, and the original signed upper bound.
   Entry 24 is checked. Entry 25 needs the polar map, the dimension-one
   calculation and the chart density. Entry 26 is checked.
4. The independent analysis and geometry tests at 47, 49, 131 and 320
   are checked. Half-space inverse preservation and the geometric cap
   transitions remain open. See rows 67 and 112.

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
