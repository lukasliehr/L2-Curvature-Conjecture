# Formalization handoff

The checked root includes 248 modules and 4,146 audited declarations. The
ledger records 108 of 2,533 complete labels (4.26%) and eight partial labels.
Neither main theorem has been formalized. See [the build instructions](README.md)
for reproduction. All paths below are relative to `LeanCode/` unless stated otherwise.

## Resume in schedule order

1. Run `git status --short`, `python3 scripts/check.py --summary` and
   `python3 scripts/check.py`. Use the first non-verified line of
   [ledger.tsv](ledger.tsv) together with `python3 ../review/review.py unit LABEL`
   and `refs LABEL`. The report lists transitive axioms and the edges between
   mapped declarations. The generated full graph is local to the build.
2. Entries 1–88 are verified. Next finish the explicit coordinate and curve
   statements of the Levi-Civita theorem and the extension to mixed tensors
   at entries 89–93. Use [the existing chart and fibre proofs](docs/geometry.md),
   [mixed tensor operations](docs/tensors.md), [Riemannian distance](docs/distance.md)
   and [volume measures](docs/measure.md). The current milestone ends at
   entry 121, the maximal-slice div–curl bound.
3. [Finite propagation](Curvature/Wave/FinitePropagation.lean) instantiates the
   local uniqueness arguments with [the proved cone estimate](Curvature/Wave/ConeEstimate.lean).
   The speed test and the example from spatial operator norms stand separately.
   The [integrating-factor proof](Curvature/Wave/IntegratingFactor.lean)
   uses continuous induction and a single regularization parameter. This
   simplification was carried into [Part 4](../part04.tex#L440-L490).
   The PDF, indexes, checksums and byte-for-byte rebuild passed with unchanged
   page and source ranges.
4. The ledger contains additional [Fourier results](docs/sobolev.md) and
   geometry results proved while testing shared definitions. The
   [finite-array conventions](docs/arrays.md) specify the frame signs.
   Consult each partial row before using the corresponding TeX unit.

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
