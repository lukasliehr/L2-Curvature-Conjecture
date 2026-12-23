# Finite curvature arrays

The imports `Curvature.Algebra.FactorThree` and `Curvature.Algebra.Estimate`
together cover [rows 5–10 of the ledger](../ledger.tsv#L6-L11).
The three-dimensional declarations live in `Curvature`. The four-dimensional
operations and proofs live in `Curvature.WeylArray`.

| Order | Blueprint | Lean declarations |
|---|---|---|
| 5 | [19.6, `st:bel:three-dim`](../../Blueprint/part04.tex#L2142-L2183) | [ThreeDimensional](../Curvature/Algebra/ThreeDimensional.lean) proves `three_dimensional`. Its two conclusions are symmetry of `spatialRicci R` and equality of `R` with `spatialModel (spatialRicci R)`. |
| 6 | [122.2, `st:fd185-1:background`](../../Blueprint/part18.tex#L8370-L8388) | [Components](../Curvature/Algebra/Components.lean) gives `matrix_product`, `trace_entries`, `sum_exchange`, `sum_slots` and `basis_multilinear_ext`. The basis test works for any finite arity. |
| 7 | [122.3, `st:fd185-1:components`](../../Blueprint/part18.tex#L8390-L8438) | [Components](../Curvature/Algebra/Components.lean) defines `metricB`, `metricM`, `metricP`, `metricSymP`, their signed versions `B`, `M`, `P`, `symP`, the predicate `IsWeyl`, blocks `E`, `H`, table `W`, projection `project`, and the observer norms. [Linearity](../Curvature/Algebra/Linearity.lean) supplies the corresponding bilinear maps and `projectLinear`. |
| 8 | [122.4, `st:fd185-1:weyl-blocks`](../../Blueprint/part18.tex#L8440-L8463) | [Blocks](../Curvature/Algebra/Blocks.lean) proves `S_metricB_comm` for every symmetric inverse metric, then `S_B_self` and `B_W` in the Lorentz frame. The block product only requires symmetric blocks. |
| 9 | [122.5, `st:fd185-1:square`](../../Blueprint/part18.tex#L8465-L8533) | [Square](../Curvature/Algebra/Square.lean) proves `M_time` and `M_space` for symmetric trace-free blocks. The intermediate formulas `M_time_diamond` and `M_space_diamond` work for all real blocks. |
| 10 | [122.6, `st:cartan-wave:factor-three`](../../Blueprint/part18.tex#L8535-L8656) | [Reconstruction](../Curvature/Algebra/Reconstruction.lean) gives `IsWeyl.decomposition`. [QuadraticTrace](../Curvature/Algebra/QuadraticTrace.lean) proves `P_symm` and `ricci_P`. [FactorThree](../Curvature/Algebra/FactorThree.lean) proves `factor_three`, `factor_three_sum` and `factor_three_expand`. [Estimate](../Curvature/Algebra/Estimate.lean) gives `B_wedge_evaluate` and `project_wedge_bound` with constant `12 * Real.sqrt 2`. |

## Index and hypothesis conventions

`FourArray ι` is the curried function type `ι → ι → ι → ι → ℝ`.
`Spatial` is `Fin 3`, `Slot` is `Fin 4`, `Components` is `FourArray Slot`
and `Block` is a real matrix on `Spatial`. The time direction is zero.
The three spatial directions are `i.succ`. The pairs
`(left i, right i)` are 23, 31 and 12 in that order. The table
`W A D` has rows of blocks `(A, D)` and `(D, -A)`. Theorems
`W_tt`, `W_ts`, `W_st`, `W_ss` and `W_skew` describe all components.

`PairSkew` imposes antisymmetry within each pair and `PairSymm` adds
exchange of pairs. `IsWeyl` also requires the cyclic identity and the signed
trace condition. The proof of `reconstruct` only uses `PairSymm` and the
signed trace. It therefore applies to `P U U` after `ricci_P`.
The argument of `factor_three_expand` permits distinct finite index sets
for each expansion. Only the original inputs in the sum must be Weyl.
Neither the summands of the expanded first factor nor the weighted
sum itself need any Weyl proof.

The estimate uses the square root of the sum of all squared entries.
In `project_wedge_flat_bound`, lowering a vector and then raising it
inserts the original vector into the first slot of the second input.
No symmetry of the three-index coefficient array is required.

## Geometric use

These are finite-dimensional array results. Applying them to
[the differentiated source](../../Blueprint/part19.tex#L4467-L4633) requires the
adapted frame, its identification of the inverse metric and observer norm,
and the Weyl properties of each derivative with its derivative slots fixed.
The substitution precedes expansion of the first factor. The projection
has fixed frame coefficients and the calculation takes no derivative of it.
The [three-dimensional chart formula](../../Blueprint/part03.tex#L7856-L7884)
also requires identification of orthonormal traces with the geometric
Ricci and scalar curvatures.

To check the two imports, run the following in `LeanCode`.

```sh
lake build Curvature.Algebra.FactorThree Curvature.Algebra.Estimate
```
