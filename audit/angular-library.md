# Library checks for the angular reader

The [checked source table](reader-library.tsv) gives a pinned location, the applicable hypotheses and the referring reader labels for all **297** library names and modules used in a labelled argument of the reader. It includes 282 mathlib declarations, 13 modules and two natural number division results in the corresponding core release. The [sphere subset](sphere-library.tsv) uses the same locations for all 36 entries. This scope excludes names used only in the companion volume.

The [automatic inventory](angular-mathlib.tsv) records 276 declaration candidates, 13 module paths and 8 other token matches. Some candidate lists point to a different namespace. The source table resolves these using the actual declaration, class field, alias or generator. Module entries link to the beginning of the module and describe the relevant result. The [source checks](../scripts/reader_sources.py) verify the names, locations and overlap with the sphere table. Existence of a source spelling leaves open the elaboration of each individual application.

Two changes in the optical argument illustrate the required checks. In [matrix normalization](../manuscript/S152-01b-positive-matrix.tex), apply [local scalar division](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L829) to each component. The denominator is positive on the specified open domain. In the [integrating factor argument](../repairs/reader-pin/riccati.tex) extend the continuous coefficient past both endpoints to secure strong measurability on a neighborhood.

## Hypotheses in the shorter sphere proof

| Application | Source location | Check at the point of use |
|---|---|---|
| Product and reversed product | MeasureTheory/Measure/Prod, lines 1006 and 1030 | The extended nonnegative integrands are products of measurable factors. Both measures are finite, hence s-finite in either order. |
| Pull a constant through an inner nonnegative integral | MeasureTheory/Integral/Lebesgue/Add, line 379 | For fixed outer variable the remaining section of the kernel is measurable. State the bounds as extended nonnegative integrals before deducing finiteness. |
| Cauchy–Schwarz on the product | MeasureTheory/Integral/MeanInequalities, line 150 | The square-root factors are nonnegative measurable, so a.e. measurable. The conjugate exponents are both two. No division by a norm or the row bound is required. |
| Integrability of the product and factorization | MeasureTheory/Integral/Prod, lines 300 and 538 | Take real lengths in the first application, and real factors in the base case of the positivity induction. Both factors are integrable by finite area and the two-norm bound. The real and complex scalar types satisfy the required scalar hypotheses. |
| Real Hölder inequality on the sphere | MeasureTheory/Integral/Bochner/Basic, line 1191 | Use the nonnegative length of the chosen Borel representative and the constant one, both in the square integrable class. |
| Null strips and the swap | MeasureTheory/Measure/Prod, lines 231 and 698, and MeasureTheory/Integral/Prod, line 349 | A null factor gives a null product. The swap preserves the two area measures, even when mask symmetry is asserted only almost everywhere. The integrands are absolutely integrable before algebra on integrals. |
| Sphere measure and orthogonal maps | MeasureTheory/Constructions/HaarToSphere, lines 51, 65 and 87. MeasureTheory/Measure/Lebesgue/VolumeOfBalls, line 408. MeasureTheory/Measure/Haar/InnerProductSpace, line 151 | Apply the cone formula to measurable subsets of the unit sphere in Euclidean three-space. The radial interval is open at both ends. The unit ball volume is \(4\pi/3\), and a surjective linear isometry preserves volume. |
| Rotation identity | Algebra/Polynomial/Roots, line 462. MeasureTheory/Integral/Bochner/Basic, lines 246, 288 and 1043 | Clear the positive denominator of the rational rotation first. The coefficient identities hold because the evaluation field is infinite. The restricted orthogonal map is Borel and polynomial restrictions are integrable. Each coefficient of the cleared polynomial is integrated by a finite sum. |
| Mask scale | Algebra/Order/Floor/Semiring, lines 178 and 357 | The argument of the natural ceiling is strictly positive, so the upper estimate requiring nonnegativity applies. The lower estimate gives \(N\ge1\). |
| Hermitian symmetry | Analysis/Complex/Basic, line 261. MeasureTheory/Integral/Bochner/ContinuousLinearMap, lines 69 and 164 | Use conjugation as a continuous real-linear map. Conjugation and real part pass through the integral after absolute integrability. |
| Angular alignment | Topology/Order/Compact, line 332 | The norm of the derivative error is continuous on the closed set of orthogonal pairs of unit vectors. That set is compact and nonempty. The bound justifies the real supremum. |

The manuscript uses a first-linear integral. Reverse the two arguments of mathlib's inner product in this convention. The algebraic dot product is extended bilinearly before conjugating the second slot once. The geometric change of variables in the physical argument also needs the separate polar and coarea statements. The finite sphere proof uses neither of those geometric results.

## Additional source checks for names outside the sphere argument

| Inventory name | Evidence and interpretation |
|---|---|
| ENNReal.holderTriple_iff | Data/ENNReal/Holder, lines 41–49. The declaration is generated by the equivalence attribute on the one-field class. The reciprocal identity is its field, including infinite exponents. |
| FiniteDimensional.proper_real | Analysis/Normed/Module/FiniteDimension, line 552. A named instance with a priority modifier. Apply it in the finite-dimensional real Euclidean ambient space. |
| Fintype.sum_prod_type | Data/Fintype/BigOperators, lines 271–274. The additive name is given on the product formula. It sums over the second index first. |
| IsCompact.exists_bound_of_continuousOn | Analysis/Normed/Group/Bounded, lines 96–98. The additive name is specified on the compact image bound. The input must be continuous on the compact set. |
| le_of_abs_le | Algebra/Order/Group/Abs, lines 73–75. Additive translation of the multiplicative absolute value bound. Alternatively compose the bound by the absolute value with the given upper bound. |
| norm_pos_iff | Analysis/Normed/Group/Basic, lines 993–994. The additive name is explicit. |
| norm_sub_rev and norm_sub_le | Analysis/Normed/Group/Basic, lines 64–65 and 151–152. The division identities have additive translations. The facts also follow from negation invariance and the norm triangle inequality. |

The two anonymous s-finiteness instances used in the signed proof are in MeasureTheory/Measure/Typeclasses/SFinite, lines 76 and 191. The statements are restriction of an s-finite measure and s-finiteness of a sigma-finite measure. The text points to the declarations directly. Generated identifiers and inference at the actual applications have not been tested. See also the [whole-project scan](working-pin-check.tsv).
