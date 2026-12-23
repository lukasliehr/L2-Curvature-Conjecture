# The statement for readers

[Showcase.lean](../Showcase.lean) states both main theorems. It imports only mathlib and defines
what mathlib does not have. Anyone who wants to know what has been verified needs this
file only. [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) has the same definitions and
statements and the proofs from the library.

[Statement.lean](../Curvature/Showcase/Statement.lean) is the copy of the definitions inside the library, in the namespace
`Curvature.Showcase`. Change both files together. The file with proofs identifies
the two copies of a structure field by field, all other definitions agree by unfolding.
[Compare.lean](../scripts/Compare.lean) then checks that every constant of the statement file occurs in the
file with proofs with the same type and value.

## Choices

* **Form of the spacetime.** The spacetime is `[0,T] × S` with the metric `-n² dt² + g t`. A development of
  the text has its own manifold and a time function. Its [normal lines](../Curvature/Introduction/Development.lean) give
  exactly this form, with the points of the initial slice as labels.
* **Closed interval.** The time and all constants precede the datum and the development. An
  estimate on every closed interval `[0,T']` therefore covers half-open intervals too.
* **Cauchy property.** A causal curve is a piecewise `C¹` map `x` with `|dx/dt| ≤ n`. The
  slices are Cauchy hypersurfaces if and only if every such curve on `(a,b)` has limits at
  both ends. Mathlib has no causal curves, and this form needs no spacetime manifold.
* **Ends.** The charts at infinity depend on the time and only need to exist near every
  time. The text requires the same of a given development. The development that the main
  theorem constructs has one family of charts over the whole interval.
* **Charts.** Lengths and derivatives at a point are computed in the chart `chartAt` at this
  point. The bridge proves that every chart of the maximal atlas gives the same value.
* **Volume.** The measure is chosen by its property in the charts. The bridge proves that
  it exists and is unique.

## Correspondence

| Showcase | Library | Theorem |
|---|---|---|
| `Γ`, `R`, `Riem`, `Ric`, `nabla`, `nablas` | covariant derivative and curvature of a smooth metric | [Expresses](../Curvature/Showcase/Coordinates/Chart.lean) |
| `normSq` | norm of a tensor in an orthonormal frame | [normSq_eq_contract](../Curvature/Showcase/Coordinates/Norm.lean) |
| `trace`, `scalar`, `ricciSq`, `tensorSq` | trace, scalar curvature, norms of the jets | [trace_eq, …](../Curvature/Showcase/Coordinates/Slice.lean) |
| the three constraints | `Initial.Constraints` | [constraints_iff](../Curvature/Showcase/Coordinates/Constraints.lean) |
| `dist`, `Complete` | intrinsic distance, completeness | [dist_eq, complete_iff](../Curvature/Showcase/Data/Metric.lean) |
| `vol`, `L2`, `volumeRadius` | Riemannian measure, tensor norms, volume radius | [vol_eq, …](../Curvature/Showcase/Data/Volume.lean) |
| `InitialData`, `size`, `AsymptoticallyFlat` | `MaximalData`, `P`, its asymptotic flatness | [good, size_eq, flat_iff](../Curvature/Showcase/Data/Initial.lean) |
| `Development.vacuum` | vacuum equations of the spacetime | [vacuum_iff](../Curvature/Showcase/Spacetime/Vacuum.lean) |
| `Development.curvature` | observer norm of `𝐃ʲ𝐑` on a leaf | [curvature_eq](../Curvature/Showcase/Spacetime/Curvature.lean) |
| `Development.secondForm` | norm of `∇k` on a leaf | [secondForm_eq](../Curvature/Showcase/Leaves/SecondForm.lean) |
| `Development.cauchy` | `Causal.Cauchy` for every slice | [cauchy_iff](../Curvature/Showcase/Global/Cauchy.lean) |
| `Development.flat` | end atlases of `Development.Admissible` | [flat_iff](../Curvature/Showcase/Ends/Flat.lean) |

`Represents` in [Interface.lean](../Curvature/Showcase/Interface.lean) says that a spacetime of the library has the lapse, the
metrics and the second forms of given fields in the labels. One direction
[builds the spacetime](../Curvature/Showcase/Product/Assembly.lean) `[0,T] × S` from the fields, the other
[reads the fields off](../Curvature/Showcase/Result/Development.lean) a development of the library. The
[uniqueness](../Curvature/Showcase/Result/Uniqueness.lean) compares two such developments in the labels.
