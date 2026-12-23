# The statement for readers

[Showcase.lean](../Showcase.lean) states both main theorems. It imports only mathlib and defines
what mathlib does not have. Anyone who wants to know what has been verified needs this
file only. [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) has the same definitions and
statements and the proofs from the library.

[Statement.lean](../Curvature/Showcase/Statement.lean) is the copy of the definitions inside the library, in the namespace
`Curvature.Showcase`. Change both files together. The file with proofs relates the two copies. Plain
definitions agree by unfolding, and lemmas transfer the fields of the structures.
[Compare.lean](../scripts/Compare.lean) checks that every public constant of the statement file occurs in the file
with proofs with the same type. Apart from the proofs of the two theorems, it also compares the values.
With `CURVATURE_AXIOMS` set, it collects the axioms behind both proofs.

## Choices

* **Form of the spacetime.** The spacetime is `[0,T] × S` with the metric `-n² dt² + g t`. A development of
  the text has its own manifold and a time function. Its [normal lines](../Curvature/Introduction/Development.lean) give
  exactly this form, with the points of the initial slice as labels.
* **Closed interval.** The time and all constants precede the datum and the development. An
  estimate on every closed interval `[0,T']` therefore covers half-open intervals too.
* **Cauchy property.** A causal curve is a piecewise `C¹` map `x` with `|dx/dt| ≤ n`. The
  slices are Cauchy hypersurfaces if and only if every such curve on `(a,b)` has limits at
  both ends. An end of a curve is a point of the spacetime, its velocity need not converge
  there. Mathlib has no causal curves, and this form needs no spacetime manifold.
* **Lapse.** The condition `n → 1` at infinity fixes the time function. Without it `-dt² + e` and
  `-4 dt² + e` would be two developments of the same data.
* **Ends.** The charts at infinity depend on the time and only need to exist near every
  time. The text requires the same of a given development. The development that the first
  theorem constructs has one family of charts over the whole interval.
* **Second fundamental form.** No field of a development says that `k` is smooth and symmetric.
  Both follow from `∂ₜ g = -2 n k`.
* **Charts.** Lengths and derivatives at a point are computed in the chart `chartAt` at this
  point. The bridge proves that every chart of the maximal atlas gives the same value.
* **Volume.** The measure is chosen by its property in the charts. The bridge proves that
  it exists and is unique.

## Comparison with the paper

The main theorem of [Klainerman, Rodnianski and Szeftel](https://arxiv.org/abs/1204.1767) (Theorem 2.2) starts with an
asymptotically flat vacuum solution and a maximal foliation. Up to a time that depends on
`‖Ric‖`, `‖∇k‖` and the volume radius of the initial slice, it bounds `‖𝐑‖` and `‖∇k‖` on the
slices, the volume radius and the higher derivatives of `𝐑`.

* `bounds_on_given_development` has this form. The constants depend on an upper bound `M` for
  the two norms and a lower bound `ν` for the volume radius. The theorem bounds sums at every
  time, the paper bounds the supremum over the time of every norm. Up to constants this is the same.
* `bounded_L2_curvature` adds that the solution exists on `[0,T]` and is unique. It assumes
  that the initial norms of all orders are finite. The constants do not depend on their size.
* The paper also has one end and leaves the precise decay open (Remark 2.3). `IsEnd` uses weighted
  square integrals. They allow the decay `g - e = O(1/r)`, `k = O(1/r²)` of Schwarzschild and Kerr,
  where every derivative gains a factor `1/r`.
* Data and solutions are smooth. The paper reads the conjecture in the same way, as a statement on
  the continuation of smooth solutions (Remark 1.2). Neither theorem asserts existence for rough
  data with finite `L²` norms only.
* `volumeRadius` divides the volume of a ball by the cube of its own radius. Definition 2.1 of the paper
  prints the largest radius there. The infimum over all smaller balls would then be zero.

## Checks

* [formulas.py](../scripts/formulas.py) repeats the coordinate formulas outside Lean. It tests them on the round
  sphere, Schwarzschild, Kasner, Kerr and random metrics, mostly in exact arithmetic. This covers the
  signs, the Bianchi and Ricci identities, the equations of Gauss and Codazzi, the constraint equations
  and the independence of the chart.
* [Example.lean](../Curvature/Showcase/Example.lean) computes the definitions for Euclidean data and Minkowski space. In particular
  the hypotheses of both theorems can be satisfied.
* `python3 scripts/check.py --checkpoint` compares the two files as described above. The full replay
  also collects the axioms of both theorems.
* An independent reviewer (Astra 6.3, Max) compared every definition with the sources of mathlib and
  both statements with the paper, twice. The second review of the final text found no error in them.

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
| `Development.secondForm` | norm of `∇ʲk` on a leaf, compared for `j = 1` | [secondForm_eq](../Curvature/Showcase/Leaves/SecondForm.lean) |
| `Development.cauchy` | `Causal.Cauchy` for every slice | [cauchy_iff](../Curvature/Showcase/Global/Cauchy.lean) |
| `Development.flat` | end atlases of `Development.Admissible` | [flat_iff](../Curvature/Showcase/Ends/Flat.lean) |

`Represents` in [Interface.lean](../Curvature/Showcase/Interface.lean) says that a spacetime of the library has the lapse, the
metrics and the second forms of given fields in the labels. One direction
[builds the spacetime](../Curvature/Showcase/Product/Assembly.lean) `[0,T] × S` from the fields, the other
[reads the fields off](../Curvature/Showcase/Result/Development.lean) a development of the library. The
[uniqueness](../Curvature/Showcase/Result/Uniqueness.lean) compares two such developments in the labels.
