import Curvature.Optical.ShortNull.Comparison
import Curvature.Optical.ShortNull.Leaves
import Curvature.Optical.ShortNull.Slab.Length
import Curvature.Optical.ShortNull.Slab.NullMeasure
import Curvature.Optical.ShortNull.Trace

/-!
# Short null slabs, transported charts, surface and leaf charts

Definition `st:short-null:setting` with `st:short-null:half` and `st:short-null:trace`.

* `Ambient` is the Lorentzian four-manifold with its clock. The unit normal T is `normal I g t`,
  the lapse n is `lapse I g t` and `Ambient.orientation` makes T future directed. `Leaf` is a
  realization of `Σ_τ`, with `Leaf.metric` for `g(τ)` and `Leaf.volume` for `μ_τ`.
* `Slab` is a short null slab with a transported chart, item (1). The hypersurface is `carrier`,
  with `L`, `Ψ` and `C` as in the text, `N = L - T` and `cross τ` for `P_τ`. The metric in
  the chart is `γ`. Null, normalized and future L, the immersion and `T𝓗 = L^⊥` are theorems.
* `Slab.measure` and `Slab.nullMeasure` are the two measures of item (2), with density `ρ` and
  `nρ`. The second is the normalized null measure of the interior by `Slab.null_measure`.
  Tensor lengths are `Slab.tensorLength` for a positive form on the slots.
* `SurfaceChart` is item (3), with the plane metric `plane`, the area `area`, the closed form
  `form` on `L²(P)`, its resolvent and the extended norm `half` of `H^(1/2)(P)`.
* `LeafChart` is item (4), and `LeafChart.chart` its restriction to a level of the scalar.
-/
