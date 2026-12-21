import Curvature.Geometry.NormalLapse.Inverse
import Curvature.Geometry.NormalLapse.Curve
import Curvature.Geometry.NormalLapse.Spacetime
import Curvature.Measure.Coarea.Temporal.Measures

/-!
# Lapse and volume in a smooth normal product

Lemma 120.5 (`st:a30-smooth-trace:normal-lapse`). The smooth label map
identifies the fixed manifold with each entire embedded leaf. Its induced
metric, second form, gradient, and Laplacian are taken on that manifold.
The time derivative of the normal is in the ambient tangent space.

The two endpoint statements are `Product.metric_lower`, `Product.metric_upper`
and `Product.normal_lower`, `Product.normal_upper`. These follow from
genuine within-interval derivatives. Neither vacuum nor maximality is
assumed for the open representatives outside the physical product.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open Atlas Chart
open NormalFoliation (time space)

local notation "L" => Harmonic.X
local notation "S" => 𝓘(ℝ,Harmonic.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace Harmonic.X N] [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N L}
    {s : ℝ} {x : N} [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,Harmonic.X) ∞ N]
    (P : Product (V := Harmonic.X) I g J t X)

open MeasureTheory
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ L)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

namespace Product

/- Under the past-gradient convention the clock normal is future
directed. The subsequent differential identities only need its sign
relative to the clock. -/
include P in
omit [IsManifold 𝓘(ℝ,Harmonic.X) ∞ N] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] in
theorem future (o : DivCurl.TimeOrientation I g)
    (hpast : ∀ p, o.future p (-gradient I g t p)) (p : M) : o.future p (normal I g t p) :=
  normal_future_oriented o P.timelike hpast p

/- The measure written as ds times the varying slice volume is also
the pushforward of the product with any one fixed slice volume. -/
omit [MeasurableSpace E] [BorelSpace E] in
theorem joint_eq (hH : P.Maximal) (r : J) :
    P.slab.joint b = ((volume.restrict J.carrier).prod (P.measure b r)).map X := by
  letI : SigmaFinite (P.measure b r) :=
    ((P.slice_metric r.property).toSmoothMetric.volumeMeasure_properties b).2.2
  have hm := P.map_ae (P.measure b r)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [P.slab.lintegral_joint b hf,lintegral_map' hf.aemeasurable hm,
    lintegral_prod (fun q => f (X q)) (hf.comp_aemeasurable hm)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem J.connected.measurableSet] with s hs
  let u : J := ⟨s,hs⟩
  have hv : P.measure b r = P.measure b u := P.volume_eq b hH r u
  rw [hv]
  exact P.slab.lintegral_slice b u hf

/-- The measure formula in terms of the full ambient metric measure.
The null-frontier condition is automatic in the Euclidean and Euclidean
half-space models. -/
theorem ambient_volume (hI : volume (frontier (range I)) = 0)
    (hH : P.Maximal) (r : J) :
    P.metric.toSmoothMetric.volumeMeasure a =
      (((volume.restrict J.carrier).prod (P.measure b r)).map X).withDensity
        (fun p => ENNReal.ofReal (lapse I g t p)) :=
  (P.slab.dV_eq a hI).symm.trans (P.spacetime_volume a b hH r)

/-- The three pointwise equations and the induced and spacetime volume
identities. In the last identity r is an arbitrary reference time. -/
theorem normal_lapse (hV : P.metric.toSmoothMetric.Vacuum) (hH : P.Maximal) :
    (∀ s ∈ J.carrier, ∀ (x : N) (u v : TangentSpace S x),
      HasDerivWithinAt (fun r => G I g X r x u v)
        (-2 * n I g t X s x * P.second s x u v) J.carrier s) ∧
    (∀ s ∈ J.carrier, ∀ x : N,
      P.metric.toSmoothMetric.vectorDerivative (normal I g t) (X (s,x))
        (normalVelocity I g t (X (s,x))) =
          mfderiv S I (leaf X s) x (gradient S (G I g X s) (n I g t X s) x)) ∧
    (∀ s, ∀ hs : s ∈ J.carrier, ∀ x : N,
      Harmonic.laplacian (P.slice_metric hs) (n I g t X s) x =
        Initial.normSq (P.slice_metric hs) (P.second s) x * n I g t X s x) ∧
    (∀ s r : J, P.measure b s = P.measure b r) ∧
    P.slab.dV a = (P.slab.joint b).withDensity (fun p => ENNReal.ofReal (lapse I g t p)) ∧
    ∀ r : J, P.slab.dV a =
      (((volume.restrict J.carrier).prod (P.measure b r)).map X).withDensity
        (fun p => ENNReal.ofReal (lapse I g t p)) :=
  ⟨fun _ => P.metric_evolution,fun _ => P.acceleration,fun _ => P.lapse_equation hV hH,
    P.volume_eq b hH,P.slab.dV_eq_withDensity a b,P.spacetime_volume a b hH⟩

end Product
end Curvature.NormalLapse
