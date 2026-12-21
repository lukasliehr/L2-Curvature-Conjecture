import Curvature.Geometry.NormalLapse.Volume
import Curvature.Measure.Coarea.Temporal.Global

/-!
# Absolute spacetime volume in fixed labels

For `st:a30-smooth-trace:normal-lapse`, put the common slice measure on
the label manifold. Its product with restricted Lebesgue measure pushes
forward to the unweighted measure. The lapse is evaluated on spacetime.
No Borel condition is needed for the extension of X outside the interval.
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

abbrev measure (r : J) : Measure N :=
  (P.slice_metric r.property).toSmoothMetric.volumeMeasure b

/- The extension is measurable for the product of restricted measures. -/
include P in
omit [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,Harmonic.X) ∞ N] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology M] in
theorem map_ae (μ : Measure N) [SFinite μ] :
    AEMeasurable X ((volume.restrict J.carrier).prod μ) := by
  have he : ContinuousOn X (J.carrier ×ˢ (univ : Set N)) := by
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun q : ↥(J.carrier ×ˢ (univ : Set N)) =>
        ((⟨q.val.1,q.property.1⟩ : J),q.val.2)) := by fun_prop
    exact P.embedding.continuous.comp hc
  have hm := he.aemeasurable (μ := volume.prod μ)
    (J.connected.measurableSet.prod MeasurableSet.univ)
  rwa [← Measure.prod_restrict,Measure.restrict_univ] at hm

theorem spacetime_integral (hH : P.Maximal) (r : J) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂P.slab.dV a) =
      ∫⁻ s in J.carrier, ∫⁻ x, f (X (s,x)) * ENNReal.ofReal (n I g t X s x) ∂P.measure b r := by
  rw [P.slab.coarea a b hf]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem J.connected.measurableSet] with s hs
  let u : J := ⟨s,hs⟩
  have hmf := hf.mul P.slab.lapse_continuous.measurable.ennreal_ofReal
  have hv : P.measure b r = P.measure b u := P.volume_eq b hH r u
  rw [hv]
  exact P.slab.lintegral_slice b u hmf

/-- Positive Borel measure identity with any one of the common slice
measures as the fixed factor. -/
theorem spacetime_volume (hH : P.Maximal) (r : J) :
    P.slab.dV a = (((volume.restrict J.carrier).prod (P.measure b r)).map X).withDensity
      (fun p => ENNReal.ofReal (lapse I g t p)) := by
  letI : SigmaFinite (P.measure b r) :=
    ((P.slice_metric r.property).toSmoothMetric.volumeMeasure_properties b).2.2
  have hm := P.map_ae (P.measure b r)
  apply Measure.ext_of_lintegral
  intro f hf
  let l := fun p => ENNReal.ofReal (lapse I g t p)
  have hl : Measurable l := P.slab.lapse_continuous.measurable.ennreal_ofReal
  rw [P.spacetime_integral a b hH r hf,lintegral_withDensity_eq_lintegral_mul _ hl hf,
    lintegral_map' (hl.mul hf).aemeasurable hm,
    lintegral_prod (fun q => (l * f) (X q)) ((hl.mul hf).comp_aemeasurable hm)]
  exact lintegral_congr fun s => lintegral_congr fun x => mul_comm _ _

end Product
end Curvature.NormalLapse
