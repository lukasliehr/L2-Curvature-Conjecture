import Curvature.Bel.GraphInput.Transport.Projection

/-!
# The induced input integral on a measurable chart piece

For `st:fd021-1:graph-input`, positivity of the original metric
density transfers null sets back to parameter space. Projection of the
graph is injective, so the Jacobian rule also applies on closed subsets
of a boundary chart.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Bel.GraphInput

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P)

local notation "I" => R.graph.I
local notation "I₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Γ" => R.graph.points
local notation "j" => (Subtype.val : Γ → ChartPoint)
local notation "D₀" => A.data.face c.graph
local notation "μ" => R.graph.spacelike.toSmoothMetric.volumeMeasure e

theorem patch_null (R : Region) (C : MetricCoordinates R.graph.I R.graph.points)
    {N : Set R.graph.points} (hm : MeasurableSet N)
    (hn : R.graph.spacelike.toSmoothMetric.volumeMeasure e N = 0) :
    MeasureTheory.volume (patch R C N) = 0 := by
  let X := C.weighted e R.graph.spacelike.toSmoothMetric
  have hh : X.localMeasure N = 0 := by
    rw [show X.localMeasure = (R.graph.spacelike.toSmoothMetric.volumeMeasure e).restrict C.target
      from (R.graph.spacelike.toSmoothMetric.volumeMeasure_restrict e C).symm]
    exact (Measure.restrict_le_self N).trans_eq hn |>.antisymm bot_le
  rw [X.localMeasure_apply hm] at hh
  have hw := (X.weight_cont.mono (show X.patch N ⊆ X.source from inter_subset_left)).aemeasurable («μ» := MeasureTheory.volume) (X.patch_measurable hm)
  have he := (lintegral_eq_zero_iff' hw.ennreal_ofReal).mp hh
  have hf : ∀ᵐ _ ∂MeasureTheory.volume.restrict (X.patch N), False := by
    filter_upwards [ae_restrict_mem (X.patch_measurable hm),he] with x hx hx'
    exact (ENNReal.ofReal_pos.mpr (X.weight_pos _ hx.1)).ne' hx'
  change MeasureTheory.volume (X.patch N) = 0
  simpa only [ae_iff,not_false_eq_true,setOf_true,Measure.restrict_apply_univ] using hf

/-- All exceptional sets in the proof project to Lebesgue-null sets,
including any portion on the graph boundary. -/
theorem projection_null (R : Region) {N : Set R.graph.points} (hm : MeasurableSet N)
    (hn : R.graph.spacelike.toSmoothMetric.volumeMeasure e N = 0) :
    MeasureTheory.volume (projection R '' N) = 0 := by
  let C (p : R.graph.points) := MetricCoordinates.preferred R.graph.I p
  let V (p) := (C p).target
  obtain ⟨J,hJ,hcov⟩ := isOpen_iUnion_countable V (fun p => (C p).target_open)
  have he : projection R '' N ⊆ ⋃ p ∈ J, projection R '' (N ∩ V p) := by
    rintro _ ⟨x,hx,rfl⟩
    have hh : x ∈ ⋃ p ∈ J, V p := by
      rw [hcov]
      exact mem_iUnion.mpr ⟨x,mem_extChartAt_source _⟩
    obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hh
    exact mem_iUnion₂.mpr ⟨p,hp,⟨x,⟨hx,hx'⟩,rfl⟩⟩
  refine measure_mono_null he ((measure_biUnion_null_iff hJ).mpr fun p _ => ?_)
  have ht := hm.inter (C p).target_open.measurableSet
  have hz := patch_null R (C p) ht (measure_mono_null inter_subset_left hn)
  have hi := projected_integral R (C p) ht inter_subset_right (fun _ => 1)
  rwa [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure,lintegral_one,
    Measure.restrict_apply_univ] at hi

theorem projection_boundary_null (R : Region) :
    MeasureTheory.volume (projection R '' R.graph.I.boundary R.graph.points) = 0 :=
  projection_null R (ModelWithCorners.isClosed_boundary («I» := R.graph.I) one_ne_zero).measurableSet
    (graph_boundary_null R)

def initialFlux (R : Region) (P : ChartPoint → ChartPoint →L[ℝ] ℝ)
    (p : R.graph.points) : ℝ≥0∞ := ENNReal.ofReal (P p.val (R.T₀ p.val))

def coordinateFlux (y : ChartSpace) : ℝ≥0∞ :=
  ENNReal.ofReal (max (A.data.action c.graph A.V (R.height y,y)) 0)

theorem measurable_initialFlux (hP : ChartSmooth R.O P) : Measurable (initialFlux R P) := by
  have hp : Continuous (fun p : Γ => P p.val) :=
    (hP.smoothOn.continuousOn.mono R.graph_subset).restrict
  exact (hp.clm_apply R.graph.normal_smooth.continuous).measurable.ennreal_ofReal

/-- The single pointwise identity needed from the metric flux
calculation on the common tangent plane. -/
def PatchIdentity : Prop :=
  ∀ (C : MetricCoordinates I Γ) (x : ChartSpace) (_hx : x ∈ C.source),
    let p := C.toFun x
    let B : ChartSpace →L[ℝ] ChartPoint := (mfderiv I I₄ j p).comp (C.paramD x)
    p.val ∈ D₀ → (fderiv ℝ (A.data.f c.graph) p.val).comp B = 0 →
      P p.val (R.T₀ p.val) * C.density e (inducedField I I₄ j (Region.ambientForm R.g)) x =
        |((ContinuousLinearMap.snd ℝ ℝ ChartSpace).comp B).det| *
          max (A.data.action c.graph A.V p.val) 0

theorem transport_patch (hP : ChartSmooth R.O P) (H : PatchIdentity A)
    (C : MetricCoordinates I Γ) {E : Set Γ} (hm : MeasurableSet E)
    (hf : E ⊆ face A) (hs : E ⊆ C.target) :
    (∫⁻ p in E, initialFlux R P p ∂μ) = ∫⁻ y in projection R '' E, coordinateFlux A y := by
  let X := C.weighted e R.graph.spacelike.toSmoothMetric
  have he := DensityChart.lintegral_patch (X := X)
    (R.graph.spacelike.toSmoothMetric.volumeMeasure_restrict e C)
    (measurable_initialFlux hP) hm hs
  rw [← X.patch_eq_image hs] at he
  rw [projected_integral R C hm hs]
  refine he.trans (lintegral_congr_ae ?_)
  have hn := patch_null R C (exceptional_null A).1 (exceptional_null A).2
  filter_upwards [ae_restrict_mem (X.patch_measurable hm),
    ae_restrict_of_ae (ae_iff.mpr (show MeasureTheory.volume {x | ¬ x ∉ patch R C (exceptional A)} = 0
      by simpa using hn))] with x hx hn'
  have hp : C.toFun x ∈ face A := hf hx.2
  have hD := annihilates A hp (fun h => hn' ⟨hx.1,h⟩)
  have hB : (fderiv ℝ (A.data.f c.graph) (C.toFun x).val).comp (ambientD R C x) = 0 := by
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hD (C.paramD x v)
  have hid : X.weight x * P (C.toFun x).val (R.T₀ (C.toFun x).val) =
      |(spatialD R C x).det| * max (A.data.action c.graph A.V (C.toFun x).val) 0 :=
    (mul_comm _ _).trans (H C x hx.1 hp hB)
  change ENNReal.ofReal (P (C.toFun x).val (R.T₀ (C.toFun x).val)) *
    ENNReal.ofReal (X.weight x) = ENNReal.ofReal |(spatialD R C x).det| *
      ENNReal.ofReal (max (A.data.action c.graph A.V
        (R.height (C.toFun x).val.2,(C.toFun x).val.2)) 0)
  rw [face_height A hp,mul_comm,← ENNReal.ofReal_mul (X.weight_pos _ hx.1).le,
    hid,ENNReal.ofReal_mul (abs_nonneg _)]

end Curvature.Bel.GraphInput
