import Curvature.Graph.Jacobi.Differential
import Curvature.Registration.GaugeUniqueness.Jet

/-!
# Actual product and wave charts of the collar

For `st:graph-a:jacobi` take any chart of the original spatial
atlas. The affine identification of the product model with the
four Cartesian coordinates gives the direct expression. The
transition from the same spatial labels to any given wave chart
gives the identical zeroth and first jet.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false


namespace Curvature.Graph.Jacobi

open Sobolev (axis)
open NormalFoliation (time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)


open Einstein (spacetime)

def cartesian (F : Param → Chart.Form Param) (w : Einstein.X) :=
  pullForm spacetime.symm.toContinuousLinearMap (F (spacetime.symm w))

theorem cartesian_apply (F : Param → Chart.Form Param) (w u v : Einstein.X) :
    cartesian F w u v =
      F (spacetime.symm w) (spacetime.symm u) (spacetime.symm v) := rfl

theorem cartesian_metric {U : Set Param} {F : Param → Chart.Form Param}
    (hF : Chart.IsMetricOn F U) :
    Chart.IsMetricOn (cartesian F) (spacetime.symm ⁻¹' U) := by
  refine ⟨hF.isOpen.preimage spacetime.symm.continuous,?_,
    fun _ hw _ _ => hF.symm _ hw _ _,?_⟩
  · apply (Atlas.smooth_entries_iff (RicciCoordinates.basis 4)).mp
    intro i j
    exact (((hF.smooth.comp spacetime.symm.contDiff.contDiffOn
      (mapsTo_preimage _ _)).clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  · intro w hw
    apply Chart.Form.invertible_of_injective
    intro u v huv
    apply spacetime.symm.injective
    apply (hF.invertible _ hw).injective
    apply ContinuousLinearMap.ext
    intro z
    have hh := DFunLike.congr_fun huv (spacetime z)
    rwa [cartesian_apply,cartesian_apply,spacetime.symm_apply_apply] at hh

theorem direct {U : Set Param} {F : Param → Chart.Form Param}
    (hF : Chart.IsMetricOn F U) :
    Chart.MetricPullbackOn spacetime F (cartesian F) U U (spacetime.symm ⁻¹' U) := by
  refine ⟨hF,cartesian_metric hF,spacetime.contDiff.contDiffOn,hF.isOpen.uniqueDiffOn,
    Subset.rfl,fun _ hz => by rwa [mem_preimage,spacetime.symm_apply_apply],
    spacetime.toLinearEquiv.finrank_eq,fun z _ u v => ?_⟩
  rw [spacetime.fderiv,cartesian_apply]
  simp

open WaveAtlas (Collar CollarParameters)
open NormalFoliation (box box_target box_atlas)
variable {c : CollarParameters} {D : MaximalData} (C : Collar c D)
    {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas S ∞ D.M)
    {O : Set Einstein.X} {V : Set Param} {G : MetricField} {Z : WaveMap} {x : X}

local notation "F₀" => Atlas.coefficients (box c.origin χ) C.d.metric
local notation "N₀" => C.d.lapseIn χ
local notation "h₀" => C.d.spatialIn χ
local notation "W₀" => Set.prod (c.interval : Set ℝ) χ.target


include hχ in
theorem product_chart (hx : x ∈ χ.target) :
    let G := cartesian F₀
    evaluation G spacetime x 0 = 0 ∧ DifferentiableAt ℝ (evaluation G spacetime x) 0 ∧
    ∀ d p Q, fderiv ℝ (evaluation G spacetime x) 0 (d,p,Q) =
      linear (Harmonic.metricMatrix χ D.g) x (Initial.normSq D.metric D.k (χ.symm x)) d p Q := by
  have P := direct (C.d.block c.origin hχ).ambient
  have ht : (0,x) ∈ W₀ := ⟨c.origin.property,hx⟩
  exact ⟨initial_value C hχ P Subset.rfl ht,initial_differentiable C hχ P Subset.rfl ht,
    initial_derivative C hχ P Subset.rfl ht⟩

variable {U : Set D.M} (w : WaveAtlas.WaveMap C.d χ U)

def common := (box c.origin χ).target ∩ (box c.origin χ).symm ⁻¹' w.e.source

theorem common_subset : common C w ⊆ W₀ :=
  inter_subset_left.trans (box_target c.origin χ).subset

theorem wave_ambient :
    Einstein.metric w.G = cartesian (Atlas.coefficients w.e C.d.metric) := by
  funext z
  apply Registration.Gauge.axis_ext
  intro i
  apply Registration.Gauge.axis_ext
  intro j
  rw [Einstein.metric_axis,cartesian_apply]
  rfl

theorem wave_read (z : Param) (hz : z ∈ common C w) :
    w.Z z = spacetime (w.e ((box c.origin χ).symm z)) := by
  let q := (box c.origin χ).symm z
  have he : (q.1.val,χ q.2) = z := (box c.origin χ).right_inv hz.1
  have hh : q.2 ∈ χ.source := ((box c.origin χ).map_target hz.1).2
  have hu : q.2 ∈ U := (w.mem_source q).mp hz.2
  change w.Z z = spacetime (w.e q)
  conv_lhs => rw [← he]
  rw [WaveAtlas.WaveMap.Z,w.label_apply,χ.left_inv hh,w.chart_apply q.1 hu]
  rfl

include hχ in
theorem wave_pull :
    Chart.MetricPullbackOn w.Z F₀ (Einstein.metric w.G)
      (common C w) (common C w) w.target := by
  let b := box c.origin χ
  have hb := box_atlas c.origin hχ
  have H := C.d.smooth.chart_pullback hb w.atlas
  have he : EqOn w.Z (spacetime ∘ (w.e ∘ b.symm)) (common C w) := wave_read C w
  have ho : IsOpen (common C w) := H.source.isOpen
  have hD : Chart.IsMetricOn F₀ (common C w) :=
    (C.d.block c.origin hχ).ambient.mono ho (common_subset C w)
  rw [wave_ambient]
  refine ⟨hD,cartesian_metric (C.d.smooth.chart_metric w.atlas),
    (spacetime.contDiff.comp_contDiffOn H.smooth).congr he,ho.uniqueDiffOn,Subset.rfl,
    fun z hz => ?_,spacetime.toLinearEquiv.finrank_eq,fun z hz u v => ?_⟩
  · change spacetime.symm (w.Z z) ∈ w.e.target
    rw [he hz,Function.comp_apply,spacetime.symm_apply_apply]
    exact H.mapsTo hz
  · have hd := H.contDiffAt hz
    rw [(he.eventuallyEq_of_mem (ho.mem_nhds hz)).fderiv_eq,he hz,
      fderiv_comp _ spacetime.differentiableAt (hd.differentiableAt (by simp)),
      spacetime.fderiv,cartesian_apply]
    simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      spacetime.symm_apply_apply]
    exact H.metric z hz u v

include hχ in
theorem wave_chart (hx : x ∈ χ.target) (hu : χ.symm x ∈ U) :
    let G := Einstein.metric w.G
    evaluation G w.Z x 0 = 0 ∧ DifferentiableAt ℝ (evaluation G w.Z x) 0 ∧
    ∀ d p Q, fderiv ℝ (evaluation G w.Z x) 0 (d,p,Q) =
      linear (Harmonic.metricMatrix χ D.g) x (Initial.normSq D.metric D.k (χ.symm x)) d p Q := by
  have hw : (0,x) ∈ common C w := by
    refine ⟨(box_target c.origin χ).symm.subset ⟨c.origin.property,hx⟩,?_⟩
    exact (w.mem_source _).mpr hu
  have H := wave_pull C hχ w
  have hs := common_subset C w
  exact ⟨initial_value C hχ H hs hw,initial_differentiable C hχ H hs hw,
    initial_derivative C hχ H hs hw⟩

end Curvature.Graph.Jacobi
