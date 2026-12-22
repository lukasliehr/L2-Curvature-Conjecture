import Curvature.Initial.PacketInput.Basic

/-!
# One induced area for the packet

The graph chart is among the finite-regularity charts of the
diagonal estimates. Its Gram density is the graph density, so the
induced area of the embedded regular level agrees with the one
appearing in (G5) and (G6), for each individual leaf.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketInput
open Angular (Sphere Space planeAt)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field Plane)
open Bounds (GraphData Profile State)
open ScalarAssembly (Phase Comparison)
open DiagonalCaps (Geometry)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open DiagonalCaps (Patch levelArea_restrict)
open EntireGraph (F left_inv)
open Matrix

namespace Base
variable {P : Parameters} {ε : ℝ} (D : Base P ε) (w : Sphere) (s : ℝ)

def chart (y : Plane) : D.geometry.level w s :=
  ⟨F (D.graph.coords w).Q ((D.graph.coords w).slice s) y,by
    rw [show D.geometry.level w s = (D.graph.phase w).level s from rfl,D.graph.level_eq]
    exact ⟨y,rfl⟩⟩

def patch : Patch (D.geometry.phase w) s where
  domain := univ
  image := univ
  chart := D.chart w s
  coord := Parabolic.Graph.horizontal.comp (euclideanOperator (D.graph.coords w).Qᵀ)
  domain_open := isOpen_univ
  image_open := isOpen_univ
  smooth := ((EntireGraph.smooth ((D.graph.coords w).slice_smooth s) _).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).contDiffOn
  maps _ _ := trivial
  maps_back _ _ := trivial
  left y _ := left_inv (D.graph.coords w).orthogonal _ y
  right x _ := by
    apply Subtype.ext
    have hx : x.val ∈ (D.graph.phase w).level s := x.property
    rw [D.graph.level_eq] at hx
    obtain ⟨y,hy⟩ := hx
    change F _ _ (EntireGraph.foot _ x.val) = x.val
    rw [← hy,left_inv (D.graph.coords w).orthogonal _ y]

theorem patch_density (y : Plane) :
    (D.patch w s).density y = (D.graph.coords w).density D.g s y := by
  let c := D.graph.coords w
  have he : (D.patch w s).metric y = RicciCoordinates.form (c.gamma D.g s y) := by
    ext v z
    exact (EntireGraph.pullback (c.slice_smooth s) c.Q D.g y v z).symm
  have hp := D.graph.gamma_positive w s y
  rw [Patch.density,he,metricDensity_of_positive _
    (RicciCoordinates.form_symm (isHermitian_iff_isSymm.mp hp.isHermitian))
    (fun _ hv => Parabolic.Graph.form_positive hp hv)]
  exact congrArg (fun A : RicciCoordinates.Mat 2 => √A.det)
    (RicciCoordinates.gram_form (c.gamma D.g s y))

theorem same_area : D.geometry.area w s = D.graph.area w s := by
  have hm : MeasurableSet (D.geometry.level w s) := by
    change MeasurableSet (univ ∩ {x | D.u (x,w) = s})
    exact MeasurableSet.univ.inter
      (measurableSet_eq_fun (D.graph.spatial w).continuous.measurable measurable_const)
  apply (MeasurableEmbedding.subtype_coe hm).map_injective
  have he : D.geometry.area w s = (D.patch w s).weighted.localMeasure := by
    exact Measure.restrict_univ.symm.trans (levelArea_restrict (D.patch w s))
  rw [he,D.graph.area_eq]
  have hc := (EntireGraph.smooth ((D.graph.coords w).slice_smooth s)
    (D.graph.coords w).Q).continuous.measurable
  ext V hV
  rw [Measure.map_apply measurable_subtype_coe hV,
    DensityChart.localMeasure_apply _ (measurable_subtype_coe hV),
    EntireGraph.area,Measure.map_apply hc hV,EntireGraph.chartArea,withDensity_apply _ (hc hV),
    DensityChart.patch]
  change (∫⁻ y in univ ∩ F (D.graph.coords w).Q ((D.graph.coords w).slice s) ⁻¹' V, ENNReal.ofReal ((D.patch w s).density y)) = _
  rw [univ_inter]
  exact lintegral_congr fun y => congrArg ENNReal.ofReal (D.patch_density w s y)

end Base

end Curvature.Initial.PacketInput
