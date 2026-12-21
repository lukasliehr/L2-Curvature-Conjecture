import Curvature.WaveAtlas.IntervalProduct.Charts
import Curvature.Registration.ProductIsometry.Smooth

/-!
# Products of arbitrary nondegenerate intervals and spatial manifolds

Lemma `st:fm203-1:interval-product`. Use a scoped half-line atlas,
including on intervals with missing endpoints. The only boundary
points are products of included endpoints with spatial labels.
Restriction to a subinterval has the very same real-time value.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Time.Domain

variable (J : Domain)

def preferred (s : J) := (Time.Chart.cover s).choose

theorem mem_preferred (s : J) : s ∈ (J.preferred s).source := (Time.Chart.cover s).choose_spec

@[implicit_reducible] def charts : ChartedSpace HalfLine J where
  atlas := range fun a => (J.preferred a).halfChart
  chartAt a := (J.preferred a).halfChart
  mem_chart_source a := J.mem_preferred a
  chart_mem_atlas a := ⟨a,rfl⟩

attribute [local instance] charts

theorem coordinate (a s : J) (hs : s ∈ (extChartAt halfModel a).source) :
    extChartAt halfModel a s = (J.preferred a).into s.val := by
  rw [extChartAt_source] at hs
  exact (J.preferred a).half_forward hs

theorem manifold : IsManifold halfModel ∞ J := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  let C := J.preferred a
  let D := J.preferred b
  apply (D.into_smooth.comp C.out_smooth).contDiffOn.congr
  intro x hx
  have he : halfModel (halfModel.symm x) = x := halfModel.right_inv hx.2
  change (D.halfChart (C.halfChart.symm (halfModel.symm x))).val = _
  have hh : C.halfChart.symm (halfModel.symm x) ∈ D.source := hx.1.2
  have ht : halfModel.symm x ∈ C.halfChart.target := hx.1.1
  rw [D.half_forward hh,C.half_backward ht]
  exact congrArg (D.into ∘ C.out) he

attribute [local instance] manifold

theorem boundary_half : halfModel.boundary J = J.coord ⁻¹' J.ends := by
  ext s
  change halfModel.IsBoundaryPoint s ↔ s.val ∈ J.ends
  rw [ModelWithCorners.isBoundaryPoint_iff,J.coordinate s s (mem_extChartAt_source _),
    range_halfModel,frontier_Ici,mem_singleton_iff]
  exact (J.preferred s).zero_iff (J.mem_preferred s)

variable {K : Domain} (h : J.carrier ⊆ K.carrier)

theorem inclusion_extensions : HasChartExtensions halfModel halfModel (J.inclusion h) := by
  intro s a b ha hb
  rw [extChartAt_source] at hb
  let A := J.preferred a
  let B := K.preferred b
  let U := (J.inclusion h) ⁻¹' B.source
  have ho : IsOpen U := B.open_source.preimage (J.inclusion_continuous h)
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp ho
  have he' : s.val ∈ V := show s ∈ (Subtype.val : J → ℝ) ⁻¹' V by rw [he]; exact hb
  refine ⟨B.into ∘ A.out,A.out ⁻¹' V,hV.preimage A.out_smooth.continuous,?_,
    (B.into_smooth.comp A.out_smooth).contDiffOn,?_,?_⟩
  · rw [mem_preimage,J.coordinate _ _ ha]
    exact (A.out_into s.val).symm ▸ he'
  · intro z hz hv
    rw [mem_preimage,J.coordinate _ _ hz] at hv
    change A.out (A.into z.val) ∈ V at hv
    rw [A.out_into] at hv
    rw [extChartAt_source]
    exact show z ∈ U by rw [← he]; exact hv
  · intro z hz hv
    rw [mem_preimage,J.coordinate _ _ hz] at hv
    change A.out (A.into z.val) ∈ V at hv
    rw [A.out_into] at hv
    have hu : z ∈ U := by rw [← he]; exact hv
    have hw : J.inclusion h z ∈ (extChartAt halfModel b).source := by rw [extChartAt_source]; exact hu
    rw [Function.comp_apply,J.coordinate _ _ hz,K.coordinate _ _ hw]
    exact congrArg B.into (A.out_into z.val)

theorem inclusion_smooth : ContMDiff halfModel halfModel ∞ (J.inclusion h) :=
  (J.inclusion_extensions h).smooth_of_continuous (J.inclusion_continuous h)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem product_inclusion :
    ContMDiff (halfModel.prod 𝓘(ℝ,E)) (halfModel.prod 𝓘(ℝ,E)) ∞
      (Prod.map (J.inclusion h) (id : M → M)) :=
  (J.inclusion_smooth h).prodMap contMDiff_id

theorem interval_product [T2Space M] [SecondCountableTopology M] :
    T2Space (J × M) ∧ SecondCountableTopology (J × M) ∧
    IsManifold (halfModel.prod 𝓘(ℝ,E)) ∞ (J × M) ∧
    (halfModel.prod 𝓘(ℝ,E)).boundary (J × M) = (J.coord ⁻¹' J.ends) ×ˢ univ := by
  refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
  rw [ModelWithCorners.boundary_of_boundaryless_right,J.boundary_half]
  rfl

end Curvature.Time.Domain
