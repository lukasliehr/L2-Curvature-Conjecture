import Curvature.Geometry.Temporal.Regularity.Boxes
import Curvature.Geometry.Temporal.Regularity.Frame
import Curvature.Geometry.Temporal.Regularity.Operations

/-!
# Regularity of the ambient and pullback metric in a label chart

For `st:fd010-1:normal-regularity`, metric germs in an ambient chart
may need different extensions around different points. Work on
relative parameter boxes and then use locality to recover the
regularity of the geometric field on the entire parameter chart.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X metricMatrix)
open Parameter (OnBoxes Regular)
open Chart (Form)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable (P : Parametrization I g J t F) {χ : OpenPartialHomeomorph N X}

include P

theorem labelD_regular (hχ : χ ∈ maximalAtlas S ∞ N) (a : M) :
    OnBoxes (region I J F χ a) (labelD I F χ a) :=
  fun K U hK hn hu hs => (P.regular χ hχ a K U hK hn hu hs).fderiv_space

theorem chart_continuous (χ : OpenPartialHomeomorph N X) (a : M) :
    ContinuousOn (extChartAt I a ∘ inLabels F χ) (region I J F χ a) :=
  (continuousOn_extChartAt _).comp
    ((P.inLabels_continuous χ).mono inter_subset_left) inter_subset_right

theorem regular_of_regions {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : Model → B} (hr : ∀ a : M, OnBoxes (region I J F χ a) f) :
    OnBoxes (J.carrier ×ˢ χ.target) f := by
  apply Parameter.OnBoxes.of_local
  intro z hz
  let a := inLabels F χ z
  have hm : z ∈ region I J F χ a := ⟨hz,mem_extChartAt_source a⟩
  exact ⟨_,P.region_mem hm,hr a⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (h : Space I g J t)
include h

theorem ambient_metric_regular (hχ : χ ∈ maximalAtlas S ∞ N) (a : M) :
    OnBoxes (region I J F χ a)
      (fun z => chartMetric I g a (extChartAt I a (inLabels F χ z))) := by
  apply Parameter.OnBoxes.of_local
  intro z hz
  obtain ⟨G,U,A⟩ := h.slab.metric.toSmoothMetric.local_extension (inLabels F χ z) a hz.2
  let Y := extChartAt I a ∘ inLabels F χ
  refine ⟨region I J F χ a ∩ Y ⁻¹' U,inter_mem self_mem_nhdsWithin
    ((P.chart_continuous χ a z hz).preimage_mem_nhdsWithin
      (A.metric.isOpen.mem_nhds A.mem)),?_⟩
  intro K V hK hn hv hs
  have hr := P.regular χ hχ a K V hK hn hv (hs.trans inter_subset_left)
  refine (hr.comp A.metric.isOpen A.metric.smooth (fun _ hw => (hs hw).2)).congr ?_
  exact fun _ hw => (A.agrees ⟨(extChartAt I a).map_source (hs hw).1.2,(hs hw).2⟩).symm

theorem form_regular (hχ : χ ∈ maximalAtlas S ∞ N) :
    OnBoxes (J.carrier ×ˢ χ.target) (fun z => Atlas.coefficients χ (P.metric z.1) z.2) := by
  apply P.regular_of_regions
  intro a K V hK hn hv hs
  have hD := P.labelD_regular hχ a K V hK hn hv hs
  have hB := P.ambient_metric_regular h hχ a K V hK hn hv hs
  refine (((hB.clm_comp hD).flip.clm_comp hD).flip).congr ?_
  intro z hz
  ext u v
  exact (P.label_metric hχ (hs hz) u v).symm

theorem metric_regular (hχ : χ ∈ maximalAtlas S ∞ N) (i j : Fin 3) :
    OnBoxes (J.carrier ×ˢ χ.target)
      (fun z => metricMatrix χ (P.metric z.1) z.2 i j) := by
  intro K V hK hn hv hs
  have hr := P.form_regular h hχ K V hK hn hv hs
  exact (hr.clm_apply (hr.const (Sobolev.axis i))).clm_apply (hr.const (Sobolev.axis j))

end Curvature.Temporal.Parametrization
