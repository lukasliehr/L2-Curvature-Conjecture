import Curvature.Geometry.Temporal.Regularity.Lapse
import Curvature.Geometry.Temporal.Second

/-!
# Regular fields of a normal parametrization

For `st:fd010-1:normal-regularity`, the slice diffeomorphism comes from
`Parametrization.diffeo`. The pullback metric and second form have the
required regularity on each spatial chart, and the normal components on
each ambient chart. The lapse has jointly continuous spatial derivatives
of every order. The proof uses the ambient Christoffel symbols of the
open metric representatives at points of the allowed side.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization

open Harmonic (X metricMatrix)
open Parameter (OnBoxes spatial)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)
    {χ : OpenPartialHomeomorph N X}

include P h

theorem second_regular (hχ : χ ∈ maximalAtlas S ∞ N) (i j : Fin 3) :
    OnBoxes (J.carrier ×ˢ χ.target)
      (fun z => metricMatrix χ (P.second h z.1) z.2 i j) := by
  letI := FiniteDimensional.complete ℝ E
  apply P.regular_of_regions
  intro a
  apply Parameter.OnBoxes.of_local
  intro z hz
  obtain ⟨G,U,A⟩ := h.slab.metric.toSmoothMetric.local_extension (inLabels F χ z) a hz.2
  let Y := extChartAt I a ∘ inLabels F χ
  refine ⟨region I J F χ a ∩ Y ⁻¹' U,inter_mem self_mem_nhdsWithin
    ((P.chart_continuous χ a z hz).preimage_mem_nhdsWithin
      (A.metric.isOpen.mem_nhds A.mem)),?_⟩
  intro K V hK hn hv hs
  have hr := hs.trans inter_subset_left
  have hx := P.regular χ hχ a K V hK hn hv hr
  have hB := hx.comp A.metric.isOpen A.metric.smooth (fun _ hw => (hs hw).2)
  have hc := hx.comp A.metric.isOpen A.metric.smooth_christoffel (fun _ hw => (hs hw).2)
  have hD := P.labelD_regular hχ a K V hK hn hv hr
  have hT := P.normal_regular h hχ a K V hK hn hv hr
  have hi := hx.const (Sobolev.axis i)
  have hj := hx.const (Sobolev.axis j)
  have ht := (hT.fderiv_space.clm_apply hi).add ((hc.clm_apply (hD.clm_apply hi)).clm_apply hT)
  refine ((hB.clm_apply ht).clm_apply (hD.clm_apply hj)).neg.congr ?_
  intro y hy
  have hy' : MetricRepresentative I g a (inLabels F χ y) G U :=
    ⟨(hr hy).2,(hs hy).2,A.metric,A.agrees⟩
  exact P.label_second h hχ (hr hy) hy' (Sobolev.axis i) (Sobolev.axis j)

/-- The three regular fields and all spatial words of the lapse in
the original spacetime and label charts. -/
theorem normal_regularity (hχ : χ ∈ maximalAtlas S ∞ N) :
    (∀ a, OnBoxes (region I J F χ a)
      (fun z => chartD I a (inLabels F χ z) (normal I g t (inLabels F χ z)))) ∧
    (∀ i j, OnBoxes (J.carrier ×ˢ χ.target)
      (fun z => metricMatrix χ (P.metric z.1) z.2 i j)) ∧
    (∀ i j, OnBoxes (J.carrier ×ˢ χ.target)
      (fun z => metricMatrix χ (P.second h z.1) z.2 i j)) ∧
    (∀ l, ContinuousOn (spatial l (fun z => lapse I g t (inLabels F χ z)))
      (J.carrier ×ˢ χ.target)) ∧
    (∀ s ∈ J.carrier, ContDiffOn ℝ ∞ (fun x => lapse I g t (inLabels F χ (s,x))) χ.target) ∧
    (∀ z ∈ J.carrier ×ˢ χ.target, 0 < lapse I g t (inLabels F χ z)) :=
  ⟨P.normal_regular h hχ,P.metric_regular h hχ,P.second_regular h hχ,
    P.lapse_spatial_continuous h hχ,P.lapse_smooth h hχ,fun _ _ => h.slab.lapse_pos _⟩

end Curvature.Temporal.Parametrization
