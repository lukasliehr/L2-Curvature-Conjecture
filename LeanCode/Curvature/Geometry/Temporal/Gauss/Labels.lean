import Curvature.Geometry.Temporal.Gauss.Slice
import Curvature.Geometry.Temporal.Second

/-!
# Contracted Gauss on a parametrized level

For `st:fd010-1:normal-consequences`, the spacelike immersion supplies
all smoothness in the spatial coordinates. The extended ambient metric
is used only near the selected point. Second forms agree there by the
formula for the derivative of the normal along the map.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)
open Chart Atlas

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [IsManifold S ∞ N] (P : Parametrization I g J t F) (h : Space I g J t)
    {z : Model} {χ : OpenPartialHomeomorph N X} {a : M} {G : E → Form E} {V : Set E}

include h P in
theorem gauss_data (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ region I J F χ a)
    (A : MetricRepresentative I g a (inLabels F χ z) G V) :
    let f := fun y => extChartAt I a (inLabels F χ (z.1,y))
    let B := fun y => chartD I a (inLabels F χ (z.1,y)) (normal I g t (inLabels F χ (z.1,y)))
    ∃ U, z.2 ∈ U ∧ Gauss.Data f B G (coefficients χ (P.metric z.1)) U V := by
  let s : J := ⟨z.1,hz.1.1⟩
  let Y := fun x => inLabels F χ (s.val,x)
  let f := fun x => extChartAt I a (Y x)
  let B := fun x => chartD I a (Y x) (normal I g t (Y x))
  let D := χ.target ∩ Y ⁻¹' (extChartAt I a).source
  let U := D ∩ f ⁻¹' V
  have H := P.spacelike h s
  have ho : IsOpen D := χ.isOpen_inter_preimage_symm
    ((isOpen_extChartAt_source a).preimage H.smooth.continuous)
  have hc := (contMDiffOn_symm_of_mem_maximalAtlas hχ).mono (show D ⊆ χ.target from inter_subset_left)
  have hf : ContDiffOn ℝ ∞ f D := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_extChartAt (I := I) (x := a)).comp (H.smooth.comp_contMDiffOn hc) (fun _ hx => by rw [← extChartAt_source I]; exact hx.2))
  have hb : ContDiffOn ℝ ∞ B D := contMDiffOn_iff_contDiffOn.mp
    ((H.normal_smooth a).comp hc (fun _ hx => hx.2))
  have hu : IsOpen U := hf.continuousOn.isOpen_inter_preimage ho A.metric.isOpen
  have hU : z.2 ∈ U := ⟨⟨hz.1.2,A.source⟩,A.mem⟩
  have hreg (x) (hx : x ∈ U) : (s.val,x) ∈ region I J F χ a :=
    ⟨⟨s.property,hx.1.1⟩,hx.1.2⟩
  have he (x) (hx : x ∈ U) : G (f x) = chartMetric I g a (f x) :=
    A.agrees ⟨(extChartAt I a).map_source hx.1.2,hx.2⟩
  have d : Gauss.Data f B G (coefficients χ (P.metric z.1)) U V := by
    refine ⟨by rw [H.ambient_dim,H.spatial_dim],A.metric,
      ((P.riemannian h s).chart_metric hχ).mono hu (fun _ hx => hx.1.1),
      fun x hx => P.label_metric_positive (z := (s.val,x)) h hχ ⟨s.property,hx.1.1⟩,fun _ hx => hx.2,
      hf.mono inter_subset_left,hb.mono inter_subset_left,?_,?_,?_⟩
    · intro x hx
      exact (A.eval hx.1.2 hx.2 (normal I g t (Y x)) (normal I g t (Y x))).trans (h.slab.unit _)
    · intro x hx w
      rw [he x hx]
      exact P.label_orthogonal (z := (s.val,x)) h hχ (hreg x hx) w
    · intro x hx w r
      rw [he x hx]
      exact (P.label_metric (z := (s.val,x)) hχ (hreg x hx) w r).symm
  exact ⟨U,hU,d⟩

include h in
theorem gauss_coordinates (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ region I J F χ a)
    (A : MetricRepresentative I g a (inLabels F χ z) G V) (u v : X) :
    let p := inLabels F χ z
    let y := extChartAt I a p
    let n := chartD I a p (normal I g t p)
    let L := labelD I F χ a z
    let H := coefficients χ (P.metric z.1)
    let k := coefficients χ (P.second h z.1) z.2
    curvatureValue G y n (L u) n (L v) =
      ricci H z.2 u v - ricci G y (L u) (L v) +
      traceL ((H z.2).inverse.comp k) * k u v - k u ((H z.2).inverse (k v)) := by
  obtain ⟨U,hU,d⟩ := P.gauss_data h hχ hz A
  exact d.contracted hU (k := coefficients χ (P.second h z.1) z.2)
    (fun w r => P.label_second h hχ hz A w r) u v

end Curvature.Temporal.Parametrization
