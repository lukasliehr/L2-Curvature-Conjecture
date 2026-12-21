import Curvature.Geometry.Temporal.Endpoints.Coefficients

/-!
# Ambient coefficients on the closed side of a time chart

At a face, only one representative of the ambient metric is needed to
compare the curvature term on a relative neighbourhood of the point.
No field equation is used on the other side.

See `st:fd010-1:normal-velocity`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)
open AlongMap (part)
open NormalEvolution (time space contract connection hessian laplacian normSq)
open Parameter (OnBoxes Regular)

namespace Parametrization
open Chart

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
    {χ : OpenPartialHomeomorph N X} {z : Model}
    (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target)

variable {a : M} {B : E → Form E} {U : Set E}
    (A : MetricRepresentative I g a (inLabels F χ z) B U)

include P in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
  [∀ s : J, IsManifold S ∞ (Leaf J t s)] [∀ s : J, ChartedSpace X (Leaf J t s)] in
theorem position_continuous (ha : inLabels F χ z ∈ (extChartAt I a).source)
    (hz : z ∈ J.carrier ×ˢ χ.target) :
    ContinuousWithinAt (extChartAt I a ∘ inLabels F χ) (J.carrier ×ˢ χ.target) z :=
  (P.chart_continuous χ a z ⟨hz,ha⟩).mono_of_mem_nhdsWithin (P.region_mem ⟨hz,ha⟩)

include P A hz in
omit [IsManifold I ∞ M] [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)] [∀ s : J, ChartedSpace X (Leaf J t s)] in
theorem rep_eventually :
    ∀ᶠ y in 𝓝[J.carrier ×ˢ χ.target] z, MetricRepresentative I g a (inLabels F χ y) B U := by
  filter_upwards [P.region_mem (χ := χ) (a := a) ⟨hz,A.source⟩,
    (P.position_continuous A.source hz).preimage_mem_nhdsWithin
      (A.metric.isOpen.mem_nhds A.mem)] with y hy hy'
  exact ⟨hy.2,hy',A.metric,A.agrees⟩

include P hχ in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
  [∀ s : J, IsManifold S ∞ (Leaf J t s)] [∀ s : J, ChartedSpace X (Leaf J t s)] in
theorem e_regular (a : M) (i : Fin 3) : OnBoxes (region I J F χ a) (P.e χ a i) := by
  intro K V hc hn ho hs
  have H := P.labelD_regular hχ a K V hc hn ho hs
  exact H.clm_apply (H.const (Sobolev.axis i))

include hχ hz in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
  [∀ s : J, IsManifold S ∞ (Leaf J t s)] [∀ s : J, ChartedSpace X (Leaf J t s)] in
theorem e_continuous (ha : inLabels F χ z ∈ (extChartAt I a).source) (i : Fin 3) :
    ContinuousWithinAt (P.e χ a i) (J.carrier ×ˢ χ.target) z :=
  Endpoints.continuous_time (P.region_mem ⟨hz,ha⟩) hz χ.open_target (P.e_regular hχ a i) []

include h hχ hz in
theorem T_continuous (ha : inLabels F χ z ∈ (extChartAt I a).source) :
    ContinuousWithinAt (P.T χ a) (J.carrier ×ˢ χ.target) z :=
  Endpoints.continuous_time (P.region_mem ⟨hz,ha⟩) hz χ.open_target (P.normal_regular h hχ a) []

include h hχ hz in
theorem T_part (ha : inLabels F χ z ∈ (extChartAt I a).source) (i : Fin 3) :
    ContinuousWithinAt (part (space i) (P.T χ a)) (J.carrier ×ˢ χ.target) z := by
  rw [space,Parameter.part_space]
  exact Endpoints.continuous_time (P.region_mem ⟨hz,ha⟩) hz χ.open_target
    (P.normal_regular h hχ a) [i]

include P A hz in
omit [IsManifold I ∞ M] [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)] [∀ s : J, ChartedSpace X (Leaf J t s)] in
theorem gamma_continuous :
    ContinuousWithinAt (fun y => christoffel B (extChartAt I a (inLabels F χ y)))
      (J.carrier ×ˢ χ.target) z := by
  letI := FiniteDimensional.complete ℝ E
  exact (A.metric.smooth_christoffel.continuousOn.continuousAt
    (A.metric.isOpen.mem_nhds A.mem)).comp_continuousWithinAt_of_eq
      (P.position_continuous A.source hz) rfl

include A hχ hz in
omit [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem electric_in_rep (i j : Fin 3) :
    P.electricMatrix h χ z i j =
      let x := extChartAt I a (inLabels F χ z)
      B x (curvatureOp (christoffel B) x (P.T χ a z) (P.e χ a i z) (P.e χ a j z)) (P.T χ a z) := by
  let y := inLabels F χ z
  let V (k : Fin 3) := mfderiv S I (ambient F z.1) (χ.symm z.2)
    (mfderiv S S χ.symm z.2 (Sobolev.axis k))
  let T₀ := normal I g t y
  have hd (k) : P.e χ a k z = chartD I a y (V k) := P.label_deriv hχ ⟨hz,A.source⟩ _
  change h.slab.metric.four y T₀ (V i) T₀ (V j) = _
  rw [h.slab.metric.toSmoothMetric.lower_mixed,hd i,hd j]
  exact (A.eval A.source A.mem _ T₀).symm.trans
    (congrArg (fun u => B _ u (chartD I a y T₀))
      (h.slab.metric.toSmoothMetric.mixed_eq h.atlas A T₀ (V i) (V j)))

include A hχ hz in
theorem electric_continuous (i j : Fin 3) :
    ContinuousWithinAt (fun y => P.electricMatrix h χ y i j) (J.carrier ×ˢ χ.target) z := by
  letI := FiniteDimensional.complete ℝ E
  have hpos := P.position_continuous A.source hz
  have hB := (A.metric.smooth.continuousOn.continuousAt
    (A.metric.isOpen.mem_nhds A.mem)).comp_continuousWithinAt_of_eq hpos rfl
  have hR := ((contDiffOn_curvatureOp A.metric.isOpen A.metric.smooth_christoffel).continuousOn.continuousAt
    (A.metric.isOpen.mem_nhds A.mem)).comp_continuousWithinAt_of_eq hpos rfl
  have hT := P.T_continuous h hχ hz A.source
  have he := P.e_continuous hχ hz A.source
  have hc := (hB.clm_apply (((hR.clm_apply hT).clm_apply (he i)).clm_apply (he j))).clm_apply hT
  apply hc.congr_of_eventuallyEq _ (P.electric_in_rep h hχ hz A i j)
  filter_upwards [self_mem_nhdsWithin,P.rep_eventually hz A] with y hy hA
  exact P.electric_in_rep h hχ hy hA i j

end Parametrization
end Curvature.Temporal
