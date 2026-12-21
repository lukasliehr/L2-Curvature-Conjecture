import Curvature.Geometry.Temporal.Interior.Patch

/-!
# Identification with the normal chart equations

For `st:fd010-1:normal-velocity`, the ambient chart represents the
geometric metric, second form, electric curvature and Ricci values.
The spatial chart derivative is the actual frame used by the normal
evolution theorem.
-/

open Filter Set Manifold IsManifold
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal.Interior.Patch

open Harmonic (X)
open Chart (Form IsMetricOn christoffel)
open NormalEvolution (time space)
open AlongMap (part)
open Sobolev (axis)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable {χ : OpenPartialHomeomorph N X} {a : M} {z : Model}
    {B : E → Form E} {O : Set Model} {P : Parametrization I g J t F}
    (R : Patch P χ a B O) [IsManifold I ∞ M]

local notation "Y" => position I F χ a

include R

theorem metric_eq (hz : z ∈ O) : NormalEvolution.metric (field B) Y z = P.G χ z := by
  obtain ⟨U,A⟩ := R.representative _ hz
  ext i j
  change B (Y z) (NormalEvolution.tangent E Y i z) (NormalEvolution.tangent E Y j z) = _
  rw [R.tangent hz,R.tangent hz]
  have hb : B (Y z) = chartMetric I g a (Y z) :=
    A.agrees ⟨(extChartAt I a).map_source A.source,A.mem⟩
  rw [hb]
  exact P.label_metric R.atlas (R.chart hz) (axis i) (axis j)

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] (h : Space I g J t)
include h

theorem data :
    NormalEvolution.Data (field B) O Y (vector Y (P.T χ a)) (P.n χ) := by
  refine ⟨h.slab.dimension,R.isOpen, (P.chart_continuous χ a).mono R.chart,
    fun _ hξ => chart_regular R.position_regular hξ,
    fun _ hξ => vector_regular R.position_regular (R.normal_regular h) hξ,
    ?_,?_,?_,?_,?_⟩
  · intro s x hx
    have hz : (s,x) ∈ O := hx
    exact (P.lapse_smooth h R.atlas s (R.chart hz).1.1).mono
      (fun _ hy => (R.chart hy).1.2) _ hx
  · intro z hz
    rw [R.metric_eq hz]
    exact P.G_posDef h R.atlas (R.chart hz).1
  · intro z hz
    obtain ⟨_,A⟩ := R.representative _ hz
    exact (A.eval A.source A.mem _ _).trans (h.slab.unit _)
  · intro z hz i
    obtain ⟨_,A⟩ := R.representative _ hz
    have hb : B (Y z) = chartMetric I g a (Y z) :=
      A.agrees ⟨(extChartAt I a).map_source A.source,A.mem⟩
    change B (Y z) (P.T χ a z) (NormalEvolution.tangent E Y i z) = 0
    rw [R.tangent hz,hb]
    exact P.label_orthogonal h R.atlas (R.chart hz) (axis i)
  · intro z hz
    exact (velocity_eq (R.position_diff hz) (time 3)).trans (R.speed hz)

theorem second_eq (hz : z ∈ O) :
    NormalEvolution.second (smooth R.metric) (vector Y (P.T χ a)) z = P.K h χ z := by
  obtain ⟨U,A⟩ := R.representative _ hz
  ext i j
  change -B (Y z) (AlongMap.D (smooth R.metric) (space i) (vector Y (P.T χ a)) z)
      (NormalEvolution.tangent E Y j z) =
    Atlas.coefficients χ (P.second h z.1) z.2 (axis i) (axis j)
  rw [D_model R.metric,R.tangent hz, P.label_second h R.atlas (R.chart hz) A]
  change -B (Y z) (AlongMap.coordinateD (christoffel B) Y (space i) (P.T χ a) z)
    (P.e χ a j z) = _
  rw [AlongMap.coordinateD,R.part_e hz,part_space (R.normal_diff h hz)]
  rfl

omit [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem electric_eq (hz : z ∈ O) :
    NormalEvolution.electric (smooth R.metric) (vector Y (P.T χ a)) z =
      P.electricMatrix h χ z := by
  obtain ⟨U,A⟩ := R.representative _ hz
  ext i j
  rw [NormalEvolution.electric,Matrix.of_apply,R.tangent hz,R.tangent hz,four_eq R.metric]
  rw [Parametrization.e,Parametrization.e,labelD,P.label_deriv R.atlas (R.chart hz),
    P.label_deriv R.atlas (R.chart hz)]
  rw [Parametrization.electricMatrix,Matrix.of_apply,Parametrization.electric,
    SmoothMetric.four]
  erw [h.slab.metric.toSmoothMetric.jet_eq h.atlas A]
  rfl

omit [IsManifold S ∞ N] [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem ricci_eq (hz : z ∈ O) :
    (smooth R.metric).ricciValue (Y z) (P.T χ a z) (P.T χ a z) = P.normalRicci h χ z := by
  obtain ⟨U,A⟩ := R.representative _ hz
  rw [Interior.ricci_eq R.metric]
  exact (h.slab.metric.toSmoothMetric.ricciValue_on h.atlas A A.source A.mem _ _).symm

end Curvature.Temporal.Interior.Patch
