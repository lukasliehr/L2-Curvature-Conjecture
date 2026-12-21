import Curvature.Regional.Balance.Basic
import Curvature.Registration.Family.Curvature.Germ
import Curvature.Bel.Region.Extension

/-!
# Metric and curvature pullback in a comparison chart

The reference manifold can have either sign of the clock interval.
Its comparison chart is differentiated within the actual parameter
domain, retaining all four directions at the upper face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool}

namespace Chart
open Curvature.Chart (Form IsMetricOn MetricPullbackOn)
open Registration.FamilyGeometry (Germ)
variable {R : UnitSlab terminal} {B : Region} (A : Chart R B) {z : ChartPoint}

abbrev Patch (z : ChartPoint) := Germ R.C.metric.toSmoothMetric A.Y B.O z

theorem germ (hz : z ∈ B.O) : Nonempty (A.Patch z) :=
  Germ.exists_germ _ hz B.unique A.smooth (A.germs z hz _ (mem_extChartAt_source _))

theorem pullback (H : A.Patch z) {G : ChartPoint → Form ChartPoint}
    {U : Set ChartPoint} (hG : IsMetricOn G U) (he : EqOn G B.g (B.O ∩ U)) :
    MetricPullbackOn H.φ G (R.C.metric.representative (A.Y z))
      (B.O ∩ (U ∩ H.U)) (U ∩ H.U) H.V := by
  have ho := hG.isOpen.inter H.openSet
  refine ⟨hG.mono ho inter_subset_left,H.metric.metric,H.smooth.mono inter_subset_right,
    B.unique.inter ho,inter_subset_right,fun _ hy => H.target hy.2.2,
    Einstein.spacetime.toLinearEquiv.finrank_eq,?_⟩
  intro w hw u v
  rw [he ⟨hw.1,hw.2.1⟩]
  exact ((H.metric_apply ⟨hw.1,hw.2.2⟩ u v).trans (A.metric _ hw.1 _ _)).symm

theorem curvature (hz : z ∈ B.O) (u v w y : ChartPoint) :
    letI := tangent_finite L (A.Y z)
    Bel.value (B.curvature z) u v w y =
      Bel.value (R.C.metric.jetTensor 0 (A.Y z)) (A.dY z u) (A.dY z v) (A.dY z w)
        (A.dY z y) := by
  letI := tangent_finite L (A.Y z)
  obtain ⟨H⟩ := A.germ hz
  obtain ⟨U,hu,hG,he,_⟩ := B.germ_spec hz
  have h := A.pullback H hG he
  let V : Fin (4+0) → ChartPoint := ![u,v,w,y]
  have hc := (h.curvatureJet_map 0 ⟨hz,hu,H.mem⟩ V).trans (H.jet hz 0 V)
  rw [Bel.value,B.curvature_eq hz hG hu he,Bel.value,SmoothMetric.jetTensor,
    LinearEquiv.apply_symm_apply]
  have hV : (fun i => A.dY z (V i)) =
      ![A.dY z u,A.dY z v,A.dY z w,A.dY z y] := by
    funext i
    fin_cases i <;> rfl
  change _ = R.C.metric.jet 0 (A.Y z) ![A.dY z u,A.dY z v,A.dY z w,A.dY z y]
  rw [← hV]
  exact hc

theorem derivative_pull (hz : z ∈ B.O) (u : ChartPoint) :
    A.dY z (Bel.Region.D B.O B.g B.T z u) =
      R.C.metric.vectorDerivative R.T (A.Y z) (A.dY z u) := by
  obtain ⟨P⟩ := A.germ hz
  obtain ⟨U,hu,hG,he,_⟩ := B.germ_spec hz
  have H := A.pullback P hG he
  obtain ⟨X,V,hX⟩ := R.C.metric.smooth_normal R.C.clock R.C.timelike
    (A.Y z) (A.Y z) (mem_extChartAt_source _)
  obtain ⟨T,W,ho,hm,hT,ht⟩ := B.smoothT z hz
  let K := P.U ∩ P.φ ⁻¹' V
  have hk : IsOpen K :=
    P.smooth.continuousOn.isOpen_inter_preimage P.openSet hX.isOpen
  let D := (B.O ∩ (U ∩ P.U)) ∩ (W ∩ K)
  have hD : D ⊆ B.O ∩ (U ∩ P.U) := inter_subset_left
  have hd : z ∈ D := by
    refine ⟨⟨hz,hu,P.mem⟩,hm,P.mem,?_⟩
    rw [mem_preimage,P.agrees ⟨hz,P.mem⟩]
    exact hX.mem
  have J : MetricPullbackOn P.φ (B.germ hz) (R.C.metric.representative (A.Y z))
      D (U ∩ P.U) P.V :=
    ⟨H.source,H.target,H.smooth,H.unique.inter (ho.inter hk),hD.trans H.subset,
      H.mapsTo.mono_left hD,H.dim,fun _ hw => H.metric _ (hD hw)⟩
  have hp (w) (hw : w ∈ D) : fderiv ℝ P.φ w (T w) = X (P.φ w) := by
    have hu' : w ∈ B.O ∩ P.U := ⟨hw.1.1,hw.1.2.2⟩
    have ha : P.φ w = extChartAt L (A.Y z) (A.Y w) := P.agrees hu'
    have hm' : extChartAt L (A.Y z) (A.Y w) ∈ V := ha ▸ (show P.φ w ∈ V from hw.2.2.2)
    rw [ht ⟨hw.1.1,hw.2.1⟩,P.derivative hu',ha,hX.eval (P.chart hu') hm',A.observer _ hw.1.1]
  have hx : DifferentiableAt ℝ X (P.φ z) :=
    (hX.smooth.contDiffAt (hX.isOpen.mem_nhds hd.2.2.2)).differentiableAt (by simp)
  have H' := J.direction_map hp hd ((hT.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp))
    hx u
  have HΓ : Bel.Region.connection B.O B.g z u (B.T z) =
      Curvature.Chart.christoffel (B.germ hz) z u (T z) := by
    rw [Bel.Region.connection,Bel.ChartSmooth.derivative_eq B.unique hG.isOpen hG.smooth he hz hu,
      ← he ⟨hz,hu⟩,ht ⟨hz,hm⟩]
    rfl
  have hz' : z ∈ B.O ∩ P.U := ⟨hz,P.mem⟩
  apply (chartD_invertible L P.metric.source).injective
  unfold dY
  rw [Bel.Region.D,Bel.ChartSmooth.derivative_eq B.unique ho hT ht hz hm,HΓ]
  erw [← P.derivative hz',H',P.derivative hz',P.agrees hz']
  exact (R.C.metric.toSmoothMetric.vectorDerivative_eval R.C.atlas
    (R.C.metric.smooth_normal R.C.clock R.C.timelike) P.metric hX _).symm

theorem second (hz : z ∈ B.O) (u v : ChartPoint) :
    B.k z u v = R.C.second (A.Y z) (A.dY z u) (A.dY z v) := by
  rw [Bel.Region.k,Bel.Region.second,← A.metric _ hz]
  exact congrArg (fun w => -R.g (A.Y z) w (A.dY z v)) (A.derivative_pull hz u)

end Chart
end Curvature.Regional.Balance
