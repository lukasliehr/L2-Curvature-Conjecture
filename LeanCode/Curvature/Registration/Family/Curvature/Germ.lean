import Curvature.Registration.Family.Curvature.Basic
import Curvature.DivCurl.Extension.Collar

/-!
# Ambient jets in chart representatives on the strip

For `st:fd188-2:caps`, any smooth representative in the chart
centred at the image point computes the whole differential and
pulls the metric back to the same bilinear form at all nearby
points on the retained side.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.FamilyGeometry

open Harmonic (X)
open Temporal (Model)
open Scalar (Target)
open Chart (Form IsMetricOn curvatureJet MetricPullbackOn)
open DivCurl.Collar (pulled)
local notation "A" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,Model)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold A ∞ M] {g : BilinearField A M}
    {D : Set Model} {z : Model} {f : Model → M}

structure Germ (hg : SmoothMetric A g) (f : Model → M) (D : Set Model) (z : Model) where
  φ : Model → Target
  U : Set Model
  V : Set Target
  openSet : IsOpen U
  mem : z ∈ U
  smooth : ContDiffOn ℝ ∞ φ U
  metric : MetricRepresentative A g (f z) (f z) (hg.representative (f z)) V
  target : MapsTo φ U V
  chart : MapsTo f (D ∩ U) (extChartAt A (f z)).source
  agrees : EqOn φ (extChartAt A (f z) ∘ f) (D ∩ U)
  differentiable : MDifferentiableOn D₄ A f D
  unique : UniqueDiffOn ℝ D

namespace Germ

theorem exists_germ (hg : SmoothMetric A g) (hz : z ∈ D)
    (hu : UniqueDiffOn ℝ D) (hf : ContMDiffOn D₄ A ∞ f D)
    (he : Coarea.ExtendsAt ∞ D z (extChartAt A (f z) ∘ f)) :
    Nonempty (Germ hg f D z) := by
  obtain ⟨φ,W,ho,hm,hφ,ha⟩ := he
  obtain ⟨V,hV⟩ := hg.representative_spec (f z)
  have hc := (hf.continuousOn z hz).preimage_mem_nhdsWithin
    (extChartAt_source_mem_nhds (I := A) (f z))
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hc
  obtain ⟨Y,hY,hy,hy'⟩ := _root_.mem_nhds_iff.mp hU
  have hv : φ z ∈ V := by rw [ha ⟨hz,hm⟩]; exact hV.mem
  exact ⟨⟨φ,(W ∩ φ ⁻¹' V) ∩ Y,V,(hφ.continuousOn.isOpen_inter_preimage ho
    hV.metric.isOpen).inter hy,⟨⟨hm,hv⟩,hy'⟩,hφ.mono (fun _ hx => hx.1.1),hV,
    fun _ hx => hx.1.2,fun _ hx => hsub ⟨hY hx.2.2,hx.1⟩,
    fun _ hx => ha ⟨hx.1,hx.2.1.1⟩,hf.mdifferentiableOn (by simp),hu⟩⟩

variable {hg : SmoothMetric A g} (B : Germ hg f D z) {w : Model}

theorem derivative (hw : w ∈ D ∩ B.U) (v : Model) :
    fderiv ℝ B.φ w v = chartD A (f z) (f w) (mfderivWithin D₄ A f D w v) := by
  have he : B.φ =ᶠ[𝓝[D] w] extChartAt A (f z) ∘ f :=
    B.agrees.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (B.openSet.mem_nhds hw.2)))
  have ht : MDifferentiableAt A 𝓘(ℝ,Target) (extChartAt A (f z)) (f w) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source A]; exact B.chart hw)
  have h := mfderiv_comp_mfderivWithin w ht (B.differentiable w hw.1)
    (B.unique w hw.1).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,← he.fderivWithin_eq_of_mem hw.1,
    fderivWithin_eq_fderiv (B.unique _ hw.1)
      ((B.smooth.contDiffAt (B.openSet.mem_nhds hw.2)).differentiableAt (by simp))] at h
  exact DFunLike.congr_fun h v

theorem metric_apply (hw : w ∈ D ∩ B.U) (u v : Model) :
    pulled B.φ (hg.representative (f z)) w u v =
      g (f w) (mfderivWithin D₄ A f D w u) (mfderivWithin D₄ A f D w v) := by
  have he : B.φ w = extChartAt A (f z) (f w) := B.agrees hw
  have hv := B.target hw.2
  rw [he] at hv
  change hg.representative (f z) (B.φ w) (fderiv ℝ B.φ w u) (fderiv ℝ B.φ w v) = _
  rw [he,B.derivative hw,B.derivative hw,B.metric.eval (B.chart hw) hv]

theorem jet (hz : z ∈ D) (k : ℕ) (v : Fin (4+k) → Model) :
    curvatureJet (hg.representative (f z)) k (B.φ z) (fun i => fderiv ℝ B.φ z (v i)) =
      hg.jet k (f z) (fun i => mfderivWithin D₄ A f D z (v i)) := by
  have hm := show z ∈ D ∩ B.U from ⟨hz,B.mem⟩
  rw [B.agrees hm]
  simp_rw [B.derivative hm]
  rfl

theorem injective (hz : z ∈ D) (hi : Function.Injective (mfderivWithin D₄ A f D z)) :
    Function.Injective (fderiv ℝ B.φ z) := by
  intro u v he
  rw [B.derivative ⟨hz,B.mem⟩,B.derivative ⟨hz,B.mem⟩] at he
  exact hi ((chartD_invertible A (mem_extChartAt_source (f z))).injective he)

end Germ
end Curvature.Registration.FamilyGeometry
