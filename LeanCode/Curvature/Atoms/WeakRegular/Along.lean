import Curvature.Atoms.WeakRegular.Along.Intrinsic

/-!
# Smooth ambient covariant derivatives on a null face

For `st:strategyoftheproof:weakly-regular`, take the directional
derivative on the face and the connection on the ambient spacetime.
The formulas apply up to both caps. No extension of the null
generator as a vector field on spacetime is used.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary
open Hypersurface (derivativeAlong)
local notation "A" => 𝓡∂ 3

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]
    (r : N) {V : ∀ p : M, TangentSpace (𝓡∂ 3) p} {U : Set M}
    (ho : IsOpen U) (hv : ContMDiffOn A (A).tangent ∞
      (fun p => Bundle.TotalSpace.mk' E p (V p)) U)

local notation "B" => 𝓘(ℝ,F)

include h ho hv

theorem smooth_derivative_along {Y : Along J j}
    (hy : ContMDiffOn A B ∞ (fun p => chartD J r (j p) (Y p))
      (U ∩ j ⁻¹' (extChartAt J r).source)) :
    ContMDiffOn A B ∞ (fun p => chartD J r (j p)
      (derivativeAlong A J h.metric.toSmoothMetric j Y p (V p)))
      (U ∩ j ⁻¹' (extChartAt J r).source) := by
  let D := U ∩ j ⁻¹' (extChartAt J r).source
  let Z := fun p => chartD J r (j p) (Y p)
  let c := extChartAt J r ∘ j
  have hd : IsOpen D := ho.inter ((isOpen_extChartAt_source r).preimage h.smooth.continuous)
  have hc : ContMDiffOn A B ∞ c D := contMDiffOn_extChartAt.comp h.smooth.contMDiffOn
    (fun _ hz => (extChartAt_source (I := J) r).le hz.2)
  have hz : ContMDiffOn A B ∞ (fun p => mvfderiv A Z p (V p)) D :=
    smooth_direction hd hy (hv.mono inter_subset_left)
  have hu : ContMDiffOn A B ∞ (fun p => mvfderiv A c p (V p)) D :=
    smooth_direction hd hc (hv.mono inter_subset_left)
  intro p hp
  obtain ⟨G,W,hG⟩ := h.metric.toSmoothMetric.local_extension (j p) r hp.2
  have hn := hd.mem_nhds hp
  have hΓ := (hG.metric.smooth_christoffel.contDiffAt
    (hG.metric.isOpen.mem_nhds hG.mem)).contMDiffAt.comp p (hc.contMDiffAt hn)
  apply ContMDiffAt.contMDiffWithinAt
  refine ((hz.contMDiffAt hn).add ((hΓ.clm_apply (hu.contMDiffAt hn)).clm_apply
    (hy.contMDiffAt hn))).congr_of_eventuallyEq ?_
  filter_upwards [hn,(hc.continuousOn.continuousAt hn).preimage_mem_nhds
    (hG.metric.isOpen.mem_nhds hG.mem)] with z hz' hW
  have hg : MetricRepresentative J g r (j z) G W :=
    ⟨hz'.2,hW,hG.metric,hG.agrees⟩
  have hj := h.smooth.mdifferentiable (by simp) z
  have he : mvfderiv A c z (V z) = chartD J r (j z) (mfderiv A J j z (V z)) :=
    mfderiv_comp_apply z (mdifferentiableAt_extChartAt
      ((extChartAt_source (I := J) r).le hz'.2)) hj (V z)
  have hm := derivative_chart h.metric.toSmoothMetric hj hg (Y := Y)
    ((hy.contMDiffAt (hd.mem_nhds hz')).mdifferentiableAt (by simp)) (V z)
  rw [← he] at hm
  exact hm

theorem smooth_generator_derivative :
    ContMDiffOn A B ∞ (fun p => chartD J r (j p)
      (derivativeAlong A J h.metric.toSmoothMetric j h.L p (V p)))
      (U ∩ j ⁻¹' (extChartAt J r).source) :=
  h.smooth_derivative_along r ho hv ((h.smooth_generator r).mono inter_subset_right)

theorem smooth_normal_derivative :
    ContMDiffOn A B ∞ (fun p => chartD J r (j p)
      (derivativeAlong A J h.metric.toSmoothMetric j
        (fun z => normal J g t (j z)) p (V p)))
      (U ∩ j ⁻¹' (extChartAt J r).source) :=
  h.smooth_derivative_along r ho hv
    (((h.metric.toSmoothMetric.smooth_normal h.clock h.timelike).restricted_smooth
      h.smooth r).mono inter_subset_right)

theorem smooth_space_derivative :
    ContMDiffOn A B ∞ (fun p => chartD J r (j p)
      (derivativeAlong A J h.metric.toSmoothMetric j
        (fun z => h.L z - normal J g t (j z)) p (V p)))
      (U ∩ j ⁻¹' (extChartAt J r).source) := by
  apply h.smooth_derivative_along r ho hv
  simp only [map_sub]
  exact ((h.smooth_generator r).sub
    ((h.metric.toSmoothMetric.smooth_normal h.clock h.timelike).restricted_smooth
      h.smooth r)).mono inter_subset_right

end Curvature.Atoms.NullFace
