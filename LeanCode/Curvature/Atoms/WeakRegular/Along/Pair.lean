import Curvature.Atoms.FaceMeasure.Smooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Scalar products and directional derivatives along a null face

In `st:strategyoftheproof:weakly-regular`, the ambient components
live on the whole preimage of a chart domain. Evaluation on a smooth
face vector field uses the tangent map on the manifold with boundary.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary
local notation "A" => 𝓡∂ 3
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]
    {V : ∀ p : M, TangentSpace (𝓡∂ 3) p} {U : Set M}

local notation "B" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ F] in
theorem smooth_direction {f : M → F} (ho : IsOpen U) (hf : ContMDiffOn A B ∞ f U)
    (hv : ContMDiffOn A (A).tangent ∞ (fun p => Bundle.TotalSpace.mk' E p (V p)) U) :
    ContMDiffOn A B ∞ (fun p => mfderiv A B f p (V p)) U := by
  have hc := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn).comp hv
    (fun _ hx => hx)
  refine ((contMDiff_snd_tangentBundle_modelSpace F B).comp_contMDiffOn hc).congr ?_
  intro p hp
  change mfderiv A B f p (V p) = mfderivWithin A B f U p (V p)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hp)]

include h

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem smooth_pair_along {X Y : Along J j} (ho : IsOpen U)
    (hx : ∀ r, ContMDiffOn A B ∞ (fun p => chartD J r (j p) (X p))
      (U ∩ j ⁻¹' (extChartAt J r).source))
    (hy : ∀ r, ContMDiffOn A B ∞ (fun p => chartD J r (j p) (Y p))
      (U ∩ j ⁻¹' (extChartAt J r).source)) :
    ContMDiffOn A R ∞ (fun p => g (j p) (X p) (Y p)) U := by
  intro p hp
  let r := j p
  have hr : j p ∈ (extChartAt J r).source := mem_extChartAt_source _
  obtain ⟨G,W,hG⟩ := h.metric.toSmoothMetric.local_extension (j p) r hr
  have hn := inter_mem (ho.mem_nhds hp)
    ((h.smooth p).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hr))
  have hd : ContMDiffAt A B ∞ (extChartAt J r ∘ j) p :=
    contMDiffAt_extChartAt.comp p (h.smooth p)
  have hc := ((hG.metric.smooth.contDiffAt
    (hG.metric.isOpen.mem_nhds hG.mem)).contMDiffAt.comp p hd)
  apply ContMDiffAt.contMDiffWithinAt
  refine ((hc.clm_apply ((hx r).contMDiffAt hn)).clm_apply
    ((hy r).contMDiffAt hn)).congr_of_eventuallyEq ?_
  filter_upwards [hn,hd.continuousAt.preimage_mem_nhds
    (hG.metric.isOpen.mem_nhds hG.mem)] with z hz hz'
  exact (hG.eval hz.2 hz' (X z) (Y z)).symm

end Curvature.Atoms.NullFace
