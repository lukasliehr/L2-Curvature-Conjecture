import Curvature.Weighted.Elliptic.Measure
import Curvature.Green.Weak.Local

/-!
# Local square integrability and chart volume

In `st:weighted-elliptic-b:energy`(3) the local source class
is measured with the Riemannian volume. On each compact chart
set this is equivalent to the Euclidean local class.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Harmonic (metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

namespace Operator
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {u V : M → ℝ} {c d : OpenPartialHomeomorph M X}

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {f : M → ℝ} {K : Set X}
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem compact_square (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M)
    (hf : AEStronglyMeasurable f (volumeMeasure hg)) (hK : IsCompact K) (hs : K ⊆ c.target)
    (h : MemLp (f ∘ c.symm) 2 (volume.restrict K)) :
    MemLp f 2 ((volumeMeasure hg).restrict (c.symm '' K)) := by
  let L := c.symm '' K
  let ν := Coarea.weightedVolume e hc g
  have hm := Coarea.chart_symm_aemeasurable e hg hc
  have hn : c.symm ⁻¹' L =ᵐ[ν] K := by
    have hh : ∀ᵐ x ∂ν, x ∈ c.target :=
      (Coarea.chart_volume_ac e hg hc).1.ae_le (ae_restrict_mem c.open_target.measurableSet)
    filter_upwards [hh] with x hx
    apply propext
    constructor
    · rintro ⟨y,hy,he⟩
      exact c.symm.injOn (hs hy) hx he ▸ hy
    · exact fun hy => mem_image_of_mem _ hy
  have he : (volumeMeasure hg).restrict L = (ν.restrict K).map c.symm := by
    have ht : L ⊆ c.source := image_subset_iff.mpr fun _ hy => c.map_target (hs hy)
    have hl : IsCompact L := hK.image_of_continuousOn (c.continuousOn_symm.mono hs)
    rw [← Measure.restrict_restrict_of_subset ht,volumeMeasure,← Coarea.map_chart_symm e hg hc,
      Measure.restrict_map_of_aemeasurable hm hl.measurableSet,Measure.restrict_congr_set hn]
  obtain ⟨_,C,_,_,hb⟩ := Coarea.chart_density_bounds e hg hc hK hs
  have hν : ν.restrict K ≤ ENNReal.ofReal C • volume.restrict K := by
    unfold ν
    rw [← withDensity_const,Coarea.weightedVolume,
      restrict_withDensity hK.measurableSet,Measure.restrict_restrict_of_subset hs]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Coarea.density_formula e hg hc (hs hx)]
    exact ENNReal.ofReal_le_ofReal (hb x hx).2
  have hh : AEStronglyMeasurable f ((volumeMeasure hg).restrict L) := hf.restrict
  rw [he] at hh ⊢
  exact (memLp_map_measure_iff hh hm.restrict).mpr
    ((h.smul_measure ENNReal.ofReal_ne_top).mono_measure hν)

theorem local_square_iff (hg : IsRiemannian I g) :
    Green.LocalLp (volumeMeasure hg) univ 2 f ↔
      ∀ c ∈ maximalAtlas I ∞ M, LocalL2 (target c) (f ∘ c.symm) := by
  constructor
  · intro h c hc
    exact h.chart hc (subset_univ _)
  intro h
  have hm := measurable_of_charts hg fun c hc => (h c hc).aestronglyMeasurable
  have hi : LocallyIntegrable (fun x => ‖f x‖ ^ 2) (volumeMeasure hg) := by
    intro x
    let c := chartAt X x
    have hc : c ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
    have hx : x ∈ c.source := mem_chart_source X x
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (c.open_target.mem_nhds (c.map_source hx))
    let K := Metric.closedBall (c x) r
    have hk : IsCompact K := isCompact_closedBall _ _
    have hl := compact_square hg hc hm hk hs (h c hc K hs hk)
    refine ⟨c.symm '' K,?_,(memLp_two_iff_integrable_sq_norm hl.1).mp hl⟩
    filter_upwards [c.open_source.mem_nhds hx,(c.continuousAt hx).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hr)] with y hy hy'
    exact ⟨c y,hy',c.left_inv hy⟩
  exact fun _ _ hK => (memLp_two_iff_integrable_sq_norm hm.restrict).mpr
    (hi.integrableOn_isCompact hK)

end Operator
end Curvature.Weighted.Elliptic
