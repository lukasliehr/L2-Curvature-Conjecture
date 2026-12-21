import Curvature.Bel.Balance.Initial
import Curvature.Bel.Realization
import Curvature.Bel.Cuts.Signed

/-!
# Signed bulk integral on a compact comparison cut

Lemma 19.45 (`st:fd021-1:comparison-balance`). Restrict the measures
first. The density need only be measurable on the given chart and the
coordinate-to-geometric comparison uses the identity map.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
variable (R : Region) {P : ChartPoint → ChartPoint →L[ℝ] ℝ} {K : Set ChartPoint}

theorem volume_restrict (hm : MeasurableSet K) (hs : K ⊆ R.O) :
    R.volumeMeasure.restrict K =
      ((MeasureTheory.volume : Measure ChartPoint).restrict K).withDensity
        (fun p => ENNReal.ofReal (R.density p)) := by
  rw [volumeMeasure,restrict_withDensity hm,Measure.restrict_restrict_of_subset hs]

theorem volume_compact (hk : IsCompact K) (hs : K ⊆ R.O) : R.volumeMeasure K < ⊤ := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x,hx,he⟩ := hk.exists_isMaxOn h (R.smooth_density.smoothOn.continuousOn.mono hs)
  rw [volumeMeasure,withDensity_apply _ hk.measurableSet,Measure.restrict_restrict hk.measurableSet,
    inter_eq_left.mpr hs]
  refine (setLIntegral_mono (measurable_const (a := ENNReal.ofReal (R.density x)))
    (fun p hp => ENNReal.ofReal_le_ofReal (he hp))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top

theorem bulk_integrable (hP : ChartSmooth R.O P) (hk : IsCompact K) (hs : K ⊆ R.omega) :
    IntegrableOn (R.Divergence (R.current P)) K R.volumeMeasure :=
  have hh := hs.trans R.toShape.omega_subset
  integrable_compact_of_measure hk (R.volume_compact hk hh)
    ((R.divergence_continuous hP).mono hh)

end Region

namespace OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P) {p : ChartPoint}

theorem bulk (hP : ChartSmooth R.O P) :
    (∫ p in A.data.D, Cuts.divergence A.V p) =
      ∫ p in c.D, R.Divergence (R.current P) p ∂R.volumeMeasure := by
  let f := R.Divergence (R.current P)
  let μ := (MeasureTheory.volume : Measure ChartPoint).restrict c.D
  have hm := c.compact.measurableSet
  have hρ : AEMeasurable R.density μ :=
    ((R.smooth_density.smoothOn.continuousOn.mono c.subset_O).aestronglyMeasurable hm).aemeasurable
  have hp : ∀ᵐ p ∂μ, 0 ≤ R.density p :=
    (ae_restrict_mem hm).mono fun _ h => (R.density_pos (c.subset_O h)).le
  have hi : Integrable f ((μ.withDensity fun p => ENNReal.ofReal (R.density p)).map id) := by
    rw [Measure.map_id,show μ = _ from rfl,← R.volume_restrict hm c.subset_O]
    exact R.bulk_integrable hP c.compact c.subset
  have h := (Cuts.signed_density_ae measurable_id.aemeasurable hρ hp hi).2
  rw [Measure.map_id] at h
  rw [A.cut, R.volume_restrict hm c.subset_O, h]
  exact setIntegral_congr_fun hm (fun p hp => A.divergence p hp)

end OpenData
end Curvature.Bel
