import Curvature.Bel.Realization.Density

/-!
# A smooth representative of the weighted current

For Lemma 19.42 (`st:fd021-1:realization`). At a cap the derivatives of
the extended current and of the metric are compared through the unique
derivative on the given side. The extensions need not satisfy the field
equations beyond this side.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
open Chart

variable (R : Region) {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {V : ChartPoint → ChartPoint} {p : ChartPoint}

theorem divergence_extension (hP : ChartSmooth R.O P)
    (hV : ContDiffOn ℝ ∞ V R.W) (he : EqOn V (R.weightedCurrent P) R.O)
    (hp : p ∈ R.O) :
    Cuts.divergence V p = R.density p * R.Divergence (R.current P) p := by
  obtain ⟨U,G,hu,hG,hg,_⟩ := R.metric p hp
  obtain ⟨Y,W,ho,hw,hY,hy⟩ := R.smooth_current hP p hp
  have hd := ChartSmooth.derivative_eq R.unique hG.isOpen hG.smooth hg hp hu
  have hd' := ChartSmooth.derivative_eq R.unique ho hY hy hp hw
  have hw' : ContDiffOn ℝ ∞ (fun q => metricWeight G q • Y q) (U ∩ W) :=
    ((weight_smooth hG).mono inter_subset_left).smul (hY.mono inter_subset_right)
  have he' : EqOn (fun q => metricWeight G q • Y q) (R.weightedCurrent P) (R.O ∩ (U ∩ W)) := by
    intro q hq
    dsimp only [metricWeight,weightedCurrent,density]
    rw [hg ⟨hq.1,hq.2.1⟩,hy ⟨hq.1,hq.2.2⟩]
  have hwgt := ChartSmooth.derivative_eq R.unique (hG.isOpen.inter ho) hw' he' hp ⟨hu,hw⟩
  have hV' := ChartSmooth.derivative_eq R.unique R.openW hV (fun _ hx => he hx.1) hp hp.1
  have heq : Cuts.divergence V p = Cuts.divergence (fun q => metricWeight G q • Y q) p := by
    rw [Cuts.divergence,Cuts.divergence,← hV',hwgt]
  have hΓ (u v : ChartPoint) : connection R.O R.g p u v = christoffel G p u v := by
    rw [connection,hd,← hg ⟨hp,hu⟩]
    rfl
  have hm : R.density p = metricWeight G p := by rw [density,metricWeight,hg ⟨hp,hu⟩]
  rw [heq, divergence_weight hG hu ((hY.contDiffAt (ho.mem_nhds hw)).differentiableAt
    (by simp)), hm]
  simp only [Divergence,D,hd',hΓ,hy ⟨hp,hw⟩]

theorem weighted_extension (hP : ChartSmooth R.O P) :
    ∃ V : ChartPoint → ChartPoint, ContDiffOn ℝ ∞ V R.W ∧
      (∀ p ∈ R.O, V p = R.density p • R.current P p) ∧
      ∀ p ∈ R.O, Cuts.divergence V p = R.density p * R.Divergence (R.current P) p := by
  obtain ⟨V,hV,he⟩ := (R.smooth_weightedCurrent hP).extend_chart R.openW
  exact ⟨V,hV,fun _ hp => he hp,fun _ hp => R.divergence_extension hP hV he hp⟩

theorem divergence_continuous (hP : ChartSmooth R.O P) :
    ContinuousOn (R.Divergence (R.current P)) R.O := by
  obtain ⟨V,hV,_,he⟩ := R.weighted_extension hP
  have hc := (Cuts.divergence_continuous R.openW hV).mono (show R.O ⊆ R.W from inter_subset_left)
  refine (hc.div R.smooth_density.smoothOn.continuousOn
    (fun _ hx => (R.density_pos hx).ne')).congr fun p hp => ?_
  rw [Pi.div_apply,he p hp,mul_div_cancel_left₀ _ (R.density_pos hp).ne']

end Region
end Curvature.Bel
