import Curvature.ScalarRegion.ClosedCuts.Spacelike

/-!
# Integrability at actual endpoints

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). The Borel measures
are finite on the compact pieces where their densities are continuous.
The proof also applies to the signed bulk on the whole comparison
region, before any choice of a phase or an upper time.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

private theorem finite_weight {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {U K : Set E} {f : E → ℝ} (hk : IsCompact K) (hs : K ⊆ U) (hf : ContinuousOn f K) :
    ((μ.restrict U).withDensity (fun p => ENNReal.ofReal (f p))) K < ⊤ := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf
  rw [withDensity_apply _ hk.measurableSet,Measure.restrict_restrict_of_subset hs]
  refine lt_of_le_of_lt (setLIntegral_mono' hk.measurableSet
    (g := fun _ => ENNReal.ofReal B) ?_) ?_
  · exact fun _ hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB _ hx))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top

namespace CutData

variable (R : CutData) {P : ChartPoint → row}

theorem finite_volume : R.dV R.Ω < ⊤ := by
  have hs : R.Ω ⊆ R.O := fun _ h => h.1
  exact finite_weight R.compact hs (R.smooth_density.smoothOn.continuousOn.mono hs)

theorem bulk_integrable (hP : R.Good P) :
    IntegrableOn (R.div (R.current P)) R.Ω R.dV := by
  obtain ⟨A⟩ := R.extension (P := P) (fun _ h => hP.smooth _ (Or.inl h))
  exact integrable_compact_of_measure R.compact R.finite_volume A.continuous_div

end CutData

namespace Cut

variable {R : CutData} (c : Cut R) {P : ChartPoint → row}

theorem finite_top : R.μ c.b c.slice < ⊤ := by
  have hc : ContinuousOn (fun x : ChartSpace => (c.b,x)) c.slice :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact finite_weight c.top_compact c.top_sub
    (R.leafDensity_continuous.comp hc fun _ h => c.subset_O h)

theorem top_integrable (hP : R.Good P) :
    IntegrableOn (fun x => P (c.b,x) (R.T (c.b,x))) c.slice (R.μ c.b) := by
  have hc : ContinuousOn (fun x : ChartSpace => (c.b,x)) c.slice :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact integrable_compact_of_measure c.top_compact c.finite_top
    ((hP.continuous.comp hc (fun _ h => Or.inl (c.subset h))).clm_apply
      (R.smoothT.smoothOn.continuousOn.comp hc (fun _ h => c.subset_O h)))

theorem light_integrable (hP : R.Good P) (o : c.Opt) :
    IntegrableOn (fun p => P p (o.val.phase.L p)) (c.D ∩ o.val.level) o.val.measure := by
  have hk := o.val.phase.compact_level o.val.v c.compact (fun _ h => o.val.mem h.1)
  exact integrable_compact_of_measure hk (o.val.phase.compact_finite o.val.v hk inter_subset_right)
    ((hP.continuous.mono (fun _ h => Or.inl (c.subset h.1))).clm_apply
      (o.val.phase.smoothL.smoothOn.continuousOn.mono (fun _ h => h.2.1)))

end Cut
end Curvature.ScalarRegion
