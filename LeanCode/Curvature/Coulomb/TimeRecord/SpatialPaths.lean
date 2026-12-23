import Curvature.Coulomb.TimeRecord.Regularity
import Curvature.LowReference.CollarClasses

/-!
# Continuous paths and uniform bounds of the path classes

For `st:fd198-1:spatial-record`. A field with smooth paths into all `H^m(dx)` is a continuous path
in `L^p(dx)` for every `2 ≤ p ≤ ∞`. A field with smooth paths into all bounded spaces is a
continuous path in `L^∞` and is bounded on the whole window. Norms of a continuous path are bounded
on a compact time interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint)
open Connection.Buffer (Cb)
open Coulomb.Window (BoundedPath LpPath lpPath_iff)
open Harmonic (X)
open LowReference (ClassC ClassH path_smooth slice_smooth window)

variable {s b : ℝ}

section Paths

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {f : ChartPoint → V}

/-- A field of the Sobolev class is a continuous path in `L^p(dx)` for `2 ≤ p ≤ ∞`. -/
theorem classH_path (hsb : s < b) (hf : ClassH s b f) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    LpPath (Icc s b) p volume fun t (x : X) => f (t,x) := by
  haveI : SecondCountableTopology V := secondCountable_of_proper
  obtain ⟨F, hF, he⟩ := hf.continuous hsb p hp
  exact (lpPath_iff fun t ht => (slice_smooth hf.smooth ht).continuous.measurable).mpr ⟨F, he, hF⟩

omit [FiniteDimensional ℝ V] in
/-- A path into the bounded continuous fields is a continuous path in `L^∞`. -/
theorem bounded_path (hsb : s < b) {g : ℝ → X → V} (hg : BoundedPath s b ⊤ 0 g) :
    LpPath (Icc s b) ⊤ volume g := by
  obtain ⟨F, hF, he⟩ := hg
  have hc := ((path_smooth hsb).mp hF).continuousOn
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← he t ht]
    exact (Cb.regular (F t)).continuous.measurable
  · refine (eLpNormEssSup_lt_top_of_ae_bound (C := ‖F t‖) (.of_forall fun x => ?_))
    rw [← he t ht]
    exact Cb.norm_le _ x
  · have h := tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)
    have h' := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
    rw [Pi.sub_apply, ← he t ht, ← he r hr]
    exact Cb.norm_le (F r - F t) x

/-- A field of the bounded class is bounded on the whole window. -/
theorem classC_uniform {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ChartPoint → W}
    (hsb : s < b) (hf : ClassC s b f) : ∃ C : ℝ, ∀ z ∈ window s b, ‖f z‖ ≤ C := by
  obtain ⟨F, hF, he⟩ := hf.path 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((path_smooth hsb).mp hF).continuousOn
  refine ⟨C, fun z hz => ?_⟩
  rw [show f z = Cb.field (F z.1) z.2 from (congrFun (he z.1 hz.1) z.2).symm]
  exact (Cb.norm_le _ _).trans (hC _ hz.1)

end Paths

/-- The norms of a continuous path are bounded on a compact time set. -/
theorem lpPath_bound {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {I : Set ℝ} (hI : IsCompact I) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {μ : Measure α} {v : ℝ → α → V} (h : LpPath I p μ v) :
    ∃ C : ℝ≥0, ∀ t ∈ I, eLpNorm (v t) p μ ≤ C := by
  obtain ⟨w, he, hc⟩ := (lpPath_iff h.borel).mp h
  obtain ⟨C, hC⟩ := hI.exists_bound_of_continuousOn hc
  refine ⟨C.toNNReal, fun t ht => ?_⟩
  rw [← eLpNorm_congr_ae (he t ht), ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC t ht)

end Curvature.Coulomb.TimeRecord
