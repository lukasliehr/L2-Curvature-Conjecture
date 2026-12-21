import Curvature.ClassicalLapse.MetricComparison.Quadratic
import Curvature.ClassicalLapse.Measure
import Curvature.ClassicalLapse.Notation
import Curvature.Measure.SliceMeasurable.Interval

/-!
# Metric comparison and the radial end cutoffs

Part 20, `st:classical-lapse:metric-comparison`. The unchanging
reference volume has the sharper base-time density comparison.
Use one cutoff profile for all radii and all times.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X volumeMeasure)
open Hilbert (EndProfile)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    {χ : ℝ → ℝ} {R R' : ℝ}

theorem speed_eq (h : EndProfile χ) :
    (eLpNorm (deriv χ) ⊤ volume).toReal = EndProfile.speed χ := by
  have hc := (h.smooth.continuous_deriv (by simp)).enorm
  have he : eLpNorm (deriv χ) ⊤ volume = ⨆ x, ‖deriv χ x‖ₑ := by
    rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,
      SliceMeasurable.essSup_eq_iSup volume hc.lowerSemicontinuous]
  have hb : (⨆ x, ‖deriv χ x‖ₑ) ≤ ENNReal.ofReal (EndProfile.speed χ) :=
    iSup_le fun x => by
      rw [← ofReal_norm,Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (h.derivative_le x)
  rw [he]
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal h.speed_nonneg hb)
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨x,rfl⟩
  have hx := ENNReal.toReal_mono (hb.trans_lt ENNReal.ofReal_lt_top).ne
    (le_iSup (fun t => ‖deriv χ t‖ₑ) x)
  simpa only [toReal_enorm,Real.norm_eq_abs] using hx

theorem Atlas.cutoff_mono (A : Atlas M N) (hm : Antitone χ) (hR : 2 ≤ R)
    (hRR' : R ≤ R') (p : M) : A.cutoff χ R p ≤ A.cutoff χ R' p := by
  classical
  rw [A.cutoff_eq,A.cutoff_eq]
  split
  · exact hm (div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hRR')
  · exact le_rfl

namespace Family
variable [MeasurableSpace M] [BorelSpace M] {A : Atlas M N}
    {a b base : ℝ} (F : Family A a b base)

theorem volume_bounds (i : Fin (N+1)) :
    let e := A.chart i
    let μ := ((volumeMeasure (F.metric base F.base_mem)).restrict e.source).map e
    ENNReal.ofReal (F.c ^ (-(3/2:ℝ))) • volume.restrict e.target ≤ μ ∧
      μ ≤ ENNReal.ofReal (F.c ^ (3/2:ℝ)) • volume.restrict e.target := by
  dsimp only [volumeMeasure]
  rw [Coarea.map_chart_volume (EuclideanSpace.basisFun (Fin 3) ℝ)
    (F.metric base F.base_mem) (A.atlas i)]
  constructor
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (A.chart i).open_target.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (F.density i x hx).1
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (A.chart i).open_target.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (F.density i x hx).2

theorem cutoff (t : ℝ) (ht : t ∈ Icc a b) (h : EndProfile χ) (hm : Antitone χ) :
    (∀ R : ℝ, 2 ≤ R → ContMDiff I 𝓘(ℝ,ℝ) ∞ (A.cutoff χ R) ∧
      HasCompactSupport (A.cutoff χ R) ∧ (∀ p, A.cutoff χ R p ∈ Icc (0:ℝ) 1) ∧
      (∀ R' ≥ R, ∀ p, A.cutoff χ R p ≤ A.cutoff χ R' p) ∧
      ∀ p, Green.covectorLength (F.g t) (mvfderiv I (A.cutoff χ R)) p ≤
        √(F.c*F.C) * (eLpNorm (deriv χ) ⊤ volume).toReal * R⁻¹) ∧
    ∀ p, Tendsto (fun R => A.cutoff χ R p) atTop (𝓝 1) := by
  obtain ⟨hr,he⟩ := (F.ends t ht).end_cutoffs h
  refine ⟨fun R hR => ?_,fun p => tendsto_const_nhds.congr' ((he p).mono fun _ hh => hh.symm)⟩
  obtain ⟨hs,hk,hb,hd⟩ := hr R (by simpa)
  refine ⟨hs,hk,hb,fun R' hR' => A.cutoff_mono hm hR hR',fun p => ?_⟩
  rw [speed_eq h,← div_eq_mul_inv]
  exact hd p

end Family
end Curvature.ClassicalLapse
