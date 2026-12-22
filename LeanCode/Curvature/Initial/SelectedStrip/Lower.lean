import Curvature.Initial.SelectedStrip.Basic
import Curvature.Initial.PlanarHeat.Path
import Curvature.Initial.ForcedStrip.FirstNormal.Gradient.Fatou

/-!
# Lower semicontinuity of the actual slice norms

Definition `st:fm069-2:strip`. Use Fatou with the pointwise density,
without imposing any common integral majorant. The argument also
works for continuous lengths of tensor fields and for density one.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedStrip
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

variable {E : Type*} [NormedAddCommGroup E] {G : Label → E} {ρ : Label → ℝ}
    {q : ℝ≥0∞}

def weighted (q : ℝ≥0∞) (ρ : Label → ℝ) (G : Label → E) (s : ℝ) :=
  eLpNorm (fun y => G (s,y)) q
    (volume.withDensity fun y => ENNReal.ofReal (ρ (s,y)))

theorem lower (hG : ContinuousOn G (box 2)) (hρ : ContinuousOn ρ (box 2))
    (h₁ : 1 ≤ q) (h₂ : q < ⊤) :
    LowerSemicontinuous (fun s : times 2 => weighted q ρ G s) := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le h₁).ne' h₂.ne
  let H := fun z : Label => ENNReal.ofReal (ρ z * ‖G z‖ ^ q.toReal)
  have hc : ContinuousOn H (box 2) :=
    ENNReal.continuous_ofReal.comp_continuousOn (hρ.mul
      ((Real.continuous_rpow_const hp.le).comp_continuousOn hG.norm))
  have he (s : times 2) : weighted q ρ G s ^ q.toReal = ∫⁻ y : Plane, H (s,y) := by
    have hm := (Parabolic.Graph.slice_continuous hρ s.property).measurable.ennreal_ofReal
    rw [weighted,eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le h₁).ne' h₂.ne,
      one_div,ENNReal.rpow_inv_rpow hp.ne',lintegral_withDensity_eq_lintegral_mul _ hm]
    · refine lintegral_congr fun y => ?_
      rw [Pi.mul_apply]
      dsimp only [H]
      rw [ENNReal.ofReal_mul' (by positivity : 0 ≤ ‖G (s,y)‖ ^ q.toReal),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,ofReal_norm]
    exact (Parabolic.Graph.slice_continuous hG s.property).enorm.measurable.pow_const _
  have hl : LowerSemicontinuous (fun s : times 2 => ∫⁻ y : Plane, H (s,y)) := by
    apply lowerSemicontinuous_iff_le_liminf.mpr
    intro s
    have hu (y : Plane) : Continuous (fun t : times 2 => H (t,y)) :=
      hc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun t => ⟨t.property,trivial⟩
    exact (lintegral_mono fun y => (hu y).lowerSemicontinuous.le_liminf s).trans
      (lintegral_liminf_le fun t => (Parabolic.Graph.slice_continuous hc t.property).measurable)
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro B
  have hs : {t : times 2 | weighted q ρ G t ≤ B} =
      {t : times 2 | (∫⁻ y : Plane, H (t,y)) ≤ B ^ q.toReal} := by
    ext t
    rw [mem_setOf_eq,mem_setOf_eq,← he,ENNReal.rpow_le_rpow_iff hp]
  change IsClosed {t : times 2 | weighted q ρ G t ≤ B}
  rw [hs]
  exact hl.isClosed_preimage _

theorem lower_plane (hG : ContinuousOn G (box 2)) (h₁ : 1 ≤ q) (h₂ : q < ⊤) :
    LowerSemicontinuous (fun s : times 2 => eLpNorm (fun y => G (s,y)) q volume) := by
  have hm : volume.withDensity (fun _ : Plane => (1:ℝ≥0∞)) = volume := withDensity_one
  simpa only [weighted,ENNReal.ofReal_one,hm] using!
    lower hG (continuousOn_const (c := (1:ℝ))) h₁ h₂

theorem all_times {Y : ℝ → ℝ≥0∞} (hy : LowerSemicontinuous (fun s : times 2 => Y s))
    {M : ℝ≥0∞} (hm : ∀ᵐ s ∂PlanarHeat.measure 2, Y s ≤ M) {s : ℝ} (hs : s ∈ times 2) :
    Y s ≤ M := by
  obtain ⟨t,ht,hl⟩ := ForcedStrip.FirstNormal.good_times hm hs
  let z : ℕ → times 2 := fun n => ⟨t n,(ht n).1⟩
  have he : Tendsto z atTop (𝓝 ⟨s,hs⟩) := tendsto_subtype_rng.mpr hl
  exact (hy.isClosed_preimage M).mem_of_tendsto he (.of_forall fun n => (ht n).2)

theorem sup_eq_essential {Y : ℝ → ℝ≥0∞}
    (hy : LowerSemicontinuous (fun s : times 2 => Y s)) :
    (⨆ t ∈ times 2, Y t) = eLpNorm Y ⊤ (PlanarHeat.measure 2) := by
  rw [eLpNorm_exponent_top]
  refine le_antisymm (iSup₂_le fun t ht => all_times hy ?_ ht) ?_
  · filter_upwards [enorm_ae_le_eLpNormEssSup Y (PlanarHeat.measure 2)] with t h
    simpa only [enorm_eq_self] using h
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  rw [enorm_eq_self]
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

end Curvature.Initial.SelectedStrip
