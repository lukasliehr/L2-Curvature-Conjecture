import Curvature.Initial.GraphTail.Comparison

/-!
# Essential suprema on the closed strip

For `st:fd067-1:graph-tail-norms`, equality almost everywhere with the
function truncated at its essential supremum extends continuously to
the entire closed cylinder. Both end leaves are included.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.GraphTail
open Parabolic.Graph (Plane Label Field)
open Continuity (times box rho area leafSup a)

variable {b p A : ℝ} {g : Field} {f dt u : Label → ℝ}

theorem time_essSup {v : ℝ → ℝ≥0∞} (hb : -2 < b) (hc : ContinuousOn v (times b)) :
    essSup v (volume.restrict (times b)) = ⨆ s ∈ times b, v s := by
  let μ := volume.restrict (times b)
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun s hs => ?_)
  · exact (ae_restrict_mem measurableSet_Icc).mono fun s hs => le_iSup₂_of_le s hs le_rfl
  · have hh : v =ᵐ[μ] fun t => min (v t) (essSup v μ) :=
      (ENNReal.ae_le_essSup v).mono fun _ hv => (min_eq_left hv).symm
    exact min_eq_left_iff.mp
      ((Measure.eqOn_Icc_of_ae_eq volume hb.ne hh hc (hc.inf continuousOn_const)) hs).symm

theorem chart_sup (hb : -2 < b) (hc : ContinuousOn u (box b))
    (hr : ContinuousOn (rho g f) (box b)) (hr' : ∀ w ∈ box b, 0 < rho g f w)
    (ha : ContinuousOn (a g f dt) (box b)) (ha' : ∀ w ∈ box b, 0 < a g f dt w) :
    eLpNorm u ⊤ (chart b g f dt) = ⨆ w ∈ box b, ‖u w‖ₑ := by
  let μ := chart b g f dt
  let M := eLpNorm u ⊤ μ
  have hm := ((ha.mul hr).aemeasurable (μ := volume) (box_measurable b)).ennreal_ofReal
  simp only [Pi.mul_apply] at hm
  rw [eLpNorm_exponent_top]
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun w hw => ?_)
  · apply (ae_withDensity_iff' hm).mpr
    exact (ae_restrict_mem (box_measurable b)).mono fun w hw _ => le_iSup₂_of_le w hw le_rfl
  · have hh : (fun z => ‖u z‖ₑ) =ᵐ[volume.restrict (box b)] fun z => min ‖u z‖ₑ M := by
      have he : ∀ᵐ z ∂μ, ‖u z‖ₑ ≤ M := ENNReal.ae_le_essSup _
      filter_upwards [ae_restrict_mem (box_measurable b),(ae_withDensity_iff' hm).mp he] with z hz h
      exact (min_eq_left (h (ENNReal.ofReal_pos.mpr (mul_pos (ha' z hz) (hr' z hz))).ne')).symm
    have hu : box b ⊆ closure (interior (box b)) := by
      unfold box Parabolic.Graph.strip times
      rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hb.ne,
        interior_univ,closure_univ]
    exact min_eq_left_iff.mp
      ((Measure.eqOn_of_ae_eq hh hc.enorm (hc.enorm.inf continuousOn_const) hu) hw).symm

theorem Decay.pointwise (h : Decay b u A) :
    (⨆ w ∈ box b, ‖u w‖ₑ) ≤ ENNReal.ofReal A := by
  refine iSup₂_le fun w hw => ?_
  rw [← ofReal_norm,Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal ((h.bound w hw).trans
    (mul_le_of_le_one_right h.nonneg (tail_le _)))

end Curvature.Initial.GraphTail
