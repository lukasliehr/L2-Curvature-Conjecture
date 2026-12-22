import Curvature.Initial.ForcedStrip.First
import Curvature.Initial.ForcedStrip.Forcing.Weak.Pairing

/-!
# Tangential gradient of the second lapse variation

Lemma 49.26 (`st:initial-angular:Z-bounds`). Apply (P3)(vi) at
order three halves to the scalar w. Use (S4) to pass from the
horizontal classes to the strip second norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field)
open Continuity (times)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafH mixedH mixedComponents componentsH components)
open VectorTrace (regular_dP gradient_row)
open FirstNormal.Bulk (Estimate)
open Low (vectorSize)
open LapseMultipliers (vector)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "b" => F.secondLapse w g d
local notation "db" => F.dP g w (F.secondLapse w g d)
local notation "L" => ENNReal.ofReal CL

theorem A₂_high (F : Phase) (g : Field) (d : Direction w) :
    mixedH F w 2 (3/2) (F.secondLapse w g d) ≤ F.A₂ w g d :=
  le_self_add.trans le_self_add

include H

theorem dw_leaf {s : ℝ} (hs : s ∈ times 2) :
    componentsH F w s (1/2) (coordinate db) ≤ L * leafH F w s (3/2) b := by
  by_cases hh : leafH F w s (3/2) b = ⊤
  · rw [hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne']
    exact le_top
  rw [← Forcing.vector_components]
  simpa only [show (3:ℝ)/2 - 1 = 1/2 by norm_num] using
    gradient_row H (H.inverse.regular_secondLapse H.ambient d) hs
      (by norm_num : (3:ℝ)/2 ∈ Icc (-1/2) 2) (lt_top_iff_ne_top.mpr hh)

theorem dw_half :
    mixedComponents F w 2 (1/2) (coordinate db) ≤ L * F.A₂ w g d := by
  have hb := H.inverse.regular_secondLapse H.ambient d
  exact (Norms.time_le 2 L (FirstNormal.Half.measurable_sizeV
    (regular_dP H hb).smooth.continuousOn) (Measurable.scalar_ae hb (3/2))
    (fun _ hs => dw_leaf H d hs)).trans (mul_le_mul_right (A₂_high F g d) _)

include hsmall

theorem dw_two :
    Estimate F g w 2 (vectorSize g db) (24 * L * F.A₂ w g d) := by
  have hb := H.inverse.regular_secondLapse H.ambient d
  have hd := FirstNormal.gradient_continuous H hb
  refine ⟨hd,(VectorTrace.Bulk.strip_of_leaf H hsmall hd
    (show 12 * L < ⊤ by finiteness) (v := fun s => leafH F w s (3/2) b) ?_).trans ?_⟩
  · filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
      with s hs
    exact (FirstNormal.gradient_leaf H hsmall hb hs).trans
      (mul_le_mul_right (FirstNormal.slice_mono _ _ _ _ (by norm_num)) _)
  · rw [← mul_assoc,show (2:ℝ≥0∞) * 12 = 24 by norm_num]
    exact mul_le_mul_right (A₂_high F g d) _

end Curvature.Initial.ForcedStrip.SecondNormal
