import Curvature.Initial.ForcedStrip.VectorTrace.Slices
import Curvature.Initial.ForcedStrip.Angular.Basic

/-!
# Horizontal half order of the projected gradient

For `st:initial-angular:W-bounds`, the gradient takes order two
to order one. The order can be lowered on each Cartesian component
before taking the time norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (timeMeasure timeLp leafH mixedH componentsH components mixedComponents)
open LapseMultipliers (vector vectorIndex)
open VectorTrace (regular_dP gradient_row)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ)

theorem slice_mono (F : Phase) (w : Sphere) (φ : Ambient → ℝ) (s : ℝ) {a b : ℝ} (hab : a ≤ b) :
    leafH F w s a φ ≤ leafH F w s b φ := Norms.lower_le hab _

include H hφ

theorem gradient_one {s : ℝ} (hs : s ∈ times 2) :
    componentsH F w s 1 (components (vector ∘ F.dP g w φ)) ≤
      ENNReal.ofReal CL * leafH F w s 2 φ := by
  by_cases ht : leafH F w s 2 φ = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne']
    exact le_top
  simpa only [show (2:ℝ)-1 = 1 by norm_num] using
    gradient_row H hφ hs (by norm_num : (2:ℝ) ∈ Icc (-1/2:ℝ) 2) (lt_top_iff_ne_top.mpr ht)

theorem gradient_mixed_half :
    mixedComponents F w 2 (1/2) (Phase.coordinate (F.dP g w φ)) ≤
      ENNReal.ofReal CL * mixedH F w 2 2 φ := by
  have he (s) : componentsH F w s (1/2) (Phase.coordinate (F.dP g w φ)) =
      componentsH F w s (1/2) (components (vector ∘ F.dP g w φ)) :=
    (vectorIndex.sum_comp (fun j => leafH F w s (1/2) (Phase.coordinate (F.dP g w φ) j))).symm
  unfold mixedComponents
  simp_rw [he]
  refine Norms.time_le 2 _ (Measurable.tensor_ae ((regular_dP H hφ).post vector.contDiff) _)
    (Measurable.scalar_ae hφ _) fun s hs => ?_
  refine le_trans ?_ (gradient_one H hφ hs)
  exact Finset.sum_le_sum fun _ _ => Norms.lower_le (by norm_num) _

end Curvature.Initial.ForcedStrip.FirstNormal
