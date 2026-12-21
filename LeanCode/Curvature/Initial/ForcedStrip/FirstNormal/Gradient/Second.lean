import Curvature.Initial.ForcedStrip.FirstNormal.Gradient.Fatou
import Curvature.Initial.ForcedStrip.FirstNormal.Gradient.Horizontal
import Curvature.Initial.ForcedStrip.VectorTrace.Bulk.Products
import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Magnitude

/-!
# Second norms of the first lapse variation's leaf gradient

In `st:initial-angular:W-bounds`, convert both scalar order one
and scalar order two to the actual gradient size in area measure.
Use the former with Fatou on the closed interval, the latter with
the volume formula on the strip.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafH mixedH leafLp mixedLp stripLp magnitude)
open Low (vectorSize)
open VectorTrace (regular_dP magnitude_continuous)

def gradientCost (CL : ℝ) := 24 * CL^2

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {φ : Ambient → ℝ}

theorem gradientCost_one (hc : 1 ≤ CL) : 1 ≤ gradientCost CL :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hc)

theorem A₁_one (F : Phase) (g : Field) (d : Direction w) :
    mixedH F w ⊤ 1 (F.v w g d) ≤ F.A₁ w g d :=
  le_self_add.trans <| le_self_add.trans <| le_self_add.trans <| le_self_add.trans le_self_add

theorem A₁_two (F : Phase) (g : Field) (d : Direction w) :
    mixedH F w 2 2 (F.v w g d) ≤ F.A₁ w g d :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans <| le_self_add.trans le_self_add

include H

theorem theta_sup (w : Sphere) :
    timeSup (fun s => leafLp F g w s 2 (magnitude g (F.thetaArray g w))) ≤
      ENNReal.ofReal CL * ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  exact (timeSup_le_mixed H (magnitude_continuous H
    ((H.inverse.joint_thetaArray H.ambient).restrict w))).trans
      (le_self_add.trans (le_self_add.trans (H.low.theta w)))

theorem gradient_continuous (hφ : Regular (F.S w) φ) :
    ContinuousOn (vectorSize g (F.dP g w φ)) (F.S w) :=
  LapseMultipliers.size_continuous H (regular_dP H hφ).smooth.continuousOn

theorem gradient_leaf (hsmall : CL*ε ≤ 1/2) (hφ : Regular (F.S w) φ) {s : ℝ} (hs : s ∈ times 2) :
    leafLp F g w s 2 (vectorSize g (F.dP g w φ)) ≤
      12 * ENNReal.ofReal CL * leafH F w s 1 φ := by
  rw [mul_assoc]
  by_cases ht : leafH F w s 1 φ = ⊤
  · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le H.ambient.constant)).ne',
      ENNReal.mul_top (by norm_num)]
    exact le_top
  exact VectorTrace.gradient_two H hsmall hφ hs (lt_top_iff_ne_top.mpr ht)

theorem gradient_sup_aux (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    timeSup (fun s => leafLp F g w s 2 (vectorSize g (F.dP g w (F.v w g d)))) ≤
      12 * ENNReal.ofReal CL * F.A₁ w g d := by
  have hv := H.inverse.regular_v H.ambient d
  have hm := A₁_one F g d
  rw [mixedH,timeLp,if_pos (Measurable.scalar_ae hv 1),eLpNorm_exponent_top] at hm
  refine timeSup_le H (gradient_continuous H hv) ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    enorm_ae_le_eLpNormEssSup (fun s => leafH F w s 1 (F.v w g d)) timeMeasure] with s hs h
  rw [enorm_eq_self] at h
  exact (gradient_leaf H hsmall hv hs).trans (mul_le_mul_right (h.trans hm) _)

theorem gradient_sup (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    timeSup (fun s => leafLp F g w s 2 (vectorSize g (F.dP g w (F.v w g d)))) ≤
      ENNReal.ofReal (gradientCost CL) * F.A₁ w g d := by
  refine (gradient_sup_aux H hsmall d).trans (mul_le_mul_left ?_ _)
  rw [show (12:ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by unfold gradientCost; nlinarith [H.ambient.constant])

theorem gradient_strip (hsmall : CL*ε ≤ 1/2) (hφ : Regular (F.S w) φ) :
    stripLp F g w 2 (vectorSize g (F.dP g w φ)) ≤
      ENNReal.ofReal (gradientCost CL) * mixedH F w 2 2 φ := by
  refine le_trans (VectorTrace.Bulk.strip_of_leaf H hsmall (gradient_continuous H hφ)
    (show 12 * ENNReal.ofReal CL < ⊤ by finiteness) (v := fun s => leafH F w s 2 φ) ?_)
    (mul_le_mul_left ?_ _)
  · filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
      with s hs
    exact (gradient_leaf H hsmall hφ hs).trans
      (mul_le_mul_right (slice_mono _ _ _ _ (by norm_num)) _)
  · rw [← mul_assoc,show (2:ℝ≥0∞) * 12 = ENNReal.ofReal 24 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by unfold gradientCost; nlinarith [H.ambient.constant])

theorem gradient_mixed_two (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    stripLp F g w 2 (vectorSize g (F.dP g w (F.v w g d))) ≤
      ENNReal.ofReal (gradientCost CL) * mixedH F w 2 2 (F.v w g d) :=
  gradient_strip H hsmall (H.inverse.regular_v H.ambient d)

theorem gradient_two (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    stripLp F g w 2 (vectorSize g (F.dP g w (F.v w g d))) ≤
      ENNReal.ofReal (gradientCost CL) * F.A₁ w g d :=
  (gradient_mixed_two H hsmall d).trans (mul_le_mul_right (A₁_two F g d) _)

end Curvature.Initial.ForcedStrip.FirstNormal
