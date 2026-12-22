import Curvature.Initial.AuxiliaryMetric.Cartesian
import Curvature.Initial.LowConnection
import Curvature.Initial.VerticalTrace.Fourier
import Curvature.Initial.PacketSobolev.Partial

/-!
# Metric derivative estimates independent of graph existence

The Fourier H¹ norm of the ordered first derivative array uses
all second derivatives. Its square is bounded by the ordered
metric norm squared. Apply the full-space Sobolev estimate to
this compactly supported array.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AuxiliaryMetric
open Annulus (CutoffInput Parameters)
open Annulus.Defects (Conclusion comparison)
open Extension.Classical (Choices Setup MatArray Matrix3 entries)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form)
open Sobolev (classicalGradient)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open FirstOrder.Metric (G metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open FirstOrder.Metric (G_smooth G_compact G_norms gradient_norms)
open NormalizedPrefix (grad_compact sum_squares)
open PacketSobolev (interpolation)
open Sobolev (S₃ S₃_pos)

variable {c : Choices} {S : Setup c} {p : Parameters S} {C : ℝ} {T : ℕ → ℝ}
    {D : CutoffInput p}
local notation "ε" => D.d.η.toReal

theorem compact (D : CutoffInput p) : HasCompactSupport (grad D.g) :=
  grad_compact (fun _ hx => (D.outer hx.le).1)

theorem ordered (h : Conclusion D C T) :
    Continuity.orderedNorm D.g ≤ ENNReal.ofReal (√2 * C * ε) :=
  le_self_add.trans (Annulus.Preparation.combined D.smooth_metric h.preparation)

theorem grad_energy (D : CutoffInput p) :
    H1real (G D.g) ^ 2 = eLpNorm (partialLength D.g) 2 volume ^ 2 +
      eLpNorm (secondPartialLength D.g) 2 volume ^ 2 := by
  rw [Bounds.VerticalTrace.real_energy ((G_smooth D.smooth_metric).of_le (by simp))
    (G_compact (compact D)),G_norms,gradient_norms D.smooth_metric]

theorem grad_h1 (h : Conclusion D C T) :
    H1real (G D.g) ≤ ENNReal.ofReal (√2 * C * ε) := by
  refine le_trans ?_ (ordered h)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [grad_energy]
  exact sum_squares D.smooth_metric

theorem first_two (h : Conclusion D C T) :
    eLpNorm (partialLength D.g) 2 volume ≤ ENNReal.ofReal (√2 * C * ε) := by
  refine le_trans ?_ (grad_h1 h)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [grad_energy]
  exact le_self_add

theorem second_two (h : Conclusion D C T) :
    eLpNorm (secondPartialLength D.g) 2 volume ≤ ENNReal.ofReal (√2 * C * ε) := by
  refine le_trans ?_ (grad_h1 h)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [grad_energy]
  exact le_add_self

theorem interpolation_le : interpolation ≤ ENNReal.ofReal (1 + S₃) := by
  have hh := (Selected.Background.exponent_spec (by norm_num : (4:ℝ) ∈ Icc (2:ℝ) 6)).1
  have hl : ENNReal.ofReal S₃ ≤ ENNReal.ofReal (1 + S₃) :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  have he : 1 ≤ ENNReal.ofReal (1 + S₃) :=
    ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right S₃_pos.le)
  exact (ENNReal.rpow_le_rpow hl hh.1).trans
    ((ENNReal.rpow_le_rpow_of_exponent_le he hh.2).trans_eq (ENNReal.rpow_one _))

theorem first_four (h : Conclusion D C T) (hc : 1 ≤ C) :
    eLpNorm (partialLength D.g) 4 volume ≤ ENNReal.ofReal (metricCost C * ε) := by
  rw [← G_norms]
  refine (PacketSobolev.one_four (G_smooth D.smooth_metric) (G_compact (compact D))).trans
    ((mul_le_mul' interpolation_le (grad_h1 h)).trans ?_)
  rw [← ENNReal.ofReal_mul (add_nonneg zero_le_one S₃_pos.le),← mul_assoc,← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  simpa only [FirstOrder.Metric.globalCost,abs_of_nonneg (zero_le_one.trans hc)]
    using FirstOrder.Metric.cost_le C

theorem squared (h : Conclusion D C T) (hc : 1 ≤ C) (he : ε ≤ 1) :
    eLpNorm (fun x => partialLength D.g x ^ 2) 2 volume ≤ ENNReal.ofReal (metricCost C ^ 2 * ε) := by
  have hn := metricCost_nonneg C
  have hp : 0 ≤ ε := ENNReal.toReal_nonneg
  have hh : eLpNorm (fun x => partialLength D.g x ^ 2) 2 volume =
      eLpNorm (partialLength D.g) 4 volume ^ 2 := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := volume) (p := 2) (partialLength D.g) (by norm_num : (0:ℝ) < 2)
  rw [hh]
  refine (pow_le_pow_left₀ zero_le (first_four h hc) 2).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_left hp he) (by positivity))

end Curvature.Initial.AuxiliaryMetric
