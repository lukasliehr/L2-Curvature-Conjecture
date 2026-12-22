import Curvature.Initial.RowRadial.Coarea
import Curvature.Initial.RowDecomposition.Admissible
import Curvature.Initial.RowHolder

/-!
# The spatial trace pairing at two fixed angles

Each coarea factor is used on its own phase. Multiply before
using the trace bound on the pair, without any individual
finiteness assumption on the two trace norms.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowRadial
open Angular (Sphere Space σ)
open DiagonalCaps (Geometry Caps Side)
open StructuredSymbol (Pair)
open Inversion (Seed)
open CompactPair (Coefficient Admissible wave frequencies)
open Coarea.Polar (radial)
open Differentiate (unit normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open RowDecomposition (Term Trace FieldFn coefficient traceSize ratio qBound qBound_one)
open CapIncrements (evaluate)

variable {P : Pair} {C : ℝ} {Q : Rows.Value} {f g : FieldFn}
    (u : P.pair.left.inputs) (v : P.pair.right.inputs)
    (hq : Rows.Polynomial Q) (hn : CapTests.NormalHessian P.G P.C₁)
    (h : Term P C f g) (ht : Trace P C f g)


def pointCost (P : Pair) (A C : ℝ) :=
  P.d⁻¹ ^ 2 * |A| * traceFactor ^ 2 * |C| * traceSize P

theorem traceSize_nonneg (P : Pair) : 0 ≤ traceSize P := by
  have hh := P.caps.scale_pos
  have hd := P.d_pos
  unfold traceSize ratio
  positivity

theorem pointCost_nonneg (P : Pair) (A C : ℝ) : 0 ≤ pointCost P A C := by
  have hh := traceSize_nonneg P
  unfold pointCost
  positivity

variable {w z : Sphere} (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap)

theorem measured {f : FieldFn} (h : RowDecomposition.bounded f) (w : Sphere) :
    Measurable (f w) := h.measurable.comp (measurable_id.prodMk measurable_const)

include hq hn h hw hz

theorem spatial :
    ‖both P u v (coefficient P Q f g) w z‖ₑ ≤ ENNReal.ofReal (P.d⁻¹ ^ 2 * |(qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂)|) *
      (eLpNorm (slice P P.pair.left u w (f w)) 2 P.G.volumeG * eLpNorm (slice P P.pair.right v z (g z)) 2 P.G.volumeG) := by
  let V := slice P P.pair.left u w (f w)
  let W := slice P P.pair.right v z (g z)
  have he : eLpNorm (fun x => ‖V x‖ * ‖W x‖) 1 P.G.volumeG ≤ eLpNorm V 2 P.G.volumeG * eLpNorm W 2 P.G.volumeG :=
    RowHolder.two (measurable_slice P P.pair.left u w (measured h.first w)).aestronglyMeasurable
      (measurable_slice P P.pair.right v z (measured h.second z)).aestronglyMeasurable
      (.of_forall fun x => (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).le)
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x => ‖V x‖ * ‖W x‖)
    (c := P.d⁻¹ ^ 2 * |(qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂)|) ?_ 1).trans (mul_le_mul_right he _)
  filter_upwards with x
  have hh := (RowDecomposition.q_le P hq hn hw hz x).trans (le_abs_self _)
  simp only [V,W,slice,coefficient,norm_mul,norm_star,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg P.d_pos.le,norm_norm]
  calc
    _ = P.d⁻¹ ^ 2 * ‖evaluate Q P x one_pos one_pos w z‖ *
        ((‖ray P.pair.left u P.G.u x w‖ * ‖f w x‖) * (‖ray P.pair.right v P.G.u x z‖ * ‖g z x‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
      (by positivity)

include ht

theorem fixed :
    ‖both P u v (coefficient P Q f g) w z‖ ≤ pointCost P (qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂) C * b P.pair.left u w * b P.pair.right v z := by
  have h₁ := trace_norm P P.pair.left u w (measured h.first w)
  have h₂ := trace_norm P P.pair.right v z (measured h.second z)
  have h₃ := (ht w hw z hz).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self C) (traceSize_nonneg P)))
  have ht₀ := traceFactor_pos.le
  have hp := b_nonneg P.pair.left u w
  have hr := b_nonneg P.pair.right v z
  have hc := pointCost_nonneg P (qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂) C
  have hv := traceSize_nonneg P
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_norm]
  refine (spatial u v hq hn h hw hz).trans ?_
  refine (mul_le_mul_right (mul_le_mul' h₁ h₂) _).trans ?_
  rw [mul_mul_mul_comm (ENNReal.ofReal (traceFactor * b P.pair.left u w))]
  refine (mul_le_mul_right (mul_le_mul_right h₃ _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg ht₀ hp),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  unfold pointCost
  congr 1
  ring

end Curvature.Initial.RowRadial
