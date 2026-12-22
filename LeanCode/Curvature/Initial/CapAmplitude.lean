import Curvature.Initial.CapAmplitude.Trace

/-!
# The amplitude term of the transverse cap derivative

For `st:initial-dd:global-factor`, the trace test acts on the full
differentiated amplitude with the unitary prefactor. Conversion to
Cartesian volume uses the metric of the same cap geometry.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapAmplitude
open Angular (Sphere Space)
open StructuredSymbol (Pair Symbol)
open DiagonalCaps (Side)
open RicciCoordinates (Mat)
open Differentiate (normalization)
open CapFactor (Data amplitude)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

def cost (C₁ Cco : ℝ) := 2 * Cco * traceCost C₁

theorem cost_pos {C₁ Cco : ℝ} (hc : 1 ≤ C₁) (hco : 0 < Cco) : 0 < cost C₁ Cco :=
  mul_pos (mul_pos (by norm_num) hco) (traceCost_pos hc)

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3} (h : Data P s t b D E K Cco cT A)
include h

theorem estimate (f : s.inputs) :
    eLpNorm (normalization • s.T P.G (amplitude P s b A) f) 2 volume ≤
      ENNReal.ofReal (cost P.C₁ Cco * P.caps.Λ * P.caps.scale * D) * ‖f.val‖ₑ := by
  have ht := trace_bound h
  have he := h.trace _ (bounded h) (ht.trans_lt ENNReal.ofReal_lt_top) f
  refine (RowFields.to_volume P _ (Or.inl rfl)).trans
    ((mul_le_mul_right (he.trans (mul_le_mul_left (mul_le_mul_right ht _) _)) _).trans_eq ?_)
  have hc := h.positive
  have hΛ := P.caps.Λ_pos
  have hs := P.caps.scale_pos
  rw [← mul_assoc,← mul_assoc]
  congr 1
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  unfold cost
  congr 1
  ring

end Curvature.Initial.CapAmplitude
