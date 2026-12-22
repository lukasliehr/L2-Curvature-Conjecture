import Curvature.Initial.RowRadial.Bulk
import Curvature.Initial.RowCoarea
import Curvature.Initial.CapTests

/-!
# L² of the oscillatory factor times its own row field

Apply regular coarea to the actual angular slice, including
the lapse. The product estimate remains valid at zero and
infinite trace norm, without dividing by the trace norm.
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


def traceFactor := √(3/2:ℝ) * √(2*π)

theorem traceFactor_pos : 0 < traceFactor := by unfold traceFactor; positivity

variable (P : Pair)
variable {A : Caps} (D : Side A) (f : D.inputs)
variable (w : Sphere) {F : Space → ℂ}

def slice (P : Pair) {A : Caps} (D : Side A) (f : D.inputs) (w : Sphere)
    (F : Space → ℂ) (x : Space) := ray D f P.G.u x w * F x

theorem measurable_slice (hf : Measurable F) : Measurable (slice P D f w F) :=
  (ray_measurable D f P.phase_smooth.continuous.measurable measurable_id measurable_const).mul hf

theorem trace_square (hf : Measurable F) :
    eLpNorm (slice P D f w F) 2 P.G.volumeG ^ 2 ≤
      ENNReal.ofReal (3/2) * P.G.traceSup w F ^ 2 *
        eLpNorm (profile D f w) 2 volume ^ 2 := by
  have hm := measurable_slice P D f w hf
  rw [square,RowCoarea.coarea P w (hm.enorm.pow_const (2:ℕ)),square,
    ← lintegral_const_mul _ ((profile_continuous D f w).measurable.enorm.pow_const (2:ℕ))]
  refine lintegral_mono fun s => ?_
  calc
    _ ≤ ∫⁻ y : P.G.level w s, (ENNReal.ofReal (3/2) * ‖profile D f w s‖ₑ^2) *
        ‖F y.val‖ₑ^2 ∂P.G.area w s := by
      refine lintegral_mono fun y => ?_
      have hy : P.G.u (y.val,w) = s := y.property.2
      simp only [slice,ray,hy,enorm_mul,mul_pow,← mul_assoc]
      exact mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (P.g2.lapse_bounds w y.val).2) _) _
    _ ≤ _ := by
      have hh : Measurable fun y : P.G.level w s => F y.val :=
        hf.comp measurable_subtype_coe
      rw [lintegral_const_mul _ (hh.enorm.pow_const (2:ℕ)),← square]
      have he : eLpNorm (fun y : P.G.level w s => F y.val) 2 (P.G.area w s) ≤
          P.G.traceSup w F := le_iSup (fun t => eLpNorm (fun y : P.G.level w t => F y.val) 2 (P.G.area w t)) s
      exact (mul_le_mul_right (pow_le_pow_left₀ zero_le he 2) _).trans_eq (mul_right_comm _ _ _)

theorem trace_norm (hf : Measurable F) :
    eLpNorm (slice P D f w F) 2 P.G.volumeG ≤
      ENNReal.ofReal (traceFactor * b D f w) * P.G.traceSup w F := by
  apply Weighted.le_of_sq_eNorm
  refine (trace_square P D f w hf).trans_eq ?_
  rw [traceFactor,mul_assoc (√(3/2:ℝ)),ENNReal.ofReal_mul (Real.sqrt_nonneg _),profile_norm,
    mul_pow,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  ac_rfl

end Curvature.Initial.RowRadial
