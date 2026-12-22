import Curvature.Initial.RowDecomposition.Polynomial
import Curvature.Initial.RowHolder
import Curvature.Initial.RowFields.Metric

/-!
# Pairing a bulk wave with the opposite field

Keep the wave estimate in Euclidean volume. Apply Cauchy--Schwarz
there, and pay the upper density once for the resulting first norm.
The power of the surviving symbol is multiplied into the opposite
field estimate, so no division by a symbol size is needed.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowBulk
open Angular (Sphere Space σ)
open StructuredSymbol (Pair)
open RowDecomposition (Term Bulk FieldFn coefficient bulk bulkSize ratio qBound)
open CapIncrements (evaluate)
open Differentiate (normalization unit)
open Parabolic.Graph (Ambient)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Pair} {C M : ℝ} {Q : Rows.Value} {f g : FieldFn}

def density := (2:ℝ)^((3:ℝ)/2)

def partialCost (P : Pair) (M C : ℝ) :=
  P.d⁻¹ ^ 2 * density * |M| * √(P.caps.Λ * P.caps.scale / P.d) *
    P.caps.Λ⁻¹ * |C| * bulkSize P

def cost (M c C : ℝ) :=
  ‖(normalization : ℂ)‖^2 * density * |M| * √π * |c| * |C|

theorem density_nonneg : 0 ≤ density := by unfold density; positivity

theorem cost_nonneg (M c C : ℝ) : 0 ≤ cost M c C := by
  have hd := density_nonneg
  unfold cost
  positivity

theorem bulk_nonneg (P : Pair) : 0 ≤ bulkSize P := by
  have hd := P.size
  have he := P.nonneg
  have hp := P.ε_pos
  unfold bulkSize RowDecomposition.size StructuredSymbol.F
  positivity

theorem partial_nonneg (P : Pair) (M C : ℝ) : 0 ≤ partialCost P M C := by
  have hd := density_nonneg
  have hL := P.caps.Λ_pos
  have hb := bulk_nonneg P
  unfold partialCost
  positivity

theorem first_norm (P : Pair) (V : Space → ℂ) :
    eLpNorm V 1 P.G.volumeG ≤ ENNReal.ofReal density * eLpNorm V 1 volume := by
  rw [P.G.volume_eq]
  simpa only [ENNReal.toReal_one,mul_one,density] using
    (AuxiliaryMetric.compare (RowFields.metric P) P.G.elliptic V 1).2

private theorem metric_pair (P : Pair) {V W : Space → ℂ}
    (hv : Measurable V) (hw : Measurable W) :
    ‖∫ x, (P.d : ℂ)⁻¹ ^ 2 * (V x * W x) ∂P.G.volumeG‖ₑ ≤
      ENNReal.ofReal (P.d⁻¹ ^ 2 * density) * (eLpNorm V 2 volume * eLpNorm W 2 volume) := by
  have hh : eLpNorm (fun x => V x * W x) 1 volume ≤
      eLpNorm V 2 volume * eLpNorm W 2 volume :=
    RowHolder.two hv.aestronglyMeasurable hw.aestronglyMeasurable
      (.of_forall fun _ => (norm_mul ..).le)
  have he := (first_norm P _).trans (mul_le_mul_right hh _)
  rw [eLpNorm_one_eq_lintegral_enorm] at he
  rw [integral_const_mul,enorm_mul,← ofReal_norm,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg P.d_pos.le,ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
  exact mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans he) _

theorem pairing {V W : Space → ℂ} {e y : ℝ} {j : ℕ} (he : 0 ≤ e) (hy : 0 ≤ y)
    (hv : Measurable V) (hw : Measurable W)
    (hV : eLpNorm V 2 volume ≤
      ENNReal.ofReal (M * √(P.caps.Λ * P.caps.scale / P.d) * P.D^j * P.caps.Λ⁻¹ * y) *
      ENNReal.ofReal e)
    (hW : ENNReal.ofReal (P.D^j) * eLpNorm W 2 volume ≤ ENNReal.ofReal (C * bulkSize P)) :
    ‖∫ x, (P.d : ℂ)⁻¹ ^ 2 * (V x * W x) ∂P.G.volumeG‖ ≤ partialCost P M C * e * y := by
  let B := |M| * √(P.caps.Λ * P.caps.scale / P.d) * P.caps.Λ⁻¹ * y
  have hD := P.size
  have hL := P.caps.Λ_pos
  have hb := bulk_nonneg P
  have hd := density_nonneg
  have hB : 0 ≤ B := by unfold B; positivity
  have h₁ : eLpNorm V 2 volume ≤ ENNReal.ofReal (B*e) * ENNReal.ofReal (P.D^j) := by
    refine hV.trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hB he),
      show B*e*P.D^j = (B*P.D^j)*e by ring,ENNReal.ofReal_mul (mul_nonneg hB (pow_nonneg (zero_le_one.trans hD) j))]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    unfold B
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M)
        (Real.sqrt_nonneg _)) (by positivity)) (by positivity)) hy).trans_eq ?_
    ring
  have h₂ := hW.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hb))
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (partial_nonneg P M C) he) hy),
    ofReal_norm]
  refine (metric_pair P hv hw).trans ?_
  rw [show partialCost P M C * e * y = (P.d⁻¹ ^ 2 * density) * (B*e * (|C| * bulkSize P)) by
    unfold B partialCost; ring,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hd),
    ENNReal.ofReal_mul (mul_nonneg hB he)]
  exact mul_le_mul_right ((mul_le_mul_left h₁ _).trans
    ((mul_assoc ..).trans_le (mul_le_mul_right h₂ _))) _

end Curvature.Initial.RowBulk
