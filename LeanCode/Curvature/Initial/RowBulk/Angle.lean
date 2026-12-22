import Curvature.Initial.RowBulk.Identity
import Curvature.Initial.RowRadial.Mass

/-!
# Integrating the remaining angular profile

Radial Plancherel bounds the profile mass on its cap. The
cancellation of the square root of the frequency against the
cap scale leaves precisely the square root of the angular ratio.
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

theorem angle {e : ℝ} (he : 0 ≤ e) (s : DiagonalCaps.Side P.caps) (u : s.inputs)
    {G : Sphere → ℂ}
    (h : ∀ w ∈ s.cap, ‖G w‖ ≤ partialCost P M C * e * RowRadial.b s u w) :
    ‖(normalization : ℂ)^2 * ∫ w in s.cap, G w ∂σ‖ ≤
      cost M P.caps.c C * P.caps.Λ⁻¹ * P.d⁻¹^2 * (bulkSize P * √(ratio P)) * e * ‖u.val‖ := by
  have hc := (RowRadial.b_integrable s u).const_mul (partialCost P M C * e)
  have hh : ‖∫ w in s.cap, G w ∂σ‖ ≤
      ∫ w in s.cap, partialCost P M C * e * RowRadial.b s u w ∂σ :=
    norm_integral_le_of_norm_le hc ((ae_restrict_mem (P.caps.cap_borel s.center)).mono h)
  rw [integral_const_mul] at hh
  rw [norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left (RowRadial.b_integral s u)
      (mul_nonneg (partial_nonneg P M C) he))) (sq_nonneg _)).trans_eq (collect P M C e _)

theorem measurable_slice {f : FieldFn} (hf : RowDecomposition.bounded f) (w : Sphere) :
    Measurable (f w) :=
  hf.measurable.comp (measurable_id.prodMk measurable_const)

end Curvature.Initial.RowBulk
