import Curvature.Initial.RowRadial.Pairing

/-!
# Integrating the two trace factors

Each angular integral contributes one cap scale. Their product
is the reciprocal frequency. The normalization is counted once
for each differentiated input.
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


open RowDecomposition (traceSize)
def cost (A c C : ℝ) :=
  ‖(normalization:ℂ)‖^2 * |A| * traceFactor^2 * |C| * π * c^2

theorem cost_nonneg (A c C : ℝ) : 0 ≤ cost A c C := by unfold cost; positivity

theorem average {A : Caps} (D : Side A) (f : D.inputs) {B : ℝ} (hb : 0 ≤ B)
    {F : Sphere → ℂ} (h : ∀ w ∈ D.cap, ‖F w‖ ≤ B * b D f w) :
    ‖∫ w in D.cap, F w ∂σ‖ ≤ B * (√π * A.c * A.scale * ‖f.val‖) := by
  refine (norm_integral_le_of_norm_le ((b_integrable D f).const_mul B)
    ((ae_restrict_mem (A.cap_borel D.center)).mono fun w hw => h w hw)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (b_integral D f) hb

private theorem scale_sq (A : Caps) : A.scale^2 = A.Λ⁻¹ := by
  rw [Caps.scale,inv_pow,Real.sq_sqrt A.Λ_pos.le]

private theorem arithmetic (P : Pair) (A C a b : ℝ) :
    ‖(normalization:ℂ)‖^2 *
      (pointCost P A C * (√π * P.caps.c * P.caps.scale * b) *
        (√π * P.caps.c * P.caps.scale * a)) =
    cost A P.caps.c C * P.caps.Λ⁻¹ * P.d⁻¹^2 * traceSize P * a * b := by
  unfold cost pointCost
  rw [← scale_sq,show π = √π ^ 2 from (Real.sq_sqrt Real.pi_pos.le).symm]
  rw [show √(√π^2) = √π from Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

open RowDecomposition (Term Trace FieldFn coefficient traceSize ratio qBound qBound_one)
open CapIncrements (evaluate)

variable {P : Pair} {C : ℝ} {Q : Rows.Value} {f g : FieldFn}
    (u : P.pair.left.inputs) (v : P.pair.right.inputs)
    (hq : Rows.Polynomial Q) (hn : CapTests.NormalHessian P.G P.C₁)
    (h : Term P C f g) (ht : Trace P C f g)


include hq hn h ht

theorem trace :
    ‖CompactPair.I P u v (coefficient P Q f g)‖ ≤
      cost (qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂) P.caps.c C * P.caps.Λ⁻¹ * P.d⁻¹^2 * traceSize P * ‖u.val‖ * ‖v.val‖ := by
  have hc := pointCost_nonneg P (qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂) C
  have hr := P.caps.radius
  have hs := P.caps.scale_pos
  rw [both_eq P u v (h.admissible hq hn),norm_mul,norm_pow,← arithmetic]
  refine mul_le_mul_of_nonneg_left (average P.pair.left u (by positivity) ?_) (by positivity)
  intro w hw
  rw [mul_right_comm (pointCost P (qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂) C)]
  exact average P.pair.right v (mul_nonneg hc (b_nonneg P.pair.left u w))
    (fun z hz => fixed u v hq hn h ht hw hz)

end Curvature.Initial.RowRadial
