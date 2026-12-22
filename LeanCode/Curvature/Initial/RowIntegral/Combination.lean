import Curvature.Initial.NearSupply
import Curvature.Initial.RowDecomposition.Admissible
import Curvature.Initial.RowBulk.Pairing

/-!
# Combining the two terms in a row without dividing by the size of any field
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowIntegral
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open CapTests (Tests)
open Rows (Row)
open RowDecomposition (row coefficient FieldFn Bulk Trace Term Split ratio bulkSize traceSize qBound)
open CompactPair (Coefficient frequencies kernel I)
open NearSupply (Parameters For factor RowsBound)
open Differentiate (normalization)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {a : Parameters} {P : Pair} {R : Row} {C B J : ℝ} {Q : Rows.Value}
    {f g : FieldFn} (u : P.pair.left.inputs) (v : P.pair.right.inputs)

def bulkFactor (P : Pair) :=
  P.caps.Λ⁻¹ * P.d⁻¹^2 * (bulkSize P * √(ratio P))

def traceFactor (P : Pair) := P.caps.Λ⁻¹ * P.d⁻¹^2 * traceSize P

theorem factors (P : Pair) : 0 ≤ bulkFactor P ∧ 0 ≤ traceFactor P ∧
    bulkFactor P + traceFactor P = factor P := by
  have hc := RowBulk.bulk_nonneg P
  have hd := P.d_pos
  have hl := P.caps.Λ_pos
  refine ⟨by unfold bulkFactor; positivity,by unfold traceFactor traceSize; positivity,?_⟩
  rw [factor,mul_add]
  rfl

theorem combine {D H b t u v x : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x ≤ D*b*u*v ∨ x ≤ H*t*u*v) :
    x ≤ (|D|+|H|)*(b+t)*u*v := by
  rcases hx with he|he
  · have hh := (le_abs_self D).trans (le_add_of_nonneg_right (abs_nonneg H))
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hh (le_add_of_nonneg_right ht) hb (by positivity)) hu) hv)
  have hh := (le_abs_self H).trans (le_add_of_nonneg_left (abs_nonneg D))
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hh (le_add_of_nonneg_left hb) ht (by positivity)) hu) hv)

theorem term (h : Term P C f g)
    (bulk : Bulk P C .left .right f g ∨ Bulk P C .right .left g f →
      ‖I P u v (coefficient P Q f g)‖ ≤ B * P.caps.Λ⁻¹ * P.d⁻¹^2 *
        (bulkSize P * √(ratio P)) * ‖u.val‖ * ‖v.val‖)
    (trace : Trace P C f g →
      ‖I P u v (coefficient P Q f g)‖ ≤ J * P.caps.Λ⁻¹ * P.d⁻¹^2 *
        traceSize P * ‖u.val‖ * ‖v.val‖) :
    ‖I P u v (coefficient P Q f g)‖ ≤ (|B| + |J|) * factor P * ‖u.val‖ * ‖v.val‖ := by
  obtain ⟨hb,ht,hf⟩ := factors P
  rw [← hf]
  apply combine hb ht (norm_nonneg _) (norm_nonneg _)
  rcases or_assoc.mpr h.mode with hm|hm
  · exact Or.inl ((bulk hm).trans_eq (by unfold bulkFactor; ring))
  exact Or.inr ((trace hm).trans_eq (by unfold traceFactor; ring))

theorem decomposition (hn : CapTests.NormalHessian P.G P.C₁) (hs : Split P C R)
    (hb : ∀ {f g}, Term P C f g →
      ‖I P u v (coefficient P R.q f g)‖ ≤ B * factor P * ‖u.val‖ * ‖v.val‖) :
    Integrable (kernel P u v (row P R)) ((frequencies P).prod P.G.volumeG) ∧
    ‖I P u v (row P R)‖ ≤ 2*B * factor P * ‖u.val‖ * ‖v.val‖ := by
  obtain ⟨f,g,a,b,h₁,h₂,he⟩ := hs
  have hi := CompactPair.absolute P u v (h₁.admissible R.polynomial hn)
  have hj := CompactPair.absolute P u v (h₂.admissible R.polynomial hn)
  have hk : kernel P u v (row P R) =
      kernel P u v (coefficient P R.q f g) + kernel P u v (coefficient P R.q a b) := by
    funext y
    simp only [kernel,he,mul_add,Pi.add_apply]
  refine ⟨hk.symm ▸ hi.add hj,?_⟩
  have hx : I P u v (row P R) =
      I P u v (coefficient P R.q f g) + I P u v (coefficient P R.q a b) := by
    rw [I,hk,integral_add' hi hj,mul_add]
    rfl
  rw [hx]
  exact (norm_add_le ..).trans ((add_le_add (hb h₁) (hb h₂)).trans_eq (by ring))

end Curvature.Initial.RowIntegral
