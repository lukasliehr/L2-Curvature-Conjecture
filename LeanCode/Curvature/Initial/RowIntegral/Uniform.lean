import Curvature.Initial.RowIntegral.Combination
import Curvature.Initial.RowDecomposition
import Curvature.Initial.RowMultiplier.Basic
import Curvature.Initial.CapFactor

/-!
# Freezing the numerical bounds outside the pair quantifier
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

def splitCost (a : Parameters) :=
  RowDecomposition.cost a.C₁ a.Ctr a.c

def polynomialCost (a : Parameters) (R : Row) :=
  qBound R.polynomial a.c a.C₁ a.c₀ a.c₁ a.c₂

def multiplierCost (a : Parameters) (R : Row) :=
  RowMultiplier.cost (CapFactor.cost a.C₁ a.c a.C₀ a.K a.Cco a.cT) a.C₀ a.c
    (polynomialCost a R)

def cost (a : Parameters) (R : Row) (T : ℝ → ℝ → ℝ → ℝ) :=
  2 * (|RowBulk.cost (multiplierCost a R) a.c (splitCost a)| +
    |T (polynomialCost a R) a.c (splitCost a)|)

theorem cost_nonneg (a : Parameters) (R : Row) (T : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ cost a R T := by unfold cost; positivity

variable (ha : For a P)
include ha

theorem split (R : Row) : Split P (splitCost a) R := by
  rw [splitCost,← ha.C₁,← ha.Ctr,← ha.c]
  exact RowDecomposition.decompose P R

theorem polynomial (R : Row) :
    qBound R.polynomial P.caps.c P.C₁ P.c₀ P.c₁ P.c₂ = polynomialCost a R := by
  rw [ha.c,ha.C₁,ha.c₀,ha.c₁,ha.c₂]
  rfl

theorem multiplier (R : Row) :
    RowMultiplier.cost (CapFactor.cost P.C₁ P.caps.c P.caps.C₀ a.K a.Cco a.cT)
      P.caps.C₀ P.caps.c (qBound R.polynomial P.caps.c P.C₁ P.c₀ P.c₁ P.c₂) =
      multiplierCost a R := by
  rw [polynomial ha,ha.C₁,ha.c,ha.C₀]
  rfl

theorem integrate (R : Row) (T : ℝ → ℝ → ℝ → ℝ)
    (hB : ∀ {f g}, Term P (splitCost a) f g →
      Bulk P (splitCost a) .left .right f g ∨ Bulk P (splitCost a) .right .left g f →
      ‖I P u v (coefficient P R.q f g)‖ ≤ RowBulk.cost (multiplierCost a R) P.caps.c
        (splitCost a) * P.caps.Λ⁻¹ * P.d⁻¹^2 * (bulkSize P * √(ratio P)) * ‖u.val‖ * ‖v.val‖)
    (hT : ∀ {f g}, Term P (splitCost a) f g → Trace P (splitCost a) f g →
      ‖I P u v (coefficient P R.q f g)‖ ≤ T (qBound R.polynomial P.caps.c P.C₁ P.c₀ P.c₁ P.c₂)
        P.caps.c (splitCost a) * P.caps.Λ⁻¹ * P.d⁻¹^2 * traceSize P * ‖u.val‖ * ‖v.val‖) :
    Integrable (kernel P u v (row P R)) ((frequencies P).prod P.G.volumeG) ∧
    ‖I P u v (row P R)‖ ≤ cost a R T * factor P * ‖u.val‖ * ‖v.val‖ := by
  refine decomposition u v ha.tests.hessian (split ha R) ?_
  intro f g h
  have he := term u v h (hB h) (hT h)
  rw [polynomial ha,ha.c] at he
  exact he

end Curvature.Initial.RowIntegral
