import Curvature.ScalarRegion.ClosedCuts.Input
import Curvature.ScalarRegion.ClosedCuts.Balance
import Curvature.ScalarRegion.ClosedCuts.Optical
import Curvature.ScalarRegion.ClosedCuts.Finiteness

/-!
# Scalar flux on closed comparison cuts

Lemma 124.6 (`st:fm187-1:closed-scalar-cuts`). Both currents use the
same three graph norms. A missing phase gives an empty sum. The signed
bulk term is the integral over the actual closed cut, including an
empty cut or a cut with empty interior.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

variable {R : CutData} {K : Type*} [Fintype K]

theorem closed_scalar_cuts (c : Cut R) (Z : Field R K) (k : Kind) :
    Z.I < ⊤ ∧
    (∫ x in c.slice, Z.P k (c.b,x) (R.T (c.b,x)) ∂R.μ c.b) +
      (∑ o : c.Opt, ∫ p in c.D ∩ o.val.level, Z.P k p (o.val.phase.L p) ∂o.val.measure) ≤
      R.tilt * Z.I.toReal ^ 2 + ∫ p in c.D, R.div (R.current (Z.P k)) p ∂R.dV :=
  ⟨Z.finite_input.1,(c.balance (Z.good k)).trans (add_le_add_left (Z.initial_bound k) _)⟩

end Curvature.ScalarRegion
