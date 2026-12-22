import Curvature.FIO.Gap.Resolvent

/-!
# The interval-independent gap bound on complex L²

Apply the first-order estimate to the form tested on reciprocal
square roots and then to the original form.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section

namespace Curvature.FIO.Gap
variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {a A b B d : ℝ}
    (r : Multiplier μ a A) (s : Multiplier ν b B) {H : Form (Lp ℂ 2 μ) (Lp ℂ 2 ν)}

theorem first_multiplier (hd : 0 ≤ d)
    (h : ∀ f g, ‖L r.op s.op H f g‖ ≤ d * ‖f‖ * ‖g‖)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : ‖H f g‖ ≤ d * ‖f‖ * ‖g‖ / (a+b) :=
  first (H := H) r.pos r.ordered s.pos s.ordered r.gap_norm s.gap_norm hd h f g

theorem second (hd : 0 ≤ d)
    (h : ∀ f g, ‖L r.op s.op (L r.op s.op H) f g‖ ≤ d * ‖r.op f‖ * ‖s.op g‖)
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : ‖H f g‖ ≤ d/4 * ‖f‖ * ‖g‖ :=
  twice (r.upper_pos.trans_le (le_max_left A B)) (r.cayley (le_max_left _ _))
    (s.cayley (le_max_right _ _)) r.sqrt.inv.op s.sqrt.inv.op
    r.sqrt.inv_op s.sqrt.inv_op r.op_inv_sqrt s.op_inv_sqrt r.inv_sqrt_op s.inv_sqrt_op
    hd h f g

end Curvature.FIO.Gap
