import Curvature.Initial.PacketInput.Estimates

/-!
# Inputs for the pointwise and Sobolev packet bounds

Use the graph and the Cartesian representatives of the actual
packet. The budget counts all seven terms of its error norm.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedErrors
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient)
open PacketInput (Parameters Base H2real)
open DiagonalCaps (Geometry H1real)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε C : ℝ} {D : Base P ε}

def budget (C : ℝ) := 7 * C

theorem budget_one (hc : 1 ≤ C) : 1 ≤ budget C :=
  one_le_mul_of_one_le_of_one_le (by norm_num) hc

structure Data (D : Base P ε) (C : ℝ) : Prop where
  one : 1 ≤ C
  metric : H2real D.metricError ≤ ENNReal.ofReal (C * ε)
  normal : ∀ w, H2real (D.normalError w) ≤ ENNReal.ofReal (C * ε)
  angular : ∀ w, H1real (D.angularError w) ≤ ENNReal.ofReal (C * ε)
  angular_lapse : ∀ w, H1real (D.angularLapse w) ≤ ENNReal.ofReal (C * ε)
  value : ∀ w x, |D.graph.a w x - 1| ≤ C * ε
  lapse : ∀ w x, ‖D.angularLapse w x‖ ≤ C * ε
  error : ∀ w x, ‖D.normalError w x‖ ≤ C * ε
  derivative : ∀ w x, ‖D.angularError w x‖ ≤ C * ε
  hessian : ∀ w x, D.hessianLength w x ≤ C

namespace Data
variable (h : Data D C) (hb : budget C ≤ P.C)
include h hb

theorem constant : C ≤ P.C :=
  (le_mul_of_one_le_left (zero_le_one.trans h.one) (by norm_num : (1:ℝ) ≤ 7)).trans hb

theorem scaled : C * ε ≤ P.C * ε :=
  mul_le_mul_of_nonneg_right (h.constant hb) D.size.1.le

theorem small : C * ε ≤ 1/8 := (h.scaled hb).trans D.bound

theorem hessian_bound (w : Sphere) (x : Space) :
    D.hessianLength w x ≤ P.C :=
  (h.hessian w x).trans (h.constant hb)

omit h hb in
theorem sup {E : Type*} [NormedAddCommGroup E] {f : Space → E} {A : ℝ}
    (hu : ∀ x, ‖f x‖ ≤ A) : Bounds.sup f ≤ ENNReal.ofReal A :=
  iSup_le fun x => (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (hu x))

theorem estimates (w : Sphere) : D.errors w ≤ ENNReal.ofReal (P.C * ε) := by
  have ha : Bounds.sup (fun x => D.graph.a w x - 1) ≤ ENNReal.ofReal (C * ε) :=
    sup (fun x => by simpa only [Real.norm_eq_abs] using h.value w x)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add h.metric (h.normal w)) ha) (sup (h.error w))) (sup (h.derivative w)))
    (h.angular w)) (h.angular_lapse w)).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb D.size.1.le))
  rw [budget,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7),ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

end Data

end Curvature.Initial.SelectedErrors
