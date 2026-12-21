import Curvature.Restart.WeightedTransport.Polynomial
import Curvature.Restart.WeightedTransport.Momentum
import Curvature.Restart.WeightedTransport.CurvatureEvolution

/-!
# Uniform entry bounds for all four error arrays

The differentiated momentum constraint removes the apparent
second derivatives of k. The auxiliary expression for that
contraction is defined on a single slice, before imposing evolution.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency true

namespace Transport
variable {Λ M : ℝ}
local notation "S" => Sample Λ M
local notation "one" => (fun _ : S => (1:ℝ))


theorem connection_rate (j : Idx) : Rate E E (fun z : S => connections z.g z.k j) :=
  Rate.sum fun i => Rate.sum fun a =>
    (a_rate i a).mul (Rate.sum fun l =>
      ((gamma_rate l i a).square (k_rate l j)).add
        ((gamma_rate l i j).square (k_rate a l)))
      (self_one.left self_error) (first_uniform.left self_error) (self_one.left self_error)

def momentumError (g k : X → Mat) (p j : Idx) (x : X) :=
  part p (connections g k j) x -
    ∑ i, ∑ a, part p (fun y => (g y)⁻¹ i a) x * K k i a j x

theorem momentum_bound (p j : Idx) :
    Bound E (fun z : S => momentumError z.g z.k p j z.x) :=
  ((connection_rate j).der p).sub (Bound.sum fun i => Bound.sum fun a =>
    (((a_rate i a).der p).trans first_uniform).left (K_bound i a j))

theorem V_bound (p j : Idx) : Bound E (fun z : S => V z.g z.n p j z.x) :=
  Bound.scale (1/2) ((n_rate.val.left ((C_rate j).der p)).sub ((dn_rate j).der p))

theorem F_bound (p r i j : Idx) : Bound E (fun z : S => F z.k z.n p r i j z.x) :=
  ((((dn_rate r).der p).neg.right ((k_rate i j).val.trans first_uniform)).sub
    (((n_rate.der p).trans total_uniform).left (K_bound r i j))).sub
      (((n_rate.der r).trans total_uniform).left (K_bound p i j))

theorem G_bound (p i j : Idx) : Bound E (fun z : S => G z.g z.k z.n p i j z.x) :=
  (((lower_rate i j).der p).sub (Bound.sum fun r => Bound.sum fun l =>
    (((weighted_rate r l).der p).trans total_uniform).left (H_bound r l i j))).add
      (Bound.scale (1/2) (((((n_rate.der p).trans total_uniform).left
        (((C_rate j).der i).add ((C_rate i).der j))).sub
          (((n_rate.der i).trans total_uniform).left ((C_rate j).der p))).sub
            (((n_rate.der j).trans total_uniform).left ((C_rate i).der p))))

theorem expanded_bound (i j : Idx) : Bound E (fun z : S => expanded z.g z.k z.n i j z.x) :=
  ((((dn_rate j).der i).neg.sub (Bound.sum fun r => Bound.sum fun l =>
    (weighted_rate r l).val.left (H_bound r l i j))).add
      ((n_rate.val.scale (1/2)).left (((C_rate j).der i).add ((C_rate i).der j)))).add
        (lower_rate i j).val

end Transport
end Curvature.Restart.Exterior
