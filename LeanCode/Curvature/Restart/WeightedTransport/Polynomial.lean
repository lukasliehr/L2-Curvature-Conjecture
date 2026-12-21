import Curvature.Restart.WeightedTransport.Entries

/-!
# Differentiating the quadratic terms

For each monomial in the coordinate Ricci polynomial pair the two
first-order factors before taking the estimate. The same product
rule controls the square of the second fundamental form.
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

open RicciCoordinates (firstD traceProduct crossProduct gaugeD)

theorem inverseRate (i a c : Idx) :
    Rate U E (fun z : S => fun y => RicciCoordinates.D (z.g y)⁻¹ (grad z.g y) i a c) := by
  simp_rw [RicciCoordinates.D_apply]
  have h := (Rate.sum fun e => Rate.sum fun l =>
    ((a_rate (Λ := Λ) (M := M) a l).left (grad_rate i l e)).right (a_rate e c)).scale (-1)
  simpa only [neg_one_mul] using h

theorem symbolRate (i j l : Idx) : Rate U E
    (fun z : S => fun y => RicciCoordinates.L (grad z.g y) i j l) :=
  ((grad_rate i j l).add (grad_rate j i l)).sub (grad_rate l i j)

theorem firstRate (i j : Idx) : Rate E E
    (fun z : S => fun y => firstD (z.g y)⁻¹ (grad z.g y) i j) :=
  Rate.scale (1/2) (Rate.sum fun k => Rate.sum fun l =>
    (inverseRate k k l).square (symbolRate i j l))

theorem gaugeRate (i j : Idx) : Rate E E
    (fun z : S => fun y => gaugeD (z.g y)⁻¹ (grad z.g y) i j) :=
  Rate.sum fun a => Rate.sum fun c => (inverseRate i a c).square (grad_rate a c j)

theorem traceRate (i j : Idx) : Rate E E
    (fun z : S => fun y => traceProduct (z.g y)⁻¹ (grad z.g y) i j) :=
  Rate.sum fun k => Rate.sum fun a => (gamma_rate k k a).square (gamma_rate a i j)

theorem crossRate (i j : Idx) : Rate E E
    (fun z : S => fun y => crossProduct (z.g y)⁻¹ (grad z.g y) i j) :=
  Rate.sum fun k => Rate.sum fun a => (gamma_rate k j a).square (gamma_rate a i k)

theorem Q_rate (i j : Idx) : Rate E E
    (fun z : S => fun y => Q (z.g y)⁻¹ (grad z.g y) i j) :=
  (((firstRate i j).add (traceRate i j)).sub (crossRate i j)).sub
    (((gaugeRate i j).add (gaugeRate j i)).scale (1/2))

theorem square_rate (i j : Idx) : Rate E E (fun z : S => kSquare z.g z.k i j) :=
  Rate.sum fun a => Rate.sum fun c => ((a_rate a c).left (k_rate i a)).square (k_rate j c)

theorem mixed_rate (l i j : Idx) : Rate E E
    (fun z : S => fun y => Γ z.g l i j y * part l z.n y) :=
  (gamma_rate l i j).mul (dn_rate l) product_error (self_error.right total_uniform)
    (first_uniform.left self_error)

theorem lower_rate (i j : Idx) : Rate E E (fun z : S => lowerK z.g z.k z.n i j) :=
  (Rate.sum fun l => mixed_rate l i j).add
    (n_rate.mul ((Q_rate i j).sub ((square_rate i j).scale 2))
      (self_one.left self_error) (total_uniform.left self_error) (self_one.left self_error))

theorem weighted_rate (i j : Idx) :
    Rate one W (fun z => fun y => z.n y * (z.g y)⁻¹ i j) :=
  n_rate.mul (a_rate i j) (self_one.left self_one) (self_total.right self_one)
    (self_one.left first_total)

end Transport
end Curvature.Restart.Exterior
