import Curvature.Initial.ShellPointwise.Values

/-!
# Consequences of the uniform angular error bound

The unshifted normal Hessian is uniformly bounded. Its error
relative to the round inclusion retains the small-data factor.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellPointwise
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (frame)
open SelectedCartesian (da dN core core_open mem_outer)
open Bounds (GraphData Regular)
open RicciCoordinates (Mat form)
open Sobolev (axis classicalGradient)
open ShellOuter (Control)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {C η : ℝ} {g k : Field} {u : Seed} {r : Regular g u}
    {w : Sphere} {x : Ambient}

section
variable (r : Regular g u) (w : Sphere) (x : Ambient)

theorem ddN_nonneg : 0 ≤ ddN r w x := Real.sqrt_nonneg _

theorem lapse_le : |r.a w x - 1| ≤ errors r w x :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans
        (le_add_of_nonneg_right (ddN_nonneg r w x))))

theorem da_le : ‖da r w x‖ ≤ errors r w x :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans
        (le_add_of_nonneg_right (ddN_nonneg r w x))))

theorem normal_le : ‖r.N w x - w.val‖ ≤ errors r w x :=
  (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (norm_nonneg _))).trans
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (ddN_nonneg r w x)))

theorem dN_le : ‖dN r w x‖ ≤ errors r w x :=
  (le_add_of_nonneg_left (add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))
    (norm_nonneg _))).trans (le_add_of_nonneg_right (ddN_nonneg r w x))

theorem ddN_le : ddN r w x ≤ errors r w x :=
  le_add_of_nonneg_left (by positivity)

end

open ForcedStrip (Datum Types Phase)
open CoreAgreement (Match)
variable {τ : Types} {CL : ℝ} {F : Phase} {g₀ k₀ : Field}
    (H : Datum τ CL η g₀ k₀ F) (hs : η ≤ ForcedStrip.Second.threshold CL) (hm : Match g₀ F r)
    (h : Control r k C η)

include H hs hm h

theorem hessian_bound (w : Sphere) (x : Ambient) :
    hessian r w x ≤ 4 * (cost CL C + 1) := by
  have he := ((ddN_le r w x).trans (pointwise H hs hm h w x)).trans
    (mul_le_of_le_one_right (zero_le_one.trans (cost_one H.ambient.constant C)) H.ambient.unit)
  exact (hessian_le r w x).trans (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by norm_num))

theorem lapse_bounds (hsmall : cost CL C * η ≤ 1/2) (w : Sphere) (x : Ambient) :
    r.a w x ∈ Icc (1/2:ℝ) (3/2) := by
  have he := (lapse_le r w x).trans ((pointwise H hs hm h w x).trans hsmall)
  exact ⟨by linarith only [(abs_le.mp he).1],by linarith only [(abs_le.mp he).2]⟩

end Curvature.Initial.ShellPointwise
