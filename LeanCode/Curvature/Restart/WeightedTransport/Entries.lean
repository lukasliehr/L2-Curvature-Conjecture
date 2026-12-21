import Curvature.Restart.WeightedTransport.Rates
import Curvature.Restart.WeightedTransport.Metric

/-!
# Entry bounds for the metric, second form, and lapse

The inverse derivative and the second label derivative enter
at different orders. Keep the derivative of the lapse in the
larger first-order weight, so no square of that term is needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Transport
variable {Λ M : ℝ}
local notation "S" => Sample Λ M
local notation "one" => (fun _ : S => (1:ℝ))


theorem dg_le (z : S) : ‖D 1 z.g z.x‖ ≤ U z := le_add_of_nonneg_right (norm_nonneg _)
theorem k_le (z : S) : ‖z.k z.x‖ ≤ U z := le_add_of_nonneg_left (norm_nonneg _)
theorem dn_le (z : S) : ‖D 1 z.n z.x‖ ≤ W z := le_add_of_nonneg_left (U_nonneg z)
theorem ddg_le (z : S) : ‖D 2 z.g z.x‖ ≤ E z := by
  refine le_trans ?_ (depth_le z)
  unfold depth
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
theorem dk_le (z : S) : ‖D 1 z.k z.x‖ ≤ E z := by
  refine le_trans ?_ (depth_le z)
  unfold depth
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
theorem ddn_le (z : S) : ‖D 2 z.n z.x‖ ≤ E z :=
  (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (depth_le z)

theorem a_rate (i j : Idx) : Rate one U (fun z y => (z.g y)⁻¹ i j) := by
  refine ⟨fun z => z.slice.smooth_a i j,⟨|Λ|,abs_nonneg _,fun z => ?_⟩,
    fun p => ⟨Λ^2,sq_nonneg _,fun z => ?_⟩⟩
  · rw [mul_one]
    exact (z.slice.inv_le z.inside i j).trans (le_abs_self _)
  · exact (z.slice.inverse_part_le z.inside p i j).trans
      (mul_le_mul_of_nonneg_left (dg_le z) (sq_nonneg _))

theorem grad_rate (r i j : Idx) : Rate U E (fun z : S => fun y => grad z.g y r i j) := by
  refine ⟨fun z => z.slice.smooth_gradient r i j,Bound.of_le fun z => ?_,
    fun p => Bound.of_le fun z => ?_⟩
  · exact (entry_le _ _ _).trans ((part_le z.g z.x r).trans (dg_le z))
  · change |part p (fun y => part r z.g y i j) z.x| ≤ E z
    rw [RicciCoordinates.part_coord (diff (smooth_part z.slice.g_smooth r) z.inside)]
    exact (entry_le _ _ _).trans ((second_le z.g z.x p r).trans (ddg_le z))

theorem k_rate (i j : Idx) : Rate U E (fun z : S => fun y => z.k y i j) := by
  refine ⟨fun z => RicciCoordinates.coord_regular z.slice.k_smooth i j,
    Bound.of_le fun z => (entry_le _ _ _).trans (k_le z),fun p => Bound.of_le fun z => ?_⟩
  change |K z.k p i j z.x| ≤ E z
  rw [K_apply z.slice.k_smooth z.inside]
  exact (entry_le _ _ _).trans ((part_le z.k z.x p).trans (dk_le z))

theorem n_rate : Rate one W (fun z => z.n) := by
  refine ⟨fun z => z.slice.n_smooth,Bound.of_le fun z => ?_,fun p => Bound.of_le fun z => ?_⟩
  · exact (abs_of_pos (z.slice.range _ z.inside).1).trans_le (z.slice.range _ z.inside).2
  · exact (Real.norm_eq_abs _).symm.trans_le ((part_le z.n z.x p).trans (dn_le z))

theorem dn_rate (i : Idx) : Rate W E (fun z : S => part i z.n) := by
  refine ⟨fun z => smooth_part z.slice.n_smooth i,n_rate.der i,fun p => Bound.of_le fun z => ?_⟩
  exact (Real.norm_eq_abs _).symm.trans_le ((second_le z.n z.x p i).trans (ddn_le z))

theorem H_bound (p r i j : Idx) : Bound E (fun z : S => H z.g p r i j z.x) := by
  refine Bound.of_le fun z => ?_
  rw [H_apply z.slice.g_smooth z.inside,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans
    ((entry_le _ _ _).trans ((second_le z.g z.x p r).trans (ddg_le z)))

theorem K_bound (p i j : Idx) : Bound E (fun z : S => K z.k p i j z.x) :=
  (k_rate i j).der p

theorem C_rate (j : Idx) : Rate U E (fun z : S => C z.g j) :=
  Rate.sum fun a => Rate.sum fun c => (a_rate a c).left
    ((grad_rate a c j).sub ((grad_rate j a c).scale (1/2)))

theorem gamma_rate (l i j : Idx) : Rate U E (fun z : S => Γ z.g l i j) :=
  Rate.scale (1/2) (Rate.sum fun a => (a_rate l a).left
    (((grad_rate i j a).add (grad_rate j i a)).sub (grad_rate a i j)))

end Transport
end Curvature.Restart.Exterior
