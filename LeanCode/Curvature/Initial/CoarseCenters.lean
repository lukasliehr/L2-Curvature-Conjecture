import Curvature.Initial.ScalarPackets.Geometry

/-!
# Non-antipodal centers of occupied patches

Lemma 62.23, `st:fd084-3:coarse-centers`. Only the closed support
of the product of the angular weights is used. There is no need
to choose a frequency input with a nonzero piece.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D)

namespace Partitions
variable (P : Partitions) (h : Width)

def margin := √(2 * P.τ) / 2

theorem margin_pos : 0 < P.margin := by
  have hp := P.threshold.1
  unfold margin
  positivity

theorem radius_margin : 2 * P.ρ ≤ P.margin / 4 := by
  have ht : P.τ ≤ √(2 * P.τ) := Real.le_sqrt_of_sq_le
    (by nlinarith [P.threshold.1,P.threshold.2])
  unfold margin
  linarith [P.radius.2]

theorem occupied_center {i : P.Label h} (hi : (tsupport (P.weight h i)).Nonempty) :
    dist (P.center i.1) i.2.val ≤ P.ρ + P.C * h.val := by
  obtain ⟨w,hw⟩ := hi
  change w ∈ tsupport (P.alpha.weight i.1 * (P.fine h).eta.weight i.2) at hw
  have ha := P.alpha.support i.1 (tsupport_mul_subset_left hw)
  have he := (P.fine h).eta.support i.2 (tsupport_mul_subset_right hw)
  exact (dist_triangle_left _ _ w).trans (add_le_add (mem_closedBall.mp ha) (mem_closedBall.mp he))

theorem coarse_centers (hh : P.C * h.val ≤ P.margin / 4)
    {i j : P.Label h} (ho : ¬ P.opposite i.1 j.1)
    (hi : (tsupport (P.weight h i)).Nonempty) (hj : (tsupport (P.weight h j)).Nonempty) :
    P.margin ≤ ‖i.2.val.val + j.2.val.val‖ := by
  have hm : 2 * P.margin ≤ ‖(P.center i.1).val + (P.center j.1).val‖ := by
    rw [margin,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply Real.sqrt_le_iff.mpr
    rw [norm_add_sq_real,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere]
    unfold opposite at ho
    exact ⟨norm_nonneg _,by linarith⟩
  have ha := P.occupied_center h hi
  have hb := P.occupied_center h hj
  rw [Subtype.dist_eq,dist_eq_norm] at ha hb
  have he := norm_sub_norm_le ((P.center i.1).val + (P.center j.1).val)
    (i.2.val.val + j.2.val.val)
  rw [add_sub_add_comm] at he
  linarith [P.margin_pos,P.radius_margin,
    norm_add_le ((P.center i.1).val - i.2.val.val) ((P.center j.1).val - j.2.val.val)]

end Partitions

end Curvature.Initial.ScalarAssembly
