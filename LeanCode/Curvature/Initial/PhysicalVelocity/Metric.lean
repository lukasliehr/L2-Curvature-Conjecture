import Curvature.Initial.PhysicalVelocity.Basic

/-!
# Entrywise metric inputs and matrix norms

For `st:physical-metric:word-transfer:estimate`, the entry sums
control the full Frobenius norm without a dimension loss. Use
the auxiliary comparison on both inverse slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open RicciCoordinates (Mat form coord)
open Inversion (Seed G n₀ n₁ N η δ defect)
open Sobolev (classicalGradient gradient_norm_sq)

private theorem array_le {u : I → I → ℝ} (hu : ∀ i j, 0 ≤ u i j) :
    ∑ i, ∑ j, u i j ^ 2 ≤ (∑ i, ∑ j, u i j) ^ 2 := by
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => hu i j))
  exact Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => hu i j)

theorem matrix_bound {g : Field} (hg : ContDiff ℝ ∞ g) (x : Space) :
    ‖g x‖ₑ ≤ n₀ g := by
  have he : ‖g x‖ ≤ ∑ i, ∑ j, ‖g x i j‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [frobenius_norm_sq]
    simpa only [Real.norm_eq_abs,sq_abs] using
      (array_le (u := fun i j => ‖g x i j‖) fun _ _ => norm_nonneg _)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  simp only [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => norm_nonneg (g x i j)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),ofReal_norm]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Inversion.continuous_sup (Inversion.entry_continuous hg i j).1 x

theorem gradient_bound {g : Field} (hg : ContDiff ℝ ∞ g) (x : Space) :
    ‖classicalGradient g x‖ ≤
      ∑ i, ∑ j, ‖classicalGradient (fun y => g y i j) x‖ := by
  refine le_of_sq_le_sq (le_trans ?_ (array_le (u := fun i j =>
    ‖classicalGradient (fun y => g y i j) x‖) fun _ _ => norm_nonneg _)) (by positivity)
  have he (i j k : I) : classicalGradient (fun y => g y i j) x k =
      classicalGradient g x k i j := PhysicalTransfer.gradient_map hg (coord i j) x k
  simp only [gradient_norm_sq,frobenius_norm_sq,he,Real.norm_eq_abs,sq_abs]
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem gradient_lp {g : Field} (hg : ContDiff ℝ ∞ g) :
    eLpNorm (classicalGradient g) 3 volume ≤ n₁ g := by
  let F (i j : I) (x : Space) := ‖classicalGradient (fun y => g y i j) x‖
  have hc (i j : I) : Continuous (F i j) :=
    (Inversion.entry_continuous hg i j).2.norm
  refine le_trans (b := eLpNorm (∑ i, ∑ j, F i j) 3 volume) (eLpNorm_mono fun x => ?_) ?_
  · simp only [Finset.sum_apply]
    exact (gradient_bound hg x).trans (le_abs_self _)
  have hh (i : I) : Continuous (∑ j, F i j) := by
    rw [show (∑ j, F i j) = fun x => ∑ j, F i j x from funext fun _ => Finset.sum_apply ..]
    exact continuous_finsetSum _ fun j _ => hc i j
  refine (eLpNorm_sum_le (s := Finset.univ) (f := fun i => ∑ j, F i j)
    (fun i _ => (hh i).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 3)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (eLpNorm_sum_le (f := F i) (fun j _ => (hc i j).aestronglyMeasurable)
    (by norm_num)).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  unfold F
  rw [eLpNorm_norm]

theorem form_bound (Y : Mat 3) (q : Space) :
    |form Y q q| ≤ ‖Y‖ * ‖q‖^2 := by
  rw [Parabolic.Graph.form_inner]
  refine (abs_real_inner_le_norm ..).trans ?_
  have he := ((euclideanOperator Y).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_frobenius Y) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring)

namespace Input
variable {g h : Field} {u : Seed} (D : Input g h u)
include D

theorem first_near (x : Space) : ‖G g x - 1‖ ≤ d g h := by
  apply (ENNReal.ofReal_le_ofReal_iff (d_nonneg _ _)).mp
  rw [ofReal_norm,D.size]
  exact (matrix_bound (Inversion.defect_smooth D.data.physical.inverse.smooth) x).trans
    (le_self_add.trans le_self_add)

theorem second_near (x : Space) : ‖G h x - 1‖ ≤ 2 * d g h := by
  refine (PhysicalTransfer.inverse_deviation D.data.background D.comparison x).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply (ENNReal.ofReal_le_ofReal_iff (d_nonneg _ _)).mp
  rw [ofReal_norm,D.size]
  exact (matrix_bound (Inversion.defect_smooth D.data.background.smooth) x).trans
    (le_self_add.trans le_add_self)

theorem distance (x : Space) : ‖G g x - G h x‖ ≤ 3 * d g h := by
  have he := norm_sub_le (G g x - 1) (G h x - 1)
  rw [sub_sub_sub_cancel_right] at he
  linarith only [he,D.first_near x,D.second_near x]

end Input
end Curvature.Initial.PhysicalVelocity
