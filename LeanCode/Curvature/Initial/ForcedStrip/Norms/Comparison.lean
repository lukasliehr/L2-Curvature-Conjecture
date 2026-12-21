import Curvature.Initial.ForcedStrip.Norms.Tensor
import Curvature.Alignment.MatrixRoots

/-!
# Metric and Cartesian component lengths in all tensor types

Item (S4) of `st:initial-angular:setting`. The two frame matrices
are mutual inverses. The comparison constants count only the slots
and the number of components, independently of position.
-/

open Filter MeasureTheory Matrix Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open RicciCoordinates (Mat entry_le)
open Continuity (invRoot)
open Alignment.MatrixRoots (cone root invRoot_eq)
open Parabolic.Graph (Field)
variable {r t : ℕ} {G : Mat 3} {g k : Field} {CL ε : ℝ}

def count (r t : ℕ) : ℝ := Fintype.card (Slot r t)
def cost (r t : ℕ) := count r t * 2^(r+t)

theorem cost_nonneg (r t : ℕ) : 0 ≤ cost r t := by unfold cost count; positivity

theorem norm_le_sum (u : AmbientTensor r t) : ‖u‖ ≤ ∑ i, |u i| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |u i|) (fun _ _ => abs_nonneg _)

theorem sum_le_norm (u : AmbientTensor r t) : ∑ i, |u i| ≤ count r t * ‖u‖ := by
  refine (Finset.sum_le_sum (s := Finset.univ) (f := fun i => |u i|)
    (g := fun _ => ‖u‖) fun i _ => PiLp.norm_apply_le u i).trans_eq ?_
  simp [count]

theorem matrix_le {A B : Mat 3} {K : ℝ} (ha : ∀ i j, |A i j| ≤ K)
    (hb : ∀ i j, |B i j| ≤ K) (I J : Slot r t) : |matrix r t A B I J| ≤ K^(r+t) := by
  have hh {Z : Mat 3} (hz : ∀ i j, |Z i j| ≤ K) {d : ℕ} (u v : Fin d → Fin 3) :
      |∏ i, Z (u i) (v i)| ≤ K^d := by
    rw [Finset.abs_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
      (fun i _ => hz (u i) (v i))
  rw [matrix_apply,abs_mul,pow_add]
  exact mul_le_mul (hh ha _ _) (hh hb _ _) (abs_nonneg _)
    (pow_nonneg ((abs_nonneg _).trans (ha 0 0)) _)

theorem change_le {A B : Mat 3} (ha : ∀ i j, |A i j| ≤ 2)
    (hb : ∀ i j, |B i j| ≤ 2) (u : AmbientTensor r t) (I : Slot r t) :
    |change A B u I| ≤ 2^(r+t) * ∑ J, |u J| := by
  rw [change_apply,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (matrix_le ha hb I J) (abs_nonneg _))

private theorem entry_op (A : Mat 3) (ha : ‖euclideanOperator A‖ ≤ 2) (i j : Fin 3) :
    |A i j| ≤ 2 := by
  have he : euclideanOperator A (Sobolev.axis j) i = A i j := by
    simp [euclideanOperator_apply,Sobolev.axis]
  rw [← he]
  exact (PiLp.norm_apply_le _ _).trans (((euclideanOperator A).le_opNorm _).trans
    (by simpa [Sobolev.axis] using ha))

open scoped MatrixOrder in
theorem frame_bounds (h : S1 CL ε g k) (x) :
    (∀ i j, |dual (g x) i j| ≤ 2) ∧ (∀ i j, |invRoot (g x) i j| ≤ 2) ∧
    invRoot (g x) * dual (g x) = 1 ∧ dual (g x) * invRoot (g x) = 1 := by
  have hp := h.data.positive x
  obtain ⟨_,Q,hq,he,_,_,hu,hi,_⟩ := MatrixBounds.elliptic (h.data.metric_symm x)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun v => by rw [← Parabolic.Graph.form_dot]; exact h.elliptic x v)
  have he' : dual (g x) = Q := by rw [dual,← he,CFC.sqrt_sq Q hq.posSemidef.nonneg]
  have hi' : invRoot (g x) = Q⁻¹ := by
    rw [invRoot,← he,← Matrix.inv_pow',CFC.sqrt_sq _ hq.inv.posSemidef.nonneg]
  rw [he',hi']
  have hu' := isUnit_iff_ne_zero.mpr hq.det_pos.ne'
  refine ⟨entry_op _ (hu.trans ?_),entry_op _ (hi.trans ?_),
    Matrix.nonsing_inv_mul Q hu',Matrix.mul_nonsing_inv Q hu'⟩
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  · rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,← Real.sqrt_inv]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem length_le (h : S1 CL ε g k) (x) (u : AmbientTensor r t) :
    length (g x) u ≤ cost r t * ∑ i, |u i| := by
  obtain ⟨ha,hb,_⟩ := frame_bounds h x
  refine (norm_le_sum _).trans ((Finset.sum_le_sum fun i _ => change_le ha hb u i).trans_eq ?_)
  simp [cost,count,mul_assoc]

theorem component_le (h : S1 CL ε g k) (x) (u : AmbientTensor r t) (i : Slot r t) :
    |u i| ≤ cost r t * length (g x) u := by
  obtain ⟨ha,hb,h₁,h₂⟩ := frame_bounds h x
  have he := (change_le hb ha (change (dual (g x)) (invRoot (g x)) u) i).trans
    (mul_le_mul_of_nonneg_left (sum_le_norm _) (by positivity))
  rw [change_change,h₁,h₂,change_one] at he
  rw [cost,mul_comm (count _ _),mul_assoc]
  exact he

end Curvature.Initial.ForcedStrip.Norms
