import Curvature.Initial.FirstOrder.Tensor.Pair

/-!
# Uniform comparison with Cartesian entries

Lemma 53.14. Both the orthonormal frame and its reverse change
have entries bounded by two. Constants depend only on the numbers
of slots and of real copies.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Label Plane Ambient)
open RicciCoordinates (Mat form field)
open Continuity (region box invRoot invRoot_sq invRoot_pos frame frame_pairing)
open Curvature.Tensor (Entries act_apply act_comp)
open Sobolev (axis)

variable {m r s : ℕ} {b : ℝ} {g : Field} {f dt : Label → ℝ} {G : Mat 3}
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def comparison (m r s : ℕ) := (Fintype.card (Slot m r s) + 1 : ℝ) * (2^r * 2^s)

theorem comparison_one (m r s : ℕ) : 1 ≤ comparison m r s :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))

private theorem change_bound {A B : Mat 3} (ha : ∀ i j, |A i j| ≤ 2)
    (hb : ∀ i j, |B i j| ≤ 2) (W : Array m r s) (i : Slot m r s) :
    |component (change B A W) i| ≤ (2^r * 2^s) * ∑ j : Slot m r s, |component W j| := by
  rw [component,change,act_apply,Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun l => ∑ j : Word r × Word s, |component W (l,j)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i.1))
      (by positivity : 0 ≤ (2:ℝ)^r * 2^s))
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun I _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [abs_mul,abs_mul,Finset.abs_prod,Finset.abs_prod]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    (abs_nonneg _)
  · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod (s := Finset.univ)
        (fun k _ => abs_nonneg (B (i.2.1 k) (I k))) (fun k _ => hb _ _)
  · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod (s := Finset.univ)
        (fun k _ => abs_nonneg (A (J k) (i.2.2 k))) (fun k _ => ha _ _)

private theorem component_le (G : Mat 3) (W : Array m r s) (i : Slot m r s) :
    |component (ortho G W) i| ≤ length G W := by
  apply le_of_sq_le_sq _ (length_nonneg ..)
  rw [sq_abs,length_sq]
  exact Finset.single_le_sum (f := fun j => component (ortho G W) j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem total (G : Mat 3) (W : Array m r s) :
    (∑ j, |component (ortho G W) j|) ≤
      (Fintype.card (Slot m r s)+1 : ℝ) * length G W := by
  refine (Finset.sum_le_sum (fun i _ => component_le G W i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (length_nonneg ..)

private theorem length_le (G : Mat 3) (W : Array m r s) :
    length G W ≤ ∑ j, |component (ortho G W) j| := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [length_sq]
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun j => |component (ortho G W) j|) (fun i _ => abs_nonneg _)

variable (h : GraphMeasures.Data b g f dt)
include h

theorem frame_bounds (x : Ambient) :
    (∀ i j, |invRoot (g x) i j| ≤ 2) ∧ (∀ i j, |(invRoot (g x))⁻¹ i j| ≤ 2) := by
  have hh (A : Mat 3) (i j : Fin 3) : euclideanOperator A (axis j) i = A i j := by
    simp [euclideanOperator_apply,axis]
  constructor
  · intro i j
    rw [← hh (invRoot (g x)) i j]
    refine (PiLp.norm_apply_le (euclideanOperator (invRoot (g x)) (axis j)) i).trans ?_
    have he := (h.bounds x (frame (g x) j)).1
    rw [frame,frame_pairing (h.definite _),real_inner_self_eq_norm_sq,Sobolev.norm_axis] at he
    exact le_of_sq_le_sq (by linarith) (by norm_num)
  · intro i j
    rw [← hh (invRoot (g x))⁻¹ i j]
    refine (PiLp.norm_apply_le (euclideanOperator (invRoot (g x))⁻¹ (axis j)) i).trans ?_
    let v := euclideanOperator (invRoot (g x))⁻¹ (axis j)
    have hv := frame_pairing (h.definite x) v v
    unfold v at hv
    rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (invRoot_pos (h.definite x)).det_pos.ne'),
      euclideanOperator_one,real_inner_self_eq_norm_sq] at hv
    have hu := (h.bounds x (axis j)).2
    rw [Sobolev.norm_axis] at hu
    exact le_of_sq_le_sq (by linarith) (by norm_num)

theorem upper (x : Ambient) (W : Array m r s) (i : Slot m r s) :
    |component W i| ≤ comparison m r s * length (g x) W := by
  obtain ⟨hl,hr⟩ := frame_bounds h x
  have he : change (invRoot (g x)) (invRoot (g x))⁻¹ (ortho (g x) W) = W := by
    funext l
    rw [ortho,change,change,act_comp,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (invRoot_pos (h.definite x)).det_pos.ne'),
      Curvature.Tensor.act_one]
  have hi := change_bound hr hl (ortho (g x) W) i
  rw [he] at hi
  rw [comparison,mul_comm (_ + 1 : ℝ),mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left (total _ _) (by positivity))

theorem lower (x : Ambient) (W : Array m r s) :
    length (g x) W ≤ comparison m r s * ∑ i, |component W i| := by
  obtain ⟨hl,hr⟩ := frame_bounds h x
  refine (length_le _ _).trans ((Finset.sum_le_sum (fun i _ => change_bound hl hr W i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,comparison,mul_assoc (_ + 1 : ℝ)]
  refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)) ?_
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end Curvature.Initial.FirstOrder.Tensor
