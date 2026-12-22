import Curvature.Initial.GlobalGram.Short

/-!
# The finite dyadic Gram estimate

For `st:scalar-assembly:global-Gram-thm`, append one shell at a
time. Use the real part of each pairing only after grouping its
two orders. The one-order estimate retains absolute values for
the later infinite sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram
open FIO (Scalar)
open ScalarAssembly (finite_blocks)
open Bounds (D)

theorem short_positive {J : ℕ} (hJ : 1 ≤ J) :
    short J = 3 + 2 * √(6 * (J:ℝ) - 1) := by
  rw [short,min_eq_left (show 1 ≤ 6*J by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem short_le (J : ℕ) : short J ≤ 12 * (J:ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos J with h|h
  · simp [short,h]
  rw [short_positive h]
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast h
  have hh : √(6*(J:ℝ)-1) ≤ 6*(J:ℝ)-1 := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  linarith

theorem error_le (J : ℕ) (R : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : error J ρ R ≤ coarse J ρ R :=
  add_le_add (mul_le_mul_of_nonneg_right (short_le J) hρ) le_rfl

theorem gram_expansion (T : Map) (f : Scalar) (n : ℕ) :
    ‖T (part f (Finset.range n))‖^2 =
      (∑ j ∈ Finset.range n, ‖T (piece f j)‖^2) +
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range j, cross T f j k := by
  simp only [part,map_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,@norm_add_sq ℂ,ih,
      sum_inner]
    change _ + 2 * (∑ j ∈ Finset.range n, entry T f n j).re + _ = _
    rw [Complex.re_sum,Finset.mul_sum]
    simp only [cross]
    ring

private theorem split_lower (I : Finset ℕ) (J j : ℕ) (y : ℕ → ℝ)
    (hj : ∀ k, k < j → k ∈ I) :
    ∑ k ∈ Finset.range j, y k =
      (∑ k ∈ near I J j, y k) + (∑ k ∈ group I J j, y k) + ∑ k ∈ far I J j, y k := by
  have he : Finset.range j = I.filter (· < j) := by
    ext k
    rw [Finset.mem_range,Finset.mem_filter]
    exact ⟨fun h => ⟨hj k h,h⟩,And.right⟩
  rw [he]
  simp only [near,group,window,far,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | simp

theorem gram_defect (T : Map) (f : Scalar) (n J : ℕ) (z : ℝ) :
    let I := Finset.range n
    ‖T (part f I)‖^2 - z * ‖(part f I).val‖^2 =
      (∑ j ∈ I, (‖T (piece f j)‖^2 - z * ‖(piece f j).val‖^2)) +
      (∑ j ∈ I, ∑ k ∈ near I J j, cross T f j k) +
      (∑ j ∈ I, ∑ k ∈ group I J j, cross T f j k) +
      ∑ j ∈ I, ∑ k ∈ far I J j, cross T f j k := by
  dsimp only
  rw [gram_expansion,norm_part_sq,Finset.mul_sum,Finset.sum_sub_distrib]
  have he := Finset.sum_congr (s₁ := Finset.range n) rfl fun j hj =>
    split_lower (Finset.range n) J j (cross T f j) fun k hk =>
      Finset.mem_range.mpr (hk.trans (Finset.mem_range.mp hj))
  rw [he,Finset.sum_add_distrib,Finset.sum_add_distrib]
  abel

namespace Comparison
variable {T : Map} {J : ℕ} {z ρ R : ℝ} (H : Comparison T J z ρ R)
include H

theorem long_abs (f : Scalar) (I : Finset ℕ) :
    (∑ j ∈ I, ∑ k ∈ far I J j, ‖entry T f j k‖) ≤
      12 * R * ((2:ℝ)^J)⁻¹ * ∑ j ∈ I, ‖(piece f j).val‖^2 :=
  long_bound H.R_nonneg (fun _ _ => norm_nonneg _) (H.long f) I J

theorem long_sum (f : Scalar) (I : Finset ℕ) :
    |∑ j ∈ I, ∑ k ∈ far I J j, cross T f j k| ≤
      24 * R * ((2:ℝ)^J)⁻¹ * ∑ j ∈ I, ‖(piece f j).val‖^2 := by
  calc
    _ ≤ 2 * ∑ j ∈ I, ∑ k ∈ far I J j, ‖entry T f j k‖ := by
      simp only [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [cross,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (H.long_abs f I)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem diagonal_sum (f : Scalar) (I : Finset ℕ) :
    |∑ j ∈ I, (‖T (piece f j)‖^2 - z * ‖(piece f j).val‖^2)| ≤
      ρ * ∑ j ∈ I, ‖(piece f j).val‖^2 := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun j _ => H.tested _ (piece_tested f j))

theorem finite_gram (f : Scalar) (n : ℕ) :
    let v := part f (Finset.range n)
    |‖T v‖^2 - z * ‖v.val‖^2| ≤ error J ρ R * ‖v.val‖^2 := by
  dsimp only
  let I := Finset.range n
  rw [gram_defect T f n J z,norm_part_sq]
  have h := add_le_add (add_le_add (add_le_add (H.diagonal_sum f I) (H.near_sum f I))
    (H.group_sum f I)) (H.long_sum f I)
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
    ((add_le_add (add_le_add (abs_add_le ..) le_rfl) le_rfl).trans (h.trans_eq ?_)))
  unfold error short I
  ring

theorem core (f : D) : |‖T f‖^2 - z * ‖f.val‖^2| ≤ error J ρ R * ‖f.val‖^2 := by
  obtain ⟨n,hf,_⟩ := finite_blocks f
  have he : part f.val (Finset.range (n+1)) = f := by
    simp only [part,piece_block,hf]
  have hh := H.finite_gram f.val (n+1)
  dsimp only at hh
  rwa [he] at hh

end Comparison
end Curvature.Initial.GlobalGram
