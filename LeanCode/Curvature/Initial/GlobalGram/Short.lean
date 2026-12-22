import Curvature.Initial.GlobalGram.Support
import Curvature.Initial.GlobalGram.Long

/-!
# Adjacent shells and the grouped short range

For `st:scalar-assembly:global-Gram-thm`, use polarization only
on the common tested subspace. Apply the separated ball test once
per row to obtain the square root of the overlap multiplicity,
including the first group consisting of the unit ball alone.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram
open FIO (Scalar)
open ScalarAssembly (BallSupport)
open Bounds (D)

abbrev Map := D →ₗ[ℂ] Scalar

def entry (T : Map) (f : Scalar) (j k : ℕ) :=
  ⟪T (piece f k),T (piece f j)⟫_ℂ

def cross (T : Map) (f : Scalar) (j k : ℕ) := 2 * (entry T f j k).re

def near (I : Finset ℕ) (J j : ℕ) := window I 1 (min 1 (6*J)) j

def short (J : ℕ) : ℝ := 1 + 2 * (min 1 (6*J) : ℕ) + 2 * √((6*J-1 : ℕ) : ℝ)

def error (J : ℕ) (ρ R : ℝ) := short J * ρ + 24 * R * ((2:ℝ)^J)⁻¹

def coarse (J : ℕ) (ρ R : ℝ) := (12 * (J:ℝ) + 1) * ρ + 24 * R * ((2:ℝ)^J)⁻¹

structure Comparison (T : Map) (J : ℕ) (z ρ R : ℝ) : Prop where
  z_nonneg : 0 ≤ z
  ρ_nonneg : 0 ≤ ρ
  R_nonneg : 0 ≤ R
  tested : ∀ v, Tested v → |‖T v‖^2 - z * ‖v.val‖^2| ≤ ρ * ‖v.val‖^2
  separated : 1 ≤ J → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {v w : D}, Upper v Λ → BallSupport w (Λ/2) →
    ‖⟪T w,T v⟫_ℂ‖ ≤ ρ * ‖v.val‖ * ‖w.val‖
  long : ∀ f : Scalar, ∀ j k l : ℕ, 6*l < j-k →
    ‖entry T f j k‖ ≤ R * ((2:ℝ)^l)⁻¹ * ‖(piece f j).val‖ * ‖(piece f k).val‖

namespace Comparison
variable {T : Map} {J : ℕ} {z ρ R : ℝ} (H : Comparison T J z ρ R)
include H

theorem adjacent (f : Scalar) (k : ℕ) :
    |cross T f (k+1) k| ≤ ρ * (‖(piece f k).val‖^2 + ‖(piece f (k+1)).val‖^2) := by
  obtain ⟨hp,hm⟩ := adjacent_tested f k
  have ha := abs_le.mp (H.tested _ hp)
  have hb := abs_le.mp (H.tested _ hm)
  have he := orthogonal f (show k ≠ k+1 by omega)
  simp only [map_add,map_sub,Submodule.coe_add,Submodule.coe_sub,@norm_add_sq ℂ,
    @norm_sub_sq ℂ,he,RCLike.zero_re,mul_zero,add_zero,sub_zero] at ha hb
  change |2 * RCLike.re ⟪T (piece f k),T (piece f (k+1))⟫_ℂ| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem near_sum (f : Scalar) (I : Finset ℕ) :
    |∑ j ∈ I, ∑ k ∈ near I J j, cross T f j k| ≤
      2 * (min 1 (6*J) : ℕ) * ρ * ∑ j ∈ I, ‖(piece f j).val‖^2 := by
  have hr := H.ρ_nonneg
  let x := fun j => ‖(piece f j).val‖
  calc
    _ ≤ ρ * ∑ j ∈ I, ∑ k ∈ near I J j, (x j ^ 2 + x k ^ 2) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k hk => ?_)
      have hv := (mem_window.mp hk).2
      have he : j = k+1 := by omega
      rw [he,add_comm (x (k+1)^2)]
      exact H.adjacent f k
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (both_squares I 1 (min 1 (6*J)) x) hr).trans_eq ?_
      rw [Nat.add_sub_cancel]
      unfold x
      ring

theorem group_bound (f : Scalar) (I : Finset ℕ) (j : ℕ) :
    |∑ k ∈ group I J j, cross T f j k| ≤
      2 * ρ * (‖(piece f j).val‖ * ‖(part f (group I J j)).val‖) := by
  have hg : ‖⟪T (part f (group I J j)),T (piece f j)⟫_ℂ‖ ≤
      ρ * ‖(piece f j).val‖ * ‖(part f (group I J j)).val‖ := by
    by_cases h : 1 ≤ J ∧ 1 ≤ j
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      exact H.separated h.1 (one_le_pow₀ (by norm_num)) (upper_piece f k) (lower_group f I J k)
    have he : group I J j = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk => ?_
      have hv := (mem_window.mp hk).2
      omega
    simp [he,part]
  have he : (∑ k ∈ group I J j, cross T f j k) =
      2 * (⟪T (part f (group I J j)),T (piece f j)⟫_ℂ).re := by
    simp only [part,map_sum,sum_inner,Complex.re_sum,Finset.mul_sum,cross,entry]
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hg)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem group_sum (f : Scalar) (I : Finset ℕ) :
    |∑ j ∈ I, ∑ k ∈ group I J j, cross T f j k| ≤
      2 * √((6*J-1 : ℕ) : ℝ) * ρ * ∑ j ∈ I, ‖(piece f j).val‖^2 := by
  let x := fun j => ‖(piece f j).val‖
  let y := fun j => ‖(part f (group I J j)).val‖
  let S := ∑ j ∈ I, x j ^ 2
  let m := ((6*J-1 : ℕ) : ℝ)
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hy : ∑ j ∈ I, y j ^ 2 ≤ m * S := by
    simp only [y,norm_part_sq,group]
    simpa only [show 6*J+1-2 = 6*J-1 by omega] using (column_squares I 2 (6*J) x)
  have he : ∑ j ∈ I, x j * y j ≤ √m * S := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt I x y).trans ?_
    change √S * _ ≤ _
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg S)).trans_eq ?_
    rw [Real.sqrt_mul hm,mul_left_comm,Real.mul_self_sqrt hs]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun j _ => H.group_bound f I j)).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) H.ρ_nonneg)).trans_eq
    (by change 2*ρ*(√m*S) = 2*√m*ρ*S; ring)

end Comparison
end Curvature.Initial.GlobalGram
