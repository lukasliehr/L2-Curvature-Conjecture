import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Widths of the two kinds of face cutoffs

Definition 19.32 and Lemma 19.30. The faces in S use the square
of the common width. The quotient tends to zero when a face in S
is tested against one outside S.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Bel.Cuts

def δ (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)

theorem δ_pos (m : ℕ) : 0 < δ m := by unfold δ; positivity

theorem δ_lt_one (m : ℕ) : δ m < 1 := by
  rw [δ,div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem δ_zero : Tendsto δ atTop (𝓝 0) := by
  unfold δ
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    using he

variable {ι : Type*} (S : Set ι)

open Classical in
def width (i : ι) (m : ℕ) : ℝ := if i ∈ S then δ m ^ 2 else δ m

variable {S} {i j : ι}

theorem width_mem (hi : i ∈ S) (m : ℕ) : width S i m = δ m ^ 2 := if_pos hi

theorem width_out (hi : i ∉ S) (m : ℕ) : width S i m = δ m := if_neg hi

theorem width_pos (S : Set ι) (i : ι) (m : ℕ) : 0 < width S i m := by
  by_cases hi : i ∈ S
  · rw [width_mem hi]; exact sq_pos_of_pos (δ_pos _)
  · rw [width_out hi]; exact δ_pos _

theorem width_le (S : Set ι) (i : ι) (m : ℕ) : width S i m ≤ δ m := by
  by_cases hi : i ∈ S
  · rw [width_mem hi,sq]
    exact mul_le_of_le_one_right (δ_pos m).le (δ_lt_one _).le
  · exact (width_out hi _).le

theorem width_zero (S : Set ι) (i : ι) : Tendsto (width S i) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds δ_zero
    (fun m => (width_pos S i m).le) (width_le S i)

theorem width_ratio (hi : i ∈ S) (hj : j ∉ S) (m : ℕ) :
    width S i m / width S j m = δ m := by
  rw [width_mem hi,width_out hj,sq,mul_div_cancel_right₀ _ (δ_pos m).ne']

end Curvature.Bel.Cuts
