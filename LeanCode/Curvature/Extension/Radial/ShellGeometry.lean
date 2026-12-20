import Curvature.Extension.Classical.Weight
import Curvature.Extension.Radial.ShellSum

/-!
# A disjoint family of half-open shells

`sc:ce-radial:first-order`. The zero shell is the open ball of radius
two. Each dyadic boundary is assigned to its outer shell.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Radial

open Curvature.Extension.Classical (p)

theorem shellScale_one_le (i : ℕ) : 1 ≤ shellScale i :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem shellScale_pos (i : ℕ) : 0 < shellScale i := zero_lt_one.trans_le (shellScale_one_le i)

@[simp] theorem shellScale_zero : shellScale 0 = 1 := pow_zero _

theorem shellScale_succ (i : ℕ) : shellScale (i+1) = 2 * shellScale i := by
  rw [shellScale, shellScale, pow_succ, mul_comm]

theorem shellScale_mono : Monotone shellScale := fun _ _ h =>
  pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

def shell (i : ℕ) : Set X :=
  {x | (i = 0 ∨ shellScale i ≤ ‖x‖) ∧ ‖x‖ < 2 * shellScale i}

theorem measurableSet_shell (i : ℕ) : MeasurableSet (shell i) := by
  exact ((MeasurableSet.const _).union (measurableSet_le measurable_const measurable_norm)).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem shell_lower {i : ℕ} (hi : i ≠ 0) {x : X} (hx : x ∈ shell i) : shellScale i ≤ ‖x‖ :=
  hx.1.resolve_left hi

theorem shell_upper {i : ℕ} {x : X} (hx : x ∈ shell i) : ‖x‖ < 2 * shellScale i := hx.2

theorem shell_subset (i : ℕ) : shell i ⊆ ball (0 : X) (2 * shellScale i) := by
  intro x hx
  simpa only [mem_ball, dist_zero_right] using shell_upper hx

theorem shell_p {i : ℕ} {x : X} (hx : x ∈ shell i) : shellScale i ≤ p x ∧ p x ≤ 3 * shellScale i := by
  unfold p
  constructor
  · rcases hx.1 with h | h
    · simp [h]
    · linarith
  · linarith [shell_upper hx, shellScale_one_le i]

theorem shell_disjoint : Pairwise (Function.onFun Disjoint shell) := by
  have he {i j : ℕ} (h : i < j) : Disjoint (shell i) (shell j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have ht := shellScale_mono h
    rw [shellScale_succ] at ht
    exact (shell_upper hx).not_ge (ht.trans (shell_lower (by omega) hy))
  intro i j h
  rcases h.lt_or_gt with h | h
  · exact he h
  · exact (he h).symm

theorem shell_cover : (⋃ i, shell i) = Set.univ := by
  classical
  refine eq_univ_of_forall fun x => ?_
  have h : ∃ i, ‖x‖ < 2 * shellScale i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
    exact ⟨i, hi.trans (lt_mul_of_one_lt_left (shellScale_pos i) (by norm_num))⟩
  refine mem_iUnion.mpr ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases he : Nat.find h with
  | zero => exact Or.inl rfl
  | succ i =>
    right
    rw [shellScale_succ]
    exact le_of_not_gt (Nat.find_min h (show i < Nat.find h by omega))

def piece (f : X → ℂ) (i : ℕ) := (shell i).indicator f

def pieceSize (f : X → ℂ) (i : ℕ) :=
  (eLpNorm (fun x => p x • f x) 2 (volume.restrict (shell i))).toReal

theorem pieceSize_nonneg (f : X → ℂ) (i : ℕ) : 0 ≤ pieceSize f i := ENNReal.toReal_nonneg

end Curvature.Extension.Radial
