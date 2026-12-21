import Curvature.Parabolic.Continuation.Parameters

/-!
# The half-step restart grid

For `st:fd023-1:restart-windows` retain precisely the left
endpoints strictly before the final time. Even if the final
time lies on the grid, a whole half-step remains available.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows

def left (a T : ℝ) (i : ℕ) := a + (i:ℝ)*T/2

@[simp] theorem left_zero (a T : ℝ) : left a T 0 = a := by simp [left]

theorem left_succ (a T : ℝ) (i : ℕ) : left a T (i+1) = left a T i + T/2 := by
  unfold left
  push_cast
  ring

theorem left_two (a T : ℝ) (i : ℕ) : left a T (i+2) = left a T i + T := by
  rw [left_succ,left_succ]
  ring

variable {a b T : ℝ} {i j n : ℕ}

theorem left_strict (a : ℝ) (ht : 0 < T) : StrictMono (left a T) :=
  strictMono_nat_of_lt_succ fun i => by rw [left_succ]; linarith

theorem le_left (a : ℝ) (ht : 0 < T) (i : ℕ) : a ≤ left a T i := by
  simpa only [left_zero] using (left_strict a ht).monotone (Nat.zero_le i)

structure Last (a b T : ℝ) (n : ℕ) : Prop where
  positive : 0 < T
  before : left a T n < b
  after : b ≤ left a T (n+1)

theorem exists_last (hab : a < b) (ht : 0 < T) : ∃ n, Last a b T n := by
  have he : ∃ i : ℕ, b ≤ left a T i := by
    obtain ⟨i,hi⟩ := exists_nat_gt (2*(b-a)/T)
    exact ⟨i,by unfold left; linarith [(div_lt_iff₀ ht).mp hi]⟩
  have hn := Nat.find_spec he
  cases h : Nat.find he with
  | zero => rw [h,left_zero] at hn; exact (hab.not_ge hn).elim
  | succ n =>
    refine ⟨n,ht,lt_of_not_ge (Nat.find_min he (show n < Nat.find he by omega)),?_⟩
    rwa [h] at hn

namespace Last
variable (h : Last a b T n)
include h

theorem indices : i ≤ n ↔ left a T i < b := by
  constructor
  · exact fun hi => ((left_strict a h.positive).monotone hi).trans_lt h.before
  · exact fun hi => Nat.lt_succ_iff.mp ((left_strict a h.positive).lt_iff_lt.mp
      (hi.trans_le h.after))

theorem inside (hi : i ≤ n) : left a T i ∈ Icc a b :=
  ⟨le_left _ h.positive _,(h.indices.mp hi).le⟩

theorem margin : b + T/2 ≤ left a T n + T := by
  have he := h.after
  rw [left_succ] at he
  linarith

theorem overlap (i : ℕ) :
    Icc (left a T i) (left a T i + T) ∩ Icc (left a T (i+1)) (left a T (i+1) + T) =
      Icc (left a T (i+1)) (left a T (i+1) + T/2) := by
  have ht := h.positive
  rw [left_succ]
  ext s
  simp only [mem_inter_iff,mem_Icc]
  constructor
  · rintro ⟨⟨_,hs⟩,h₁,_⟩
    exact ⟨h₁,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨by linarith,by linarith⟩,h₁,by linarith⟩

theorem cover {s : ℝ} (hs : s ∈ Icc a b) :
    ∃ i ≤ n, s ∈ Icc (left a T i) (left a T i + T/2) ∧ (s = a ∨ left a T i < s) := by
  rcases hs.1.eq_or_lt with he|ha
  · subst s
    exact ⟨0,Nat.zero_le _,by rw [left_zero]; exact ⟨le_rfl,le_add_of_nonneg_right
      (half_pos h.positive).le⟩,Or.inl rfl⟩
  obtain ⟨i,hi⟩ := exists_last ha h.positive
  have hi' := hi.after
  rw [left_succ] at hi'
  exact ⟨i,h.indices.mpr (hi.before.trans_le hs.2),⟨hi.before.le,hi'⟩,.inr hi.before⟩

end Last
end Curvature.Parabolic.Continuation.Windows
