import Curvature.Bel.Frame.Array

/-!
# Alternating four-arrays

For Lemma 19.4 (`st:bel:frame`) and the cyclic test in Lemma 19.7
(`sc:bel:reconstruction`), three adjacent transpositions suffice.
-/

noncomputable section

namespace Curvature.WeylArray

variable {F : Components} (h : PairSkew F)
    (hm : ∀ a b c d, F a b c d = -F a c b d)

include h hm

theorem alternating_exchange (a b c d : Slot) : F a b c d = F c d a b := by
  rw [hm a b c d,h.reverse a c b d,hm c a d b,neg_neg]

private theorem repeated (a b d : Slot) : F a b a d = 0 := by
  rw [hm,h.first_diag,neg_zero]

private theorem spatial_zero (i j : Spatial) :
    F (left i) (right i) (left j) (right j) = 0 := by
  have hh : ∀ i j : Spatial, left i = left j ∨ left i = right j ∨ right i = left j := by
    decide
  rcases hh i j with he | he | he
  · rw [he,repeated h hm]
  · rw [h.second,he,repeated h hm,neg_zero]
  · rw [h.first,he,repeated h hm,neg_zero]

private theorem time_space (i j : Spatial) :
    F 0 i.succ (left j) (right j) = F 0 1 2 3 * delta i j := by
  have rot (a b c : Slot) : F 0 a b c = F 0 b c a := by
    rw [hm,h.second 0 b a c,neg_neg]
  by_cases e : i = j
  · subst j
    rw [delta,if_pos rfl,mul_one]
    fin_cases i
    · rfl
    · exact (rot 1 2 3).symm
    · exact rot 3 1 2
  rw [delta,if_neg e,mul_zero]
  have hh : ∀ i j : Spatial, i ≠ j → i.succ = left j ∨ i.succ = right j := by decide
  rcases hh i j e with he | he
  · rw [← he,h.first,repeated h hm,neg_zero]
  · rw [h.second,← he,h.first,repeated h hm,neg_zero,neg_zero]

theorem alternating_entries (a b c d : Slot) :
    F a b c d = F 0 1 2 3 * epsilon4 a b c d := by
  have he : F = F 0 1 2 3 • epsilon4 := by
    refine table_ext h ?_ ?_ ?_ ?_ ?_
    · exact ⟨fun i j k l => by
        simp only [Pi.smul_apply,epsilon4_skew.first i j,smul_neg],
        fun i j k l => by simp only [Pi.smul_apply,epsilon4_skew.second i j k l,smul_neg]⟩
    · intro i j
      simp only [Pi.smul_apply,smul_eq_mul,epsilon4_tt,mul_zero]
      exact repeated h hm _ _ _
    · intro i j
      simp only [Pi.smul_apply,smul_eq_mul,epsilon4_ts]
      exact time_space h hm _ _
    · intro i j
      simp only [Pi.smul_apply,smul_eq_mul,epsilon4_st]
      rw [alternating_exchange h hm,time_space h hm]
      simp [delta,eq_comm]
    · intro i j
      simp only [Pi.smul_apply,smul_eq_mul,epsilon4_ss,mul_zero]
      exact spatial_zero h hm _ _
  exact congrFun (congrFun (congrFun (congrFun he a) b) c) d

end Curvature.WeylArray
