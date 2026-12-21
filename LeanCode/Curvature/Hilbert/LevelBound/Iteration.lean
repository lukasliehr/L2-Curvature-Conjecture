import Curvature.Hilbert.Integrability

/-!
# Decay of the strict levels

The recurrence in Lemma 6.24 controls the limiting level, including
the two cases in which its geometric increment vanishes.
-/

open Filter
open scoped Topology
noncomputable section

namespace Curvature.Hilbert.LevelBound

theorem decay {H : ℝ → ℝ} {D A b : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hb : 0 < b)
    (hn : ∀ t, 0 ≤ H t) (hm : ∀ t l, 0 < t → t ≤ l → H l ≤ H t)
    (hi : ∀ t, 0 < t → t * H t ≤ D)
    (hs : ∀ t l, 0 < t → t < l → (l-t)*H l ≤ A*(H t)^2) :
    H (b + 4*A*D/b) ≤ 0 := by
  rcases hD.eq_or_lt with hD|hD
  · subst D
    simpa [hb] using (le_of_mul_le_mul_left ((hi b hb).trans_eq (mul_zero b).symm) hb)
  rcases hA.eq_or_lt with hA|hA
  · subst A
    have hh := hs (b/2) b (by positivity) (by linarith)
    simp only [zero_mul] at hh
    simp only [mul_zero,zero_mul,zero_div,add_zero]
    exact le_of_mul_le_mul_left (hh.trans_eq (mul_zero _).symm) (by linarith)
  let d := D / b
  let r : ℝ := 1/2
  let a (j : ℕ) := b + 4*A*d*(1-r^j)
  have hd : 0 < d := div_pos hD hb
  have hr : r ∈ Set.Ioo (0:ℝ) 1 := by unfold r; constructor <;> norm_num
  have ha (j) : 0 < a j :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)))
  have he (j) : a (j+1) - a j = 2*A*d*r^j := by
    unfold a r
    rw [pow_succ]
    ring
  have he' (j : ℕ) : 0 < 2*A*d*r^j := by have := hr.1; positivity
  have h (j : ℕ) : H (a j) ≤ d * r^j := by
    induction j with
    | zero =>
      simp only [a,pow_zero,sub_self,mul_zero,add_zero,mul_one]
      exact (le_div_iff₀' hb).mpr (hi b hb)
    | succ j ih =>
      have hlt : a j < a (j+1) := sub_pos.mp ((he j).symm ▸ he' j)
      have hh := hs _ _ (ha j) hlt
      rw [he] at hh
      refine le_of_mul_le_mul_left (hh.trans ?_) (he' j)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _) ih 2) hA.le).trans_eq ?_
      unfold r
      rw [pow_succ]
      ring
  have ht : Tendsto (fun j : ℕ => d*r^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul d
  refine ge_of_tendsto' ht fun j => (hm _ _ (ha j) ?_).trans (h j)
  have hh : 4*A*D/b = 4*A*d := by unfold d; ring
  rw [hh]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (pow_nonneg hr.1.le _)))

theorem optimize {v A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h : ∀ b : ℝ, 0 < b → v ≤ b + 4*A*D/b) :
    v ≤ 4 * Real.sqrt (A*D) := by
  rcases (mul_nonneg hA hD).eq_or_lt with he|he
  · rw [← he,Real.sqrt_zero,mul_zero]
    by_contra! hpos
    have hh := h (v/2) (by positivity)
    rw [mul_assoc,← he,mul_zero,zero_div,add_zero] at hh
    linarith
  have hp := Real.sqrt_pos.mpr he
  refine (h (2*Real.sqrt (A*D)) (by positivity)).trans_eq ?_
  rw [← eq_sub_iff_add_eq',div_eq_iff (by positivity)]
  nlinarith [Real.sq_sqrt he.le]

end Curvature.Hilbert.LevelBound
