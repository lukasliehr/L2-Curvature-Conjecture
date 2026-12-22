import Curvature.Exterior.GraphJets.Integrability

/-!
# Nested graph-lapse balls and the source estimate

For `st:fd094-1:graph-lapse` the starting radius is one quarter.
Every finite step leaves an open neighbourhood of the ball of
radius one eighth, with the same sixth-norm estimate on each ball.
-/

open MeasureTheory Metric Set
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Interior (Space O μ)

def radius (q : ℕ) := 1/8 + ((2:ℝ)⁻¹)^q / 8

@[simp] theorem radius_zero : radius 0 = 1/4 := by norm_num [radius]

theorem eighth_lt_radius (q : ℕ) : 1/8 < radius q :=
  lt_add_of_pos_right _ (by positivity)

theorem radius_pos (q : ℕ) : 0 < radius q :=
  lt_trans (by norm_num) (eighth_lt_radius q)

theorem radius_strictAnti : StrictAnti radius := by
  intro q k h
  have hr := GraphJets.radius_strictAnti h
  unfold GraphJets.radius at hr
  unfold radius
  linarith only [hr]

theorem radius_succ_lt (q : ℕ) : radius (q+1) < radius q :=
  radius_strictAnti (Nat.lt_succ_self q)

theorem radius_le (q : ℕ) : radius q ≤ 1/4 :=
  (radius_strictAnti.antitone (Nat.zero_le q)).trans_eq radius_zero

theorem radius_le_one (q : ℕ) : radius q ≤ 1 :=
  (radius_le q).trans (by norm_num)

theorem outer_subset (q : ℕ) : O (radius q) ⊆ O (1/4) :=
  ball_subset_ball (radius_le q)

theorem nested {q k : ℕ} (h : q ≤ k) : O (radius k) ⊆ O (radius q) :=
  ball_subset_ball (radius_strictAnti.antitone h)

theorem eighth_subset (q : ℕ) : O (1/8) ⊆ O (radius q) :=
  ball_subset_ball (eighth_lt_radius q).le

/-- The undifferentiated contribution has size `δ` uniformly on the ball,
and the remaining term has one sixth-integrable factor. -/
theorem integrability {E : Type*} [NormedAddCommGroup E] {w : Space → E}
    {v : Space → ℝ} {r D K δ : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hc : ContinuousOn v (O r)) (hw : MemLp w 6 (μ r))
    (hk : (eLpNorm w 6 (μ r)).toReal ≤ K*δ)
    (hv : ∀ z ∈ O r, ‖v z‖ ≤ D*(δ+‖w z‖)) :
    MemLp v 6 (μ r) ∧ (eLpNorm v 6 (μ r)).toReal ≤ D*(8+K)*δ := by
  obtain ⟨hm,he⟩ := GraphJets.affine_bound hr (mul_nonneg hD hδ) hD hc hw.norm
    (fun z hz => (hv z hz).trans_eq (mul_add _ _ _))
  rw [eLpNorm_norm] at he
  exact ⟨hm,he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hk hD)).trans_eq (by ring))⟩

end Curvature.Exterior.GraphLapse
