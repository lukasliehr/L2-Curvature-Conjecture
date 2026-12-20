import Curvature.Harmonic.Flat.Extension.Step

/-!
# Lifting finite chains to the Euclidean development

For `sc:harmonic:flat-development` the starting lift is arbitrary.
Every prefix stays in the same compact ball about the distinguished
point, so one step bound suffices. The resulting ball surjectivity
also gives the reverse distance bound once the lift is unique.
-/

open Filter Metric Set Finset
noncomputable section

namespace Curvature.Harmonic.Flat

variable {Y : Type*} [MetricSpace Y] {p : Y} {Φ : X → Y}

theorem Local.ball_surj (hΦ : Local Φ univ) (hc : Charts Y)
    (hk : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall p R)) (ht : Chains Y)
    (u : X) {R : ℝ} (hR : 0 < R) : SurjOn Φ (ball u R) (ball (Φ u) R) := by
  let D := dist (Φ u) p + R
  have hD : 0 < D := add_pos_of_nonneg_of_pos dist_nonneg hR
  obtain ⟨h,hh,hl⟩ := hΦ.uniform hc (hk D hD)
  intro y hy
  obtain ⟨n,z,h₀,hn,hs,hb⟩ := ht (Φ u) R hR y hy h hh
  let L (k : ℕ) := ∑ i ∈ range k, dist (z i) (z (i+1))
  have hL (k : ℕ) (hm : k ≤ n) : L k < R :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (range_mono hm)
      (fun _ _ _ => dist_nonneg)) hb
  have hm (k : ℕ) (hkn : k ≤ n) : z k ∈ Metric.closedBall p D := by
    have hz : dist (z k) (Φ u) ≤ L k := by
      rw [dist_comm,← h₀]
      exact dist_le_range_sum_dist z k
    exact mem_closedBall.mpr ((dist_triangle (z k) (Φ u) p).trans
      ((add_le_add ((hz.trans_lt (hL k hkn)).le) le_rfl).trans_eq (add_comm _ _)))
  have lift (k : ℕ) (hkn : k ≤ n) : ∃ v, Φ v = z k ∧ dist v u ≤ L k := by
    induction k with
    | zero => exact ⟨u,h₀.symm,by simp [L]⟩
    | succ k ih =>
      have hkn' := Nat.le_of_succ_le hkn
      obtain ⟨v,hv,hd⟩ := ih hkn'
      obtain ⟨hi,hj⟩ := hl v (hv.symm ▸ hm k hkn')
      have hy : z (k+1) ∈ ball (Φ v) h := by
        rw [mem_ball, hv, dist_comm]
        exact hs k hkn
      obtain ⟨w,hw,he⟩ := hj hy
      have hwv : dist w v = dist (z k) (z (k+1)) := by
        rw [dist_comm,← hi v (mem_ball_self hh) w hw,hv,he]
      refine ⟨w,he,(dist_triangle w v u).trans ?_⟩
      rw [hwv,add_comm]
      unfold L
      rw [sum_range_succ]
      exact add_le_add hd le_rfl
  obtain ⟨v,hv,hd⟩ := lift n le_rfl
  exact ⟨v,mem_ball.mpr (hd.trans_lt hb),hv.trans hn⟩

theorem Local.isometry_of_injective (hΦ : Local Φ univ) (hc : Charts Y)
    (hk : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall p R)) (ht : Chains Y)
    (hi : Function.Injective Φ) : Isometry Φ := by
  apply Isometry.of_dist_eq
  intro u v
  refine le_antisymm (hΦ.dist_le convex_univ (mem_univ _) (mem_univ _))
    (le_of_forall_gt fun R hR => ?_)
  obtain ⟨w,hw,he⟩ := hΦ.ball_surj hc hk ht v (dist_nonneg.trans_lt hR)
    (show Φ u ∈ ball (Φ v) R from hR)
  exact (hi he) ▸ mem_ball.mp hw

end Curvature.Harmonic.Flat
