import Curvature.Extension.Classical.Boundary.Orbit
import Curvature.Calculus.InterpolatedGraph

/-!
# Uniform higher derivatives of the translated selection

Proposition 42.9 (`st:classical-extension:smooth`). The zero seed case
is treated separately. For nonzero data the common scale is chosen from
the ratio of the two norms. The final bound is uniform before the data.
-/

open Filter Metric Set Curvature.Extension.Selection Curvature.Calculus
open Curvature.Hilbert.ImplicitBall (pair graph)
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Residual Low
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction}

private theorem zero_curve {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 < r) {u : E → G} (hu : u = 0)
    {f : Hilbert.ImplicitBall.Domain E G → V}
    (hf : ∀ t, pair t (0 : G) ∈ ball 0 r → f (pair t 0) = 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ graph u) 0‖ = 0 := by
  have he : f ∘ graph u =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : E) hr] with t ht
    rw [hu]
    exact hf t (by simpa only [mem_ball, dist_zero_right, Hilbert.ImplicitBall.pair_norm,
      norm_zero, add_zero] using ht)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero, norm_zero]
  · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]

private theorem seed_composition {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Estimates c K M) {f : Param → V} (hf : ContDiffOn ℝ ∞ f (admissible K M))
    (hf₀ : ∀ t, pair t (0 : P) ∈ admissible K M → f (pair t 0) = 0)
    (hb : BoundedJets f (admissible K M)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : Data, d.δ.toReal ≤ 1 →
      d.seedClass c ∈ closedBall 0 (threshold τ K M) → ∀ i : ℕ, i ≤ m →
      ‖iteratedFDeriv ℝ i (f ∘ graph (seedPath c d)) 0‖ ≤ B * (d.D m).toReal := by
  obtain ⟨C,hC,hc⟩ := seedPath_bound c m hm
  have ht := mul_pos (by norm_num : (0 : ℝ) < 2) h.sizes.threshold_pos
  obtain ⟨B,hB,hb'⟩ := @interpolated_graph X P V _ _ _ pairReal _ _ m f _ C hf hf₀ hb ht hm hC
  refine ⟨B,hB, fun d hd hp i hi => ?_⟩
  by_cases hz : d.δ = 0
  · have he := @zero_curve X P V _ _ _ pairReal _ _ _ ht _ (seedPath_eq_zero c hz) f hf₀ i
    exact he.le.trans (mul_nonneg hB ENNReal.toReal_nonneg)
  have he : graph (seedPath c d) 0 ∈ admissible K M := by
    rw [graph, seedPath_zero]
    exact h.sizes.shifted hp
  exact hb' _ (seedPath_smooth c d).contDiffAt he _ _
    (ENNReal.toReal_pos hz d.δ_finite.ne) hd
    (ENNReal.toReal_mono (d.D_finite m).ne (δ_le_D d m)) (hc d) i hi

theorem orbit_bounds (h : Estimates c K M) (b : Branch c K M s) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Data, d.δ.toReal ≤ 1 →
      d.seedClass c ∈ closedBall 0 (threshold τ K M) → ∀ i : ℕ, i ≤ m →
      ‖iteratedFDeriv ℝ i (correctionPath c d s) 0‖ ≤ C * (d.D m).toReal ∧
      ‖iteratedFDeriv ℝ i (joinedPath c d s) 0‖ ≤ C * (d.D m).toReal := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨CP,hp,hs⟩ := seed_bound c
    refine ⟨lowConstant K CP M, zero_le_one.trans (le_max_left _ _), fun d _ hd i hi => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hi
    have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top d.δ_finite.ne) (hs d)
    erw [← d.norm_seedClass c, ENNReal.toReal_ofReal (norm_nonneg (d.seedClass c)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at hc
    have hl := low_bound h b hd hc
    have e₁ := @norm_iteratedFDeriv_zero ℝ _ X _ _ Correction _ correctionReal
      (correctionPath c d s) 0
    have e₂ := @norm_iteratedFDeriv_zero ℝ _ X _ _ P _ pairReal (joinedPath c d s) 0
    rw [correctionPath_zero] at e₁
    rw [joinedPath_zero] at e₂
    exact ⟨e₁.le.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hl),
      e₂.le.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hl)⟩
  obtain ⟨hj,bj⟩ := b.joined_regular h.sizes h.joined
  obtain ⟨A,hA,h₁⟩ := seed_composition h b.smooth (fun _ hp => b.empty_seed hp) b.bounded m hm
  obtain ⟨B,hB,h₂⟩ := seed_composition h hj (fun _ hp => b.empty_joined h.joined hp) bj m hm
  refine ⟨max A B, hA.trans (le_max_left _ _), fun d hd hp i hi => ?_⟩
  exact ⟨(h₁ d hd hp i hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg),
    (h₂ d hd hp i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)⟩

end Curvature.Extension.Classical.Boundary
