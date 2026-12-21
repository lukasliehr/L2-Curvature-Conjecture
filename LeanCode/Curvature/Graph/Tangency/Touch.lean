import Curvature.Graph.Tangency.Barrier

/-!
# A ball of positivity and a local minimum of the perturbed function

The nearest zero may be on the outer sphere. Outside that sphere the
exponential is no larger than its boundary value, so the minimum on
the closed ball is still a local minimum in the full ambient space.

See `sc:graph:tangency`.
-/

open Filter Set Metric
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Graph.Tangency

variable {w : X → ℝ} {O : Set X} {z y : X} {ρ a : ℝ}

def shell (z : X) (ρ : ℝ) : Set X := closedBall z ρ \ ball z (ρ/2)

theorem shell_compact (z : X) (ρ : ℝ) : IsCompact (shell z ρ) :=
  (isCompact_closedBall _ _).diff isOpen_ball

theorem positive_ball (ho : IsOpen O) (hz : 0 ∈ O) (hw : ContinuousOn w O)
    (h₀ : w 0 = 0) (hn : ∀ x ∈ O, 0 ≤ w x)
    (hne : ¬ ∀ᶠ x in 𝓝 (0:X), w x = 0) :
    ∃ (z y : X) (ρ : ℝ), 0 < ρ ∧ closedBall z ρ ⊆ O ∧
      (∀ x ∈ ball z ρ, 0 < w x) ∧ dist y z = ρ ∧ w y = 0 := by
  obtain ⟨r,hr,hsub⟩ := isOpen_iff.mp ho _ hz
  obtain ⟨z,hz',hnz⟩ : ∃ z ∈ ball (0:X) (r/4), w z ≠ 0 := by
    by_contra! h
    exact hne (eventually_of_mem (ball_mem_nhds _ (by positivity : 0 < r/4)) h)
  have hz'' : dist z 0 < r/4 := hz'
  let K := closedBall z (dist z 0)
  have hk : K ⊆ O := (closedBall_subset_ball' (by linarith : dist z 0 + dist z 0 < r)).trans hsub
  have hc : IsCompact K := isCompact_closedBall _ _
  let S := K ∩ w ⁻¹' ({0} : Set ℝ)
  have hs : IsCompact S := hc.of_isClosed_subset
    ((hw.mono hk).preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton) inter_subset_left
  have hs' : (0 : X) ∈ S := ⟨mem_closedBall.mpr (dist_comm _ _).le,h₀⟩
  obtain ⟨y,hy,hy'⟩ := hs.exists_isMinOn ⟨0,hs'⟩
    (continuous_id.dist (continuous_const (y := z))).continuousOn
  have hy₀ : w y = 0 := hy.2
  have hyz : y ≠ z := by rintro rfl; exact hnz hy₀
  have hb : closedBall z (dist y z) ⊆ K := closedBall_subset_closedBall (mem_closedBall.mp hy.1)
  refine ⟨z,y,dist y z,dist_pos.mpr hyz,hb.trans hk,?_,rfl,hy₀⟩
  intro x hx
  have hx' := hb (ball_subset_closedBall hx)
  apply (hn _ (hk hx')).lt_of_ne
  intro he
  exact (mem_ball.mp hx).not_ge (hy' (show x ∈ S from ⟨hx',he.symm⟩))

theorem touch (ho : IsOpen O) (hw : ContinuousOn w O) (hn : ∀ x ∈ O, 0 ≤ w x)
    (hr : 0 < ρ) (hs : closedBall z ρ ⊆ O) (hp : ∀ x ∈ ball z ρ, 0 < w x)
    (hy : dist y z = ρ) (hy₀ : w y = 0) (ha : 0 < a) :
    ∃ (ε : ℝ) (x : X), 0 < ε ∧ x ∈ shell z ρ ∧
      w x ≤ ε * barrier a z x ∧ IsLocalMin (w - ε • barrier a z) x := by
  have hsub : closedBall z (ρ/2) ⊆ ball z ρ := closedBall_subset_ball (by linarith)
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall z (ρ/2)).exists_isMinOn
    ⟨z,mem_closedBall_self (by positivity)⟩
    (hw.mono (hsub.trans (ball_subset_closedBall.trans hs)))
  let ε := w v
  have hε : 0 < ε := hp _ (hsub hv)
  let F := w - ε • barrier a z
  have hc : ContinuousOn F (closedBall z ρ) :=
    (hw.mono hs).sub (continuousOn_const.smul (barrier_smooth a z).continuous.continuousOn)
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall z ρ).exists_isMinOn
    ⟨z,mem_closedBall_self hr.le⟩ hc
  have hxy : F x ≤ F y := hmin (mem_closedBall.mpr hy.le)
  have hfx : F x < 0 := hxy.trans_lt (by
    change w y - ε * barrier a z y < 0
    rw [hy₀,zero_sub]
    exact neg_neg_of_pos (mul_pos hε (barrier_pos _ _ _)))
  refine ⟨ε,x,hε,⟨hx,?_⟩,sub_nonpos.mp hfx.le,?_⟩
  · intro h
    have hh : ε ≤ w x := hm (ball_subset_closedBall h)
    exact hfx.not_ge (sub_nonneg.mpr
      ((mul_le_of_le_one_right hε.le (barrier_le ha z x)).trans hh))
  · change ∀ᶠ u in 𝓝 x, F x ≤ F u
    filter_upwards [ho.mem_nhds (hs hx)] with u hu
    by_cases h : u ∈ closedBall z ρ
    · exact hmin h
    have hd : ‖y-z‖ ≤ ‖u-z‖ := by
      rw [← dist_eq_norm,← dist_eq_norm,hy]
      exact le_of_not_ge (mt mem_closedBall.mpr h)
    have he : barrier a z u ≤ barrier a z y := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (neg_nonpos.mpr ha.le))
    apply hxy.trans
    change w y - ε * barrier a z y ≤ w u - ε * barrier a z u
    rw [hy₀]
    exact sub_le_sub (hn _ hu) (mul_le_mul_of_nonneg_left he hε.le)

end Curvature.Graph.Tangency
