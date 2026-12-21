import Curvature.Weighted.Elliptic.Critical.Compact.Geometry

/-!
# Exact widths of the fixed compact pairs

In Lemma 16.38 (`st:fd016-2:central`) no metric coefficient or
potential is used to measure a chart buffer. The shortest gaps are
attained on radial segments in the Euclidean coordinates.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.CoreAtlas

private def ray (r : ℝ) : X := r • Sobolev.axis (0 : Fin 3)

private theorem norm_ray {r : ℝ} (hr : 0 ≤ r) : ‖ray r‖ = r := by
  simp [ray,norm_smul,Real.norm_of_nonneg hr,Sobolev.axis]

private theorem dist_ray (r t : ℝ) : dist (ray r) (ray t) = |r-t| := by
  rw [dist_eq_norm,ray,ray,← sub_smul,norm_smul,Real.norm_eq_abs]
  simp [Sobolev.axis]

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (A : CoreAtlas M) {R : ℝ}

theorem core_separation (R : ℝ) (i : Fin A.nc) :
    Einstein.separation (A.compactK R (.inr i)) (A.compactO R (.inr i) : Set X)ᶜ = 1 := by
  change Einstein.separation (Metric.closedBall (0:X) 2) (Metric.ball 0 3)ᶜ = 1
  have hx : ray 2 ∈ Metric.closedBall (0:X) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_ray (by norm_num)]
  have hy : ray 3 ∈ (Metric.ball (0:X) 3)ᶜ := by
    rw [mem_compl_iff,Metric.mem_ball,dist_zero_right,norm_ray (by norm_num)]
    simp
  refine le_antisymm ((Einstein.separation_le_dist hx hy).trans_eq ?_)
    ((Einstein.le_separation_iff ⟨_,hx⟩ ⟨_,hy⟩).mpr ?_)
  · rw [dist_ray]; norm_num
  intro x h y k
  rw [Metric.mem_closedBall,dist_zero_right] at h
  rw [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] at k
  rw [dist_comm,dist_eq_norm]
  exact le_trans (by linarith : 1 ≤ ‖y‖ - ‖x‖) (norm_sub_norm_le ..)

theorem end_separation (hR : A.R₀ ≤ R) (i : Fin A.ne) :
    Einstein.separation (A.compactK R (.inl i)) (A.compactO R (.inl i) : Set X)ᶜ =
      min (A.innerRadius i - A.R₀) (2*R) := by
  let K := A.compactK R (.inl i)
  let F := (A.compactO R (.inl i) : Set X)ᶜ
  obtain ⟨ha,hb⟩ := A.innerRadius_mem i
  have h₀ := A.radius_pos
  have hk (r : ℝ) (hr : A.innerRadius i ≤ r) (hr' : r ≤ 2*R) : ray r ∈ K := by
    have hn := norm_ray (h₀.le.trans (ha.le.trans hr))
    exact ⟨hr.trans_eq hn.symm,by rwa [Metric.mem_closedBall,dist_zero_right,hn]⟩
  have hf : ray A.R₀ ∈ F := by
    intro h
    exact (norm_ray h₀.le).not_gt h.1
  have hg : ray (4*R) ∈ F := by
    intro h
    exact (norm_ray (by linarith : 0 ≤ 4*R)).not_lt h.2
  have hi : A.innerRadius i ≤ 2*R := by linarith
  refine le_antisymm (le_min ?_ ?_)
    ((Einstein.le_separation_iff (A.compactK_nonempty hR (.inl i)) ⟨_,hf⟩).mpr ?_)
  · refine (Einstein.separation_le_dist (hk _ le_rfl hi) hf).trans_eq ?_
    rw [dist_ray,abs_of_pos (sub_pos.mpr ha)]
  · refine (Einstein.separation_le_dist (hk _ hi le_rfl) hg).trans_eq ?_
    rw [dist_ray,abs_of_nonpos (by linarith)]; ring
  intro x hx y hy
  have hx₀ : A.innerRadius i ≤ ‖x‖ := hx.1
  have hx₁ := hx.2
  rw [Metric.mem_closedBall,dist_zero_right] at hx₁
  rcases le_or_gt ‖y‖ A.R₀ with h|h
  · rw [dist_eq_norm]
    exact (min_le_left _ _).trans ((sub_le_sub hx₀ h).trans (norm_sub_norm_le ..))
  · have hh : 4*R ≤ ‖y‖ := le_of_not_gt fun h' => hy ⟨h,h'⟩
    rw [dist_comm,dist_eq_norm]
    exact (min_le_right _ _).trans ((show 2*R ≤ ‖y‖ - ‖x‖ by linarith).trans (norm_sub_norm_le ..))

end Curvature.Weighted.Elliptic.CoreAtlas
