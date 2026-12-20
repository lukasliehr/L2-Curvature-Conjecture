import Curvature.Analysis.RadialCutoff.Chain

/-!
# Bounds for a radial cutoff

Lemma 11.25 (`st:fm011-1:radial-cutoff`, part03.tex lines 1378–1423).
The support sits strictly inside the outer ball. The gradient and
Hessian use the ordered Euclidean array norms of Lemma 4.31.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature

open Sobolev Extension.Ball.Density Extension.Ball.Density.Radial

namespace RadialCutoff

variable {d : ℕ} {r s : ℝ} {x c : Domain d}

def η (c : Domain d) (r s : ℝ) : Domain d → ℝ := rescaled r (s-r) ∘ radius c

theorem inner_one (hrs : r < s) (h : radius c x ≤ r + (s-r)/4) : η c r s x = 1 :=
  profile_one ((div_le_iff₀ (sub_pos.mpr hrs)).mpr (by linarith))

theorem outer_zero (hrs : r < s) (h : r + 3*(s-r)/4 ≤ radius c x) : η c r s x = 0 :=
  profile_zero ((le_div_iff₀ (sub_pos.mpr hrs)).mpr (by linarith))

theorem supported (c : Domain d) (hrs : r < s) :
    tsupport (η c r s) ⊆ closedBall c (r + 3*(s-r)/4) := by
  apply closure_minimal _ isClosed_closedBall
  apply Function.support_subset_iff'.mpr
  intro x hx
  exact outer_zero hrs (not_le.mp (mt mem_closedBall_iff_norm.mpr hx)).le

theorem inner_plateau (hrs : r < s) (hx : radius c x < r + (s-r)/4) :
    η c r s =ᶠ[𝓝 x] fun _ => 1 := by
  have hc : Continuous (radius c) := (shift_smooth c).continuous.norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact inner_one hrs hy.le

theorem outer_plateau (hrs : r < s) (hx : r + 3*(s-r)/4 < radius c x) :
    η c r s =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : Continuous (radius c) := (shift_smooth c).continuous.norm
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact outer_zero hrs hy.le

theorem smooth (c : Domain d) (hr : 0 < r) (hrs : r < s) : ContDiff ℝ ∞ (η c r s) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x-c = 0
  · have h₀ : radius c x = 0 := by rw [radius, hx, norm_zero]
    exact contDiffAt_const.congr_of_eventuallyEq
      (inner_plateau hrs (show radius c x < r + (s-r)/4 by linarith))
  · exact (rescaled_smooth r (s-r)).contDiffAt.comp x (radius_smooth hx)

theorem jets_zero {f : Domain d → ℝ} {a : ℝ} (h : f =ᶠ[𝓝 x] fun _ => a) :
    D₁ f x = 0 ∧ D₂ f x = 0 := by
  have he : fderiv ℝ f =ᶠ[𝓝 x] fun _ => 0 :=
    (h.fderiv (𝕜 := ℝ)).trans (.of_forall fun _ => fderiv_const_apply _)
  rw [D₁, D₂, he.eq_of_nhds, he.fderiv_eq, fderiv_const_apply]
  exact ⟨rfl,rfl⟩

theorem outside_jets (hrs : r < s)
    (hx : radius c x ∉ Icc (r+(s-r)/4) (r+3*(s-r)/4)) :
    D₁ (η c r s) x = 0 ∧ D₂ (η c r s) x = 0 := by
  rcases not_and_or.mp hx with h|h
  · exact jets_zero (inner_plateau hrs (not_le.mp h))
  · exact jets_zero (outer_plateau hrs (not_le.mp h))

theorem jet_bounds (hd : d ≤ 3) (hr : 0 < r) (hrs : r < s) (c x : Domain d) :
    ‖D₁ (η c r s) x‖ ≤ c₀ * (s-r)⁻¹ ∧ ‖D₂ (η c r s) x‖ ≤ c₀ * ((s-r)⁻¹)^2 := by
  have ha := sub_pos.mpr hrs
  rcases lt_or_ge (radius c x) (r + (s-r)/4) with hx|hx
  · obtain ⟨h₁, h₂⟩ := jets_zero (inner_plateau hrs hx)
    rw [h₁,h₂,norm_zero,norm_zero]
    have := zero_lt_one.trans_le c₀_ge
    constructor <;> positivity
  have hn : x - c ≠ 0 := norm_pos_iff.mp (show 0 < radius c x by linarith)
  exact ⟨gradient_bound ha hn, hessian_bound ha hd hn (by linarith)⟩

end RadialCutoff

open RadialCutoff

theorem radial_cutoff {d : ℕ} (hd : d = 2 ∨ d = 3) (c : Domain d) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) :
    ContDiff ℝ ∞ (η c r s) ∧ HasCompactSupport (η c r s) ∧
    tsupport (η c r s) ⊆ ball c s ∧
    (∀ x, η c r s x ∈ Icc (0:ℝ) 1) ∧ EqOn (η c r s) (fun _ => 1) (ball c r) ∧
    ∀ x, ‖D₁ (η c r s) x‖ ≤ c₀ * (s-r)⁻¹ ∧ ‖D₂ (η c r s) x‖ ≤ c₀ * ((s-r)⁻¹)^2 := by
  have hs := supported c hrs
  refine ⟨smooth c hr hrs, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (closedBall_subset_ball (by linarith)), fun _ => profile_range _, ?_,
    jet_bounds (by omega) hr hrs c⟩
  intro x hx
  have h : radius c x < r := mem_ball_iff_norm.mp hx
  exact inner_one hrs (by linarith)

end Curvature
