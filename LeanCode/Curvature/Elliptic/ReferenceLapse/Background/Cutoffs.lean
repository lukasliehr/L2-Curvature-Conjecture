import Curvature.Analysis.RadialCutoff

/-!
# The two fixed cutoffs

Remark `st:reference-lapse:low:background` (2). The radial cutoff lemma at the origin of `ℝ³`
with radii `(1,3/2)` and `(2,5/2)`. Continuity extends the value one to the closed balls. The
derivative arrays are bounded, so their suprema are finite and bound every value.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Elliptic.ReferenceLapse.Background
open Extension.Ball.Density (D₁ D₂)
open RadialCutoff (η c₀)
open Sobolev (Domain)

/-- The cutoff of the unit ball, supported in the ball of radius `3/2`. -/
def b : Domain 3 → ℝ := η 0 1 (3/2)

/-- The cutoff of the ball of radius two, supported in the ball of radius `5/2`. -/
def d : Domain 3 → ℝ := η 0 2 (5/2)

private theorem cutoff {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (η (0 : Domain 3) r (r+1/2)) ∧
    HasCompactSupport (η (0 : Domain 3) r (r+1/2)) ∧
    tsupport (η (0 : Domain 3) r (r+1/2)) ⊆ ball 0 (r+1/2) ∧
    (∀ x, η (0 : Domain 3) r (r+1/2) x ∈ Icc (0:ℝ) 1) ∧
    EqOn (η (0 : Domain 3) r (r+1/2)) (fun _ => 1) (closedBall 0 r) ∧
    ∀ x, ‖D₁ (η (0 : Domain 3) r (r+1/2)) x‖ ≤ 2 * c₀ ∧
      ‖D₂ (η (0 : Domain 3) r (r+1/2)) x‖ ≤ 4 * c₀ := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := radial_cutoff (d := 3) (Or.inr rfl) 0 hr
    (show r < r+1/2 by linarith)
  refine ⟨h₁,h₂,h₃,h₄,?_,fun x => ?_⟩
  · rw [← closure_ball (0 : Domain 3) hr.ne']
    exact h₅.closure h₁.continuous continuous_const
  · obtain ⟨h,h'⟩ := h₆ x
    rw [add_sub_cancel_left] at h h'
    exact ⟨h.trans_eq (by ring),h'.trans_eq (by ring)⟩

/-- The properties of the first cutoff. -/
theorem cutoff_b : ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ ball 0 (3/2) ∧
    (∀ x, b x ∈ Icc (0:ℝ) 1) ∧ EqOn b (fun _ => 1) (closedBall 0 1) ∧
    ∀ x, ‖D₁ b x‖ ≤ 2 * c₀ ∧ ‖D₂ b x‖ ≤ 4 * c₀ := by
  have h := cutoff one_pos
  rwa [show (1:ℝ)+1/2 = 3/2 by norm_num] at h

/-- The properties of the second cutoff. -/
theorem cutoff_d : ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧ tsupport d ⊆ ball 0 (5/2) ∧
    (∀ x, d x ∈ Icc (0:ℝ) 1) ∧ EqOn d (fun _ => 1) (closedBall 0 2) ∧
    ∀ x, ‖D₁ d x‖ ≤ 2 * c₀ ∧ ‖D₂ d x‖ ≤ 4 * c₀ := by
  have h := cutoff two_pos
  rwa [show (2:ℝ)+1/2 = 5/2 by norm_num] at h

/-- `L₁ = max{1,‖Db‖_∞,‖Dd‖_∞}` for the ordered Cartesian derivative arrays. -/
def L₁ : ℝ := max 1 (max (⨆ x, ‖D₁ b x‖) (⨆ x, ‖D₁ d x‖))

/-- `L₂ = max{1,‖D²b‖_∞}`. -/
def L₂ : ℝ := max 1 (⨆ x, ‖D₂ b x‖)

/-- The suprema are finite and bound the arrays at every point. -/
theorem cutoff_bounds : 1 ≤ L₁ ∧ 1 ≤ L₂ ∧ L₁ ≤ max 1 (2 * c₀) ∧ L₂ ≤ max 1 (4 * c₀) ∧
    ∀ x, ‖D₁ b x‖ ≤ L₁ ∧ ‖D₁ d x‖ ≤ L₁ ∧ ‖D₂ b x‖ ≤ L₂ := by
  have hb := cutoff_b.2.2.2.2.2
  have hd := cutoff_d.2.2.2.2.2
  refine ⟨le_max_left _ _,le_max_left _ _,max_le_max le_rfl (max_le (ciSup_le fun x => (hb x).1)
    (ciSup_le fun x => (hd x).1)),max_le_max le_rfl (ciSup_le fun x => (hb x).2),
    fun x => ⟨?_,?_,?_⟩⟩
  · exact (le_ciSup (f := fun x => ‖D₁ b x‖) ⟨_,forall_mem_range.mpr fun x => (hb x).1⟩ x).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_ciSup (f := fun x => ‖D₁ d x‖) ⟨_,forall_mem_range.mpr fun x => (hd x).1⟩ x).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_ciSup (f := fun x => ‖D₂ b x‖) ⟨_,forall_mem_range.mpr fun x => (hb x).2⟩ x).trans
      (le_max_right _ _)

end Curvature.Elliptic.ReferenceLapse.Background
