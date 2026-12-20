import Curvature.Extension.Classical.Final.Matching.Reinput

/-!
# Pointwise extension, sign symmetry and idempotence

Part (1) of `repair:classical-extension:theorem`. The two signs are
treated on the same admissible domain. The entire signed solution is
itself a valid input, with unchanged size at every order, whose selected
smooth fields are exactly the signed solution.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Extension.Classical.Boundary.Fields

open Residual Low
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 350000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction} {d : Data}
    (w : Fields c d s)

def Pointwise : Prop :=
  ContDiff ℝ ∞ w.g ∧ ContDiff ℝ ∞ w.k ∧ Elliptic w.g ∧ Positive (matrixField w.g) univ ∧
  EqOn w.g d.g (closedBall 0 1) ∧ EqOn w.k d.k (closedBall 0 1) ∧
  (∀ m : ℕ, EqOn (iteratedFDeriv ℝ m w.g) (iteratedFDeriv ℝ m d.g) (closedBall 0 1) ∧
    EqOn (iteratedFDeriv ℝ m w.k) (iteratedFDeriv ℝ m d.k) (closedBall 0 1)) ∧
  ∀ x : X, metricTrace (matrixField w.g) (matrixField w.k) x = 0 ∧
    divergence Radial.partial₁ (matrixField w.g) (matrixField w.k) x = 0 ∧
    scalarCurvature Radial.partial₁ (matrixField w.g) x = normKsq (matrixField w.g) (matrixField w.k) x

theorem pointwise : w.Pointwise :=
  ⟨w.g_smooth,w.k_smooth,w.elliptic,w.positive,w.agree_g.1,w.agree_k.1,
    fun m => ⟨w.agree_g.2 m,w.agree_k.2 m⟩,
    fun x => ⟨w.trace_zero x,(w.equations x).2,(w.equations x).1⟩⟩

def Signed (r : ℝ) : Prop :=
  ∃ d' : Data, d'.domain = d.domain ∧ d'.g = d.g ∧ d'.k = r • d.k ∧
    (∀ m, d'.D m = d.D m) ∧
    ∃ w' : Fields c d' s, w'.g = w.g ∧ w'.k = r • w.k ∧
      w'.globalData.domain = ⊤ ∧ w'.globalData.g = w.g ∧ w'.globalData.k = r • w.k ∧
      (∀ m, w'.globalData.D m = d.D m) ∧
      ∃ w'' : Fields c w'.globalData s, w''.g = w.g ∧ w''.k = r • w.k

theorem signed (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) (r : ℝ) (hr : r = 1 ∨ r = -1) :
    w.Signed r := by
  rcases hr with rfl | rfl
  · obtain ⟨w',hg,hk⟩ := w.reinput h b hp
    exact ⟨d,rfl,rfl,(one_smul ℝ d.k).symm,fun _ => rfl,w,rfl,(one_smul ℝ w.k).symm,
      rfl,rfl,(one_smul ℝ w.k).symm,w.globalData_D,w',hg,hk.trans (one_smul ℝ w.k).symm⟩
  have hp' : d.reversed.seedClass c ∈ closedBall 0 (threshold τ K M) := by
    rw [d.seedClass_reversed, mem_closedBall, dist_zero_right]
    exact (norm_signP (d.seedClass c)).trans_le (mem_closedBall_zero_iff.mp hp)
  obtain ⟨w'⟩ := fields h b hp'
  obtain ⟨hg,hk⟩ := w.reversed w' h b hp
  obtain ⟨w'',hg',hk'⟩ := w'.reinput h b hp'
  have he := hk.trans (neg_one_smul ℝ w.k).symm
  exact ⟨d.reversed,rfl,rfl,(neg_one_smul ℝ d.k).symm,d.D_reversed,w',hg,he,rfl,hg,he,
    fun m => (w'.globalData_D m).trans (d.D_reversed m),w'',hg'.trans hg,hk'.trans he⟩

end Curvature.Extension.Classical.Boundary.Fields
