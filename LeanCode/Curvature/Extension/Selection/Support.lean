import Curvature.Extension.Selection.Sizes

/-!
# Support by uniqueness in the correction ball

The projection step of `st:classical-extension:low-properties`. Only the
source is cut. If its exterior part produces a supported correction,
the residual at that correction is also supported by locality.
-/

open Metric Set
noncomputable section

namespace Curvature.Extension.Selection

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem support_of_contraction {b K : ℝ} (hb : 0 < b) (hk : 0 < K)
    (Q : Y →L[ℝ] Z) (hQ : ‖Q‖ ≤ K) (G : Z → Y)
    (h₀ : K * ‖G 0‖ ≤ b / 4)
    (hl : ∀ z ∈ closedBall 0 b, ∀ w ∈ closedBall 0 b,
      ‖G z - G w‖ ≤ 1 / (4 * K) * ‖z - w‖)
    (S : Y → Prop) (T : Z → Prop) (cut : Y → Y)
    (hc : ∀ f, ‖cut f‖ ≤ ‖f‖) (hS : ∀ f, S (cut f))
    (herr : ∀ f g, S g → ‖f - cut f‖ ≤ ‖f - g‖)
    (he : ∀ f, S f → T (Q f))
    (hG : ∀ w ∈ closedBall 0 b, T w → S (G w))
    {z : Z} (hz : z ∈ closedBall 0 b) (heq : z = Q (G z)) :
    T z ∧ S (G z) := by
  let w := Q (cut (G z))
  have hT : T w := he _ (hS _)
  have hc' (y : Y) : ‖Q y‖ ≤ K * ‖y‖ :=
    (Q.le_opNorm y).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have hL (u : Z) (hu : u ∈ closedBall 0 b) : K * ‖G z - G u‖ ≤ ‖z - u‖ / 4 := by
    refine (mul_le_mul_of_nonneg_left (hl z hz u hu) hk.le).trans_eq ?_
    have := hk.ne'
    field_simp
  have hw : w ∈ closedBall 0 b := by
    rw [mem_closedBall, dist_zero_right]
    refine (hc' _).trans ((mul_le_mul_of_nonneg_left (hc _) hk.le).trans ?_)
    have hdiff := hL 0 (mem_closedBall_self hb.le)
    rw [sub_zero] at hdiff
    have hu := mul_le_mul_of_nonneg_left (norm_sub_norm_le (G z) (G 0)) hk.le
    have hzb : ‖z‖ ≤ b := by simpa [mem_closedBall] using hz
    linarith
  have hS' := hG w hw hT
  have hz' : z = w := by
    have he' : z - w = Q (G z - cut (G z)) := by
      rw [map_sub, ← heq]
    have hn := (congrArg norm he').le.trans ((hc' _).trans
      ((mul_le_mul_of_nonneg_left (herr _ _ hS') hk.le).trans (hL w hw)))
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z - w)]))
  rw [hz']
  exact ⟨hT, hS'⟩

end Curvature.Extension.Selection
