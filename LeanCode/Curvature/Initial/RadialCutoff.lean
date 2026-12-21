import Curvature.Sobolev.Cutoff

/-!
# Smooth radial cutoff on a Euclidean space

Lemma 51.1 (`st:xb-065:radial-cutoff`). Use the squared norm inside
the prescribed transition, so the formula is smooth at the origin.
-/

open Metric Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def radialCutoff (r b : ℝ) (x : V) : ℝ :=
  Real.smoothTransition ((b^2 - ‖x‖^2)/(b^2-r^2))

theorem radial_cutoff [FiniteDimensional ℝ V] {r b : ℝ} (hr : 0 < r) (hb : r < b) :
    ContDiff ℝ ∞ (radialCutoff r b : V → ℝ) ∧
    HasCompactSupport (radialCutoff r b : V → ℝ) ∧
    tsupport (radialCutoff r b : V → ℝ) ⊆ closedBall 0 b ∧
    (∀ x y : V, ‖x‖ = ‖y‖ → radialCutoff r b x = radialCutoff r b y) ∧
    ∀ x : V, radialCutoff r b x ∈ Icc (0:ℝ) 1 ∧
      (‖x‖ ≤ r → radialCutoff r b x = 1) ∧ (b ≤ ‖x‖ → radialCutoff r b x = 0) := by
  have hp : 0 < b^2-r^2 := by nlinarith
  have hz (x : V) (hx : b ≤ ‖x‖) : radialCutoff r b x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (hr.trans hb).le hx 2)) hp.le)
  have hs : tsupport (radialCutoff r b : V → ℝ) ⊆ closedBall 0 b :=
    closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr
      (le_of_not_gt fun h => hx (hz x h.le))) isClosed_closedBall
  refine ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,hs,
    fun x y h => by rw [radialCutoff,radialCutoff,h],
    fun x => ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,hz x⟩⟩
  intro hx
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hp,one_mul]
  exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) _

end Curvature.Initial
