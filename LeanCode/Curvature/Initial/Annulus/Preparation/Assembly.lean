import Curvature.Initial.Annulus.Preparation.Conversion
import Curvature.Initial.Annulus.Preparation.Support

/-!
# The quantitative preparation of one normalized datum

Lemma 45.2 (`st:initial-cont:normalized-preparation`). In both
applications the geometric norms have the same ambient frame and
measure. The initial level −2 is disjoint from the support ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.Annulus.Preparation

open Parabolic.Graph (Field Ambient Plane)
open Parabolic.Continuation.Threshold (ε)
open Continuity (orderedNorm geometricNorm Prepared)

def constant (C CD : ℝ) := 64 + √2*C + 4*CD

theorem constant_ge {C CD : ℝ} (hc : 1 ≤ C) (hd : 1 ≤ CD) : 64 ≤ constant C CD := by
  unfold constant
  linarith [one_le_mul_of_one_le_of_one_le factor_one hc]

theorem incoming (y : Plane) : 1 < ‖Parabolic.Graph.point y (-2)‖ := by
  have he := Parabolic.Graph.point_norm_sq y (-2)
  nlinarith [sq_nonneg ‖y‖,norm_nonneg (Parabolic.Graph.point y (-2))]

variable {CD CH C e : ℝ} {L : ℕ → ℝ} {h l g k : Field}

theorem angular (H : Auxiliary.Result CD CH e L h l g k)
    (hc : 1 ≤ C) (hd : 1 ≤ CD) (he : 0 < e) (hu : e ≤ 1)
    (hb : low g k ≤ ENNReal.ofReal (C * e)) :
    ForcedStrip.S1 (constant C CD) e g k := by
  have hs := constant_ge hc hd
  have hC := one_le_mul_of_one_le_of_one_le factor_one hc
  refine ⟨le_trans (by norm_num : (1:ℝ) ≤ 64) hs,he,hu,H.data,H.exterior_closed,H.trace_zero,
    H.elliptic.bounds,(combined H.data.metric hb).trans ?_,⟨shell,compact_shell,shell_subset,
      volume_shell.trans (ENNReal.ofReal_le_ofReal hs),support H⟩,(geometric H hd he.le).trans ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by unfold constant; linarith) he.le)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by unfold constant; linarith) he.le)

theorem assembly (H : Auxiliary.Result CD CH e L h l g k)
    (hc : 1 ≤ C) (hd : 1 ≤ CD) (he : 0 < e) (hu : e ≤ min 1 (ε / (3*√2*C)))
    (hb : low g k ≤ ENNReal.ofReal (C * e)) :
    Prepared (√2*C) e g k ∧ ForcedStrip.S1 (constant C CD) e g k ∧
      ∀ y, g (Parabolic.Graph.point y (-2)) = 1 ∧ k (Parabolic.Graph.point y (-2)) = 0 := by
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hu
  exact ⟨prepared H hc he hu₁ hu₂ hb,angular H hc hd he hu₁ hb,
    fun y => H.exterior_closed _ (incoming y).le⟩

end Curvature.Initial.Annulus.Preparation
