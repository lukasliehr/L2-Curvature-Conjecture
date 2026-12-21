import Curvature.Einstein.FilledRegions.Basic
import Curvature.Einstein.ConeSpeed
import Curvature.Einstein.IterationSetting.Speed

/-!
# The wave speed for the filled region

For `st:fm029-7:region` and `st:fm029-7:region-properties`, use the
coercivity and operator bounds of the outer canonical region together
with the null speed of that same region. The causal bound applies on
the full outer region and therefore also on its closed inner cut.
-/

open Filter Matrix Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Filled

variable {Λ : ℝ} {z : Sym 4}

abbrev outer (hΛ : 1 ≤ Λ) : Region :=
  canonical (show 1 ≤ 2*Λ from by linarith)

def cW (hΛ : 1 ≤ Λ) : ℝ :=
  max (outer hΛ).speed (1 + (outer hΛ).coneSpeed)

theorem speed_le_cW (hΛ : 1 ≤ Λ) : (outer hΛ).speed ≤ cW hΛ := le_max_left _ _

theorem coneSpeed_lt_cW (hΛ : 1 ≤ Λ) : (outer hΛ).coneSpeed < cW hΛ :=
  (lt_one_add _).trans_le (le_max_right _ _)

theorem cW_pos (hΛ : 1 ≤ Λ) : 0 < cW hΛ :=
  (outer hΛ).coneSpeed_pos.trans (coneSpeed_lt_cW hΛ)

theorem cW_causal (hΛ : 1 ≤ Λ) (hz : z ∈ canonicalSet (2*Λ)) (p : SpatialVector)
    (hp : prepend 1 p.ofLp ⬝ᵥ z.val *ᵥ prepend 1 p.ofLp ≤ 0) : ‖p‖ ≤ cW hΛ :=
  ((outer hΛ).causal_speed hz p hp).trans (coneSpeed_lt_cW hΛ).le

theorem K_causal (hΛ : 1 ≤ Λ) (hz : z ∈ K Λ) (p : SpatialVector)
    (hp : prepend 1 p.ofLp ⬝ᵥ z.val *ᵥ prepend 1 p.ofLp ≤ 0) : ‖p‖ ≤ cW hΛ :=
  cW_causal hΛ (K_subset hΛ hz) p hp

end Curvature.Einstein.Filled
