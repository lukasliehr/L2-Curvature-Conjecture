import Curvature.Initial.ScalarFreeze.Cap
import Curvature.Initial.ScalarFreeze.Pair

/-!
# Freezing on one common chart

Lemma `st:scalar-assembly:freeze`.  The same constant in the single
input estimate and the two-input Gram estimate depends only on
the band ratio, enlarged cap radius and angular remainder bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Φ)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {R₀ ε B Λ : ℝ} {a : Phase g u R₀}
    {Q : Parameters} {P : Partitions} {L : ℕ} {ν : Sphere} {f : D}

namespace Comparison
variable (hc : Comparison Q ε R₀ u)
include hc

theorem freeze_pair (a : Phase g u R₀) (hB : 2 ≤ B) (hΛ : 1 ≤ Λ)
    (hcut : P.cutoff L ≤ Λ) {v w : D} (hv : v ∈ band Λ B) (hw : w ∈ band Λ B)
    (hsv : AngleSupport v (cap ν (P.freezeRadius L * (width hΛ).val)))
    (hsw : AngleSupport w (cap ν (P.freezeRadius L * (width hΛ).val)))
    {D₀ : ℝ} (hd : 0 ≤ D₀) (hm : lpNorm (a.M plus w) 2 volume ≤ D₀ * ‖w.val‖) :
    ‖pair (a.M plus v) (a.M plus w) - ⟪w.val,v.val⟫_ℂ‖ ≤
      (freezeCost B (P.freezeRadius L) Q.Cq * (D₀+2) * ε + 10 * (kappa u).toReal) *
        ‖v.val‖ * ‖w.val‖ := by
  have he := scalar_pair_difference (hc.freeze_output a hB hΛ hcut hv hsv)
    (hc.freeze_output a hB hΛ hcut hw hsw) (hc.frozen_mem ν v) (hc.frozen_mem ν w)
  have he₁ := (mul_le_mul_of_nonneg_left hm (lpNorm_nonneg (f := a.M plus v - frozen u ν v)
    (p := 2) (μ := volume))).trans (mul_le_mul_of_nonneg_right
      (hc.freeze_norm a hB hΛ hcut hv hsv) (mul_nonneg hd (norm_nonneg _)))
  have he₂ := mul_le_mul (hc.frozen_two ν v) (hc.freeze_norm a hB hΛ hcut hw hsw)
    lpNorm_nonneg (by positivity)
  rw [← sub_add_sub_cancel _ (pair (frozen u ν v) (frozen u ν w))]
  refine (norm_add_le ..).trans ((add_le_add (he.trans (add_le_add he₁ he₂))
    (hc.frozen_pair ν v w)).trans_eq ?_)
  ring

end Comparison
end Curvature.Initial.ScalarAssembly
