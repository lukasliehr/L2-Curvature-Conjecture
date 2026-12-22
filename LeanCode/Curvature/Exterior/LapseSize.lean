import Curvature.Exterior.LapseEquation
import Curvature.Exterior.LapseSize.Estimate

/-!
# Lapse decay in the exterior annuli

Lemma 70.16 (`st:fd094-1:lapse-size`). The source is nonnegative
and the mass bound is quadratic in the low size. On a smaller
annulus the local radius R/64 gives one factor of 1/R. The same
constant and interval apply to every included slice.
-/

open Filter MeasureTheory Metric Set
noncomputable section

namespace Curvature.Exterior

open Harmonic (X)

theorem Input.lapse_size {p : Parameters} {η L₀ : ℝ} {f : Fields} {j₀ : ℕ}
    (d : Input p η f) (h : LapseSize.Decay f η L₀ j₀) :
    0 < LapseSize.constant p.Λ p.K L₀ ∧ ∀ j ≥ j₀, ∀ t ∈ Icc 0 f.S,
      ∀ x ∈ buffer (radius j) 1, 0 ≤ 1 - f.lapse t x ∧
        1 - f.lapse t x ≤ LapseSize.constant p.Λ p.K L₀ * (η^2 / radius j) := by
  refine ⟨LapseSize.constant_pos (GreenLapse.constant_pos p.ellipticity) p.size L₀,
    fun j hj t ht x hx => ?_⟩
  exact LapseSize.estimate d h ht (fun y => (d.lapse_equation ht (d.leaf_metric ht) y).symm)
    hj hx

end Curvature.Exterior
