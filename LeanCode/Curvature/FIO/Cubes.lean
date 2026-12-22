import Curvature.FIO.Cubes.Extension
import Curvature.FIO.Branch.Mixed

/-!
# Scalar cutoffs on translated cubes

Lemma 26.5 (`fio:cubes`). The extensions, their uniqueness
and uniform upper bound are in `Cubes.Extension`. Under the
additional smallness condition and the lower bound for the
uncut branch, every sufficiently large finite cutoff is bounded
below on the entire scalar spectral space.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.FIO.Branch.Data

open Initial.Bounds (D)

theorem cutoff_lower (d : Data) (σ : Sign)
    (hk : d.κ ≤ (2:ℝ)^(-(12:ℤ)))
    (hl : ∀ f : D, 3/4 * ‖f.val‖^2 ≤ ‖d.regularized σ ⊤ f‖^2) :
    ∀ᶠ n : ℕ+ in atTop, ∀ f : Scalar, 1/2 * ‖f‖ ≤ ‖d.extension σ n f‖ := by
  obtain ⟨χ,C,hχ,hc,he,hC,hb⟩ := d.gram_majorant
  refine d.lower_of_estimates σ hχ hc he hC.le hb hl d.constant_pos.le
    (fun n x _ hξ => d.ξ_second σ n x hξ) ?_
  intro n z hz x
  exact (d.Y_derivative σ n hz x).trans (hk.trans (by norm_num))

end Curvature.FIO.Branch.Data
