import Curvature.Extension.Classical.Final.Annulus.Estimate
import Curvature.Extension.Classical.Final.Rescale

/-!
# Uniform annular bounds for the selected fields

Part (5) of `repair:classical-extension:theorem` for all real R ≥ 4.
The smallness threshold is chosen once for every derivative order,
before the datum, the scale or the smooth witnesses are introduced.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Final
open Boundary

theorem annulus_bound (c : Choices) (C : ℝ) (hC : 0 ≤ C) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧
      ∀ {d : Data} {s : Low.Param → Correction} (w : Fields c d s),
      d.δ.toReal ≤ 1 → d.δ.toReal ≤ σ → ‖w.z‖ ≤ C * d.δ.toReal →
      AnnulusBound (fun x => w.g x - eSym) w.k m c.α B d.δ.toReal :=
  annulus_estimate c C hC (by
    intro d s w R E hR hi hir hs
    exact rescaled_system w hR hi hir hs)

end Curvature.Extension.Classical.Final
