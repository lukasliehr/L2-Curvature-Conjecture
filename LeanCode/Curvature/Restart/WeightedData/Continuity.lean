import Curvature.Restart.WeightedData.Continuity.Uniform
import Curvature.Restart.WeightedData.Estimate

/-!
# Weighted data in fixed normal coordinates

Lemma 133.15 (`st:fd204-2:weighted-data`). The estimate uses the
same constant for the half-open evolution and for the specified
smooth terminal fields. Both conclusions concern the original
multi-index Hilbert spaces, with norms of the full matrices.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior

open Weighted (MemWeighted)
open Continuity (gradientCost pathCost Window)

def weightedCost (bStar Λ M B u v : ℝ) : ℝ :=
  pathCost bStar Λ (rate Λ M B gradientCost) u v

namespace Evolution

variable {R Λ M B b bStar : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ}
    (h : Evolution R Λ M b g k n) (hb : b ≤ bStar) (hB : 0 ≤ B)
    (hK : ∀ t ∈ Ico 0 b, lp (exterior R) (D 1 (k t)) 2 ≤ ENNReal.ofReal B)
    (hg : MemWeighted (exterior R) 2 (-1/2) (fun x => g 0 x - I))
    (hk : MemWeighted (exterior R) 1 (-3/2) (k 0))
include h hb hB hK hg hk

theorem weighted_data :
    Path (Ico 0 b) (2*(R+1)) g k (weightedCost bStar Λ M B
      (weightedNorm (exterior R) 2 (-1/2) (fun x => g 0 x - I)).toReal
      (weightedNorm (exterior R) 1 (-3/2) (k 0)).toReal) :=
  (Window.half h).path hb (rate_nonneg Λ M B gradientCost)
    (h.energy_rate hB hK gradientCost) hg hk

theorem weighted_terminal (ht : Terminal R b g k) :
    Path (Icc 0 b) (2*(R+1)) g k (weightedCost bStar Λ M B
      (weightedNorm (exterior R) 2 (-1/2) (fun x => g 0 x - I)).toReal
      (weightedNorm (exterior R) 1 (-3/2) (k 0)).toReal) :=
  (Window.full h ht).path hb (rate_nonneg Λ M B gradientCost)
    (h.energy_rate hB hK gradientCost) hg hk

end Evolution
end Curvature.Restart.Exterior
