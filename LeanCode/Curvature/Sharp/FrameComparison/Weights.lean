import Curvature.Sharp.FrameComparison.Multiplier
import Curvature.Sharp.Fractional

/-!
# The two area multipliers on all real Fourier lists

The only multiplier constant is the scalar one from the plane.
Its bound includes the exact cost of the reciprocal density.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Real
noncomputable section

namespace Curvature.Sharp.Frame

open Sobolev (L2Class Hs)
open Euclidean (realSize)

variable {s K : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def densityFactor (K s : ℝ) := Fractional.cost s * (K + K^3)

theorem densityFactor_pos (hK : 0 < K) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < densityFactor K s :=
  mul_pos (Fractional.cost_pos hs) (by positivity)

theorem scalarBound (C : Cutoff) (hs : s ∈ Ioo (0:ℝ) 1) :
    ScalarBound s (Fractional.cost s) :=
  fun {_ _} hm hg hw {_ _} he _ => Fractional.size_bound C hs hm hg hw he

theorem Leaf.weights (L : Leaf K) (hL : L.density) (C : Cutoff)
    (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 E) :
    realSize s (multiply L.density_mem u) ≤ ENNReal.ofReal (densityFactor K s) * realSize s u ∧
    realSize s (multiply L.inv_density_mem u) ≤ ENNReal.ofReal (densityFactor K s) * realSize s u :=
  ⟨L.density_multiplier hL (Fractional.cost_pos hs) (scalarBound C hs) u,
    L.inv_density_multiplier hL (Fractional.cost_pos hs) (scalarBound C hs) u⟩

end Curvature.Sharp.Frame
