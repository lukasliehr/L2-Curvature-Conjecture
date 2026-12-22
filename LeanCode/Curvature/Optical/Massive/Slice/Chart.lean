import Curvature.Optical.Massive.Slice.Gauss
import Curvature.Optical.Massive.Graph

/-!
# Chart estimates for the two shifts

For `st:a16-massive:slice`, the weak partial derivatives of the list and
the half-order covariant derivative are kept distinct. The latter is
required to represent the very same gradient computed in the graph.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sobolev (L2Class Hs Gradient HasWeakGradient)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η}

def ChartEstimate (M : Graph.Models D P C) (K : ℝ) : Prop :=
  ∀ {d : ℂ} (S : Graph.Shifted D P 0 1 d), d = Complex.I ∨ d = -Complex.I →
    ∀ f : Hs (1/2) 2 W,
      let u := S.e.symm (Hs.lower half.1.le f)
      ∃ (v : Hs (1/2) 2 (Gradient 2 W)) (g : L2Class 2 (Gradient 2 W)),
        Hs.physical half.1.le v = Hs.physical le_rfl (M.gradient.out u) ∧
        HasWeakGradient ⊤ (Hs.physical zero_le_one u) g ∧
        MemLp (Hs.physical zero_le_one u) ⊤ volume ∧
        MemLp (Hs.physical zero_le_one u) 4 volume ∧ MemLp g 4 volume ∧
        lpNorm (Hs.physical zero_le_one u) ⊤ volume +
          lpNorm (Hs.physical zero_le_one u) 4 volume + lpNorm g 4 volume + ‖v‖ ≤ K * ‖f‖

end Curvature.Optical.Massive.Slice
