import Curvature.Geometry.Optical

/-!
# Compatibility of the projected connection with the screen metric

The complementary component is orthogonal to the other field.
The differentiating direction can be any ambient vector field.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField
open Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {q : ℕ} {F G : Field E M 0 q} {X Y : TangentField E M} {p : M}

local notation "I" => 𝓘(ℝ,E)

theorem vector_pair (hX : s.IsVector X) (hY : s.IsVector Y) (hp : p ∈ U)
    (Z : TangentField E M) :
    Curvature.act Z (fun q => g q (X q) (Y q)) p =
      g p (s.vectorDerivative Z X p) (Y p) + g p (X p) (s.vectorDerivative Z Y p) := by
  rw [hg.cov_compatible Z
    ((hX.1.contMDiffAt (s.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hY.1.contMDiffAt (s.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact ((s.fibre p).proj_pair (hg.cov Z X p) ⟨Y p,hY.2 p hp⟩).symm
  rw [hg.symm p (X p),hg.symm p (X p)]
  exact ((s.fibre p).proj_pair (hg.cov Z Y p) ⟨X p,hX.2 p hp⟩).symm

end Curvature.Optical.ScreenField
