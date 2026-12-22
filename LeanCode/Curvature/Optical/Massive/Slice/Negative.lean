import Curvature.Optical.Massive.Slice.Negative.Agreement
import Curvature.Optical.Massive.Graph.GradientIdentity
import Curvature.Optical.Massive.Graph.Area
import Curvature.Optical.Massive.Besov.Diagonal

/-!
# Negative half-order gradient of the area inverse

The component multiplier is precisely the gradient of the positive
area shift inverse on the pivot. Combine its negative bound from
the agreement of the two models with the positive estimate of
`st:a16-massive:slice`.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph.Models

open Sharp (X hSize)
open Sobolev (L2Class Hs Gradient)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C B : ℝ} {D : Block W} {P : Small C₀ h η} (M : Models D P C)

theorem R₀_gradient (v : Area P.toPlane W) :
    read P (D.gradient₁ P.toPlane (M.inverse M.plus v)) = M.R₀ (read P v) := by
  rw [← zero_read,Hs.physical_zero,R₀_apply]
  exact congrArg (Hs.zeroEquiv 2 (Gradient 2 W))
    (M.gradient.graph_gradient (M.plus.area.symm v))

theorem R₀_half (hB : 4*C ≤ B)
    (hp : ∀ u : L2Class 2 W, hSize (1/2) (𝓕 u : L2Class 2 W) < ⊤ →
      hSize (1/2) (𝓕 (M.R₀ u) : L2Class 2 (Gradient 2 W)) ≤
        ENNReal.ofReal B * hSize (1/2) (𝓕 u : L2Class 2 W)) :
    Besov.Half M.R₀ B := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  rintro a (rfl|rfl) u hu
  · exact hp u hu
  exact (M.R₀_negative u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hB) _)

end Curvature.Optical.Massive.Graph.Models
