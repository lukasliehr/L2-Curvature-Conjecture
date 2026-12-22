import Curvature.Optical.Massive.Graph.Differentiated

/-!
# Differentiated inverse on the fixed component spaces

For `st:a16-massive:slice` take the positive shift. The model
at order zero acts on the Fourier isometry of the fixed L² lists.
The model at order minus one half acts directly on Sobolev classes.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph.Models

open Sharp (X hSize)
open Sobolev (L2Class Hs Gradient)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η} (M : Models D P C)

def R₀ : L2Class 2 W →L[ℂ] L2Class 2 (Gradient 2 W) :=
  (Hs.zeroEquiv 2 (Gradient 2 W)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (M.gradient.out.comp (M.plus.e.symm.toContinuousLinearMap.comp
      (Hs.zeroEquiv 2 W).symm.toContinuousLinearEquiv.toContinuousLinearMap))

theorem R₀_apply (u : L2Class 2 W) :
    M.R₀ u = Hs.zeroEquiv 2 (Gradient 2 W)
      (M.gradient.out (M.plus.e.symm ((Hs.zeroEquiv 2 W).symm u))) := rfl

def Rhalf : Hs (-(1/2)) 2 W →L[ℂ] Hs (-(1/2)) 2 (Gradient 2 W) :=
  M.halfGradient.out.comp M.halfPlus.e.symm.toContinuousLinearMap

theorem Rhalf_apply (u : Hs (-(1/2)) 2 W) :
    M.Rhalf u = M.halfGradient.out (M.halfPlus.e.symm u) := rfl

theorem Rhalf_bound (u : Hs (-(1/2)) 2 W) : ‖M.Rhalf u‖ ≤ 4*C*‖u‖ := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (M.halfGradient.bound 0)
  rw [Rhalf_apply]
  refine (M.halfGradient.out_le _).trans ?_
  have hi : ‖M.halfPlus.e.symm u‖ ≤ 2 * ‖u‖ :=
    M.halfPlus.e.symm.toContinuousLinearMap.le_of_opNorm_le M.halfPlus.inverse _
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*C)).trans_eq (by ring)

end Curvature.Optical.Massive.Graph.Models
