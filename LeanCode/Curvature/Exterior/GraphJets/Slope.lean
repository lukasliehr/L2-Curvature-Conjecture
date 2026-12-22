import Curvature.Exterior.GraphJets.Equation.Regular
import Curvature.Exterior.Interior.Interpolation.Flux
import Curvature.Optical.JetProducts
import Curvature.Weighted.Elliptic.Euclidean.Low

/-!
# Operator bounds for the graph slope

In `st:fd094-1:graph-jets`, passing from the first differential to the
Cartesian gradient preserves its norm. The full ordered Hessian controls
the operator norm of the derivative of that gradient.
-/

open Metric Set
open scoped ContDiff
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (SpatialVector)
open Interior (O)
open Interior.Interpolation (gradientMap gradient_derivative)
open Extension.Ball.Density (D₂ first norm_apply_le_first)
open Optical.JetProducts (jet jet_le term)
open Graph.JetBound (finite)

def slopeFactor : ℝ := 1

theorem slopeFactor_pos : 0 < slopeFactor := zero_lt_one

private theorem gradientMap_le : ‖gradientMap‖ ≤ slopeFactor := by
  refine gradientMap.opNorm_le_bound slopeFactor_pos.le fun L => ?_
  have he : L = innerSL ℝ (gradientMap L) := Weighted.Elliptic.dual_eq fun _ => rfl
  rw [slopeFactor,one_mul,← innerSL_apply_norm (𝕜 := ℝ),← he]

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))

include h ht hz

theorem slope_jet (k : ℕ) :
    jet k (slope d Y t) z ≤ slopeFactor * jet (k+1) (u d Y t) z := by
  have hd := ((u_smooth h ht).contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
    (m := ∞) (by simp)
  refine jet_le fun i hi => ?_
  have he := gradientMap.norm_iteratedFDeriv_comp_left hd (finite i)
  rw [norm_iteratedFDeriv_fderiv] at he
  exact he.trans (mul_le_mul gradientMap_le (term (Nat.succ_le_succ hi))
    (norm_nonneg _) slopeFactor_pos.le)

theorem slope_deriv :
    ‖fderiv ℝ (slope d Y t) z‖ ≤ slopeFactor * ‖D₂ (u d Y t) z‖ := by
  have he : first (fderiv ℝ (slope d Y t) z) = D₂ (u d Y t) z := by
    apply PiLp.ext
    exact fun i => gradient_derivative (u_smooth h ht) hz i
  rw [slopeFactor,one_mul,← he]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_apply_le_first _)

end Curvature.Exterior.GraphJets
