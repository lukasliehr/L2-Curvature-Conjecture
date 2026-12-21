import Curvature.Parabolic.SmoothGraph.Spatial.Symbol
import Curvature.Parabolic.Coefficients.Bounds
import Curvature.Parabolic.Principal.Symbol

/-!
# Trace of the ordered spatial Hessian

For `sc:parabolic:geometric-reduction`, the trace in the equation
for the seven arguments must coincide with the unshifted heat
operator. Compare Fourier classes at order four.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff Real
noncomputable section

namespace Curvature.Parabolic.Graph.Primitive
open Sobolev (Domain Hs)
open Sobolev.Product (H4)
open SmoothGraph.Spatial (firstSymbol symbol_sum)
open Coefficients (lap)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000

private def diagonal (i : Fin 2) : (Fin 2 × Fin 2 → H 4) →L[ℝ] H 4 :=
  ContinuousLinearMap.proj (i,i)

def tr : H4 Mat →L[ℝ] H 4 :=
  (diagonal 0 + diagonal 1).comp (disassemble 4 2 (Fin 2 × Fin 2))

theorem tr_assemble (D : Fin 2 × Fin 2 → H 4) :
    tr (assemble 4 2 (Fin 2 × Fin 2) D) = D (0,0) + D (1,1) := by
  rw [tr,ContinuousLinearMap.comp_apply,disassemble_assemble]
  rfl

private theorem squares (ξ : Domain 2) :
    firstSymbol 0 ξ ^ 2 + firstSymbol 1 ξ ^ 2 = (slow ξ : ℂ) := by
  have he := symbol_sum ξ
  rw [lambda_slow,Complex.ofReal_sub,Complex.ofReal_one] at he
  linear_combination -he

private theorem entry (u : H 6) (i : Fin 2) :
    (disassemble 4 2 (Fin 2 × Fin 2) (D2Of (by norm_num : (4:ℝ)+2 ≤ 6) u) (i,i)).val.frequency
      =ᵐ[volume] fun ξ => firstSymbol i ξ ^ 2 • u.val.frequency ξ := by
  refine (D2Of_frequency _ _ _ _).trans (.of_forall fun ξ => ?_)
  dsimp only
  rw [sq,mul_smul]
  simp only [firstSymbol,mul_smul,Complex.coe_smul]

theorem tr_hessian (u : H 6) :
    tr (D2Of (by norm_num : (4:ℝ)+2 ≤ 6) u) = lap u := by
  let d := disassemble 4 2 (Fin 2 × Fin 2) (D2Of (by norm_num : (4:ℝ)+2 ≤ 6) u)
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (Hs.frequency_add (d (0,0)).val (d (1,1)).val).trans
    (EventuallyEq.trans ?_ (realLaplace_frequency 4
      (realLower (by norm_num : (4:ℝ)+2 ≤ 6) 2 ℝ u)).symm)
  filter_upwards [entry u 0,entry u 1,realLower_frequency (by norm_num : (4:ℝ)+2 ≤ 6) u]
    with ξ h₀ h₁ hu
  unfold d
  rw [Pi.add_apply,h₀,h₁,hu,← add_smul,squares,Complex.coe_smul]

end Curvature.Parabolic.Graph.Primitive
