import Curvature.Optical.Massive.Graph.Perturbation.Scalar
import Curvature.Optical.Massive.Graph.Perturbation.Coefficients
import Curvature.Optical.Massive.Graph.Perturbation.ZeroOrder

/-!
# Each covariant row is a small perturbation of a coordinate derivative

Assemble the drift and the frame defects before applying the
contraction matrices. This gives both the flat-operator perturbation
and the covariant gradient estimate with the same smallness threshold.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph.Perturbation

open Sharp (X Cutoff)
open Sharp.PlaneSobolev (C_pos half_range)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {C₀ h η a : ℝ} (P : Small C₀ h η) (D : Block W)

def rowCost (C₀ : ℝ) (D : Block W) :=
  2 * scalarCost * C₀ + 2 * C₀ * (‖D.S‖ * Sharp.PlaneSobolev.C (1/2))

theorem rowCost_pos (hc : 1 ≤ C₀) : 0 < rowCost C₀ D := by
  have hh := C_pos half_range
  have hp := scalarCost_pos
  unfold rowCost
  positivity

theorem grad_sub (u : L1Loc 2 ℂ W) (i : Fin 2) :
    D.weakGrad P.toPlane i u - weakAxisL i u =
      (∑ j, weightedAxis j ((frame_entry P.toPlane i j).sub
        (contDiff_const (c := (axis i) j))) u) +
        L1Loc.injection (multiply (spin_smooth P.toPlane i).continuous D.S u) := by
  have he : (∑ j, (((axis i) j : ℝ) : ℂ) • weakAxisL j u) = weakAxisL i u := by
    fin_cases i <;> simp [Fin.sum_univ_two, axis]
  have he' (j) := weighted_sub (frame_entry P.toPlane i j) j u ((axis i) j)
  simp only [Block.weakGrad, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, he', Finset.sum_sub_distrib, he]
  abel

variable [FiniteDimensional ℂ W] [CompleteSpace W] (C : Cutoff)
include C in
theorem row (ha : a = 0 ∨ a = -(1/2)) (i : Fin 2) :
    ∃ T : Hs (a+1) 2 W →L[ℂ] Hs a 2 W, ‖T‖ ≤ rowCost C₀ D * (h+η) ∧
      ∀ u, complexInjection a (T u) =
        D.weakGrad P.toPlane i (physical (order_nonneg ha) u) -
          weakAxisL i (physical (order_nonneg ha) u) := by
  have hh (j : Fin 2) := weighted (W := W)
    ((frame_entry P.toPlane i j).sub (contDiff_const (c := (axis i) j))) C ha
    (frame_error P i j) (frame_derivative P i j) j
  choose T hT he using hh
  have h₀ : 0 ≤ 2 * (C₀ * (h+η)) :=
    mul_nonneg (by norm_num) (mul_nonneg P.positive.le (nonneg P))
  obtain ⟨V,hV,hv⟩ := zeroOrder ha (spin_smooth P.toPlane i).continuous h₀ (spin_bound P i) D.S
  refine ⟨(∑ j, T j) + V, ?_, fun u => ?_⟩
  · rw [Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (hT 0) (hT 1))) hV).trans_eq ?_)
    unfold rowCost
    ring
  simp only [add_apply, sum_apply, map_add, map_sum, he, hv, grad_sub]

end Curvature.Optical.Massive.Graph.Perturbation
