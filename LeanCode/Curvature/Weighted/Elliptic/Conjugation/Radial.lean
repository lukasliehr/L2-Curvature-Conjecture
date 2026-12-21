import Curvature.Weighted.Elliptic.Conjugation.Profile

/-!
# Derivative bounds on the plateaux

For `st:weighted-elliptic-b:conjugation`, differentiating the
logarithmic radial weight costs one inverse radius per derivative.
The bounds apply through order two.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Mixed (unitIndex derivs)

def radialLog (x : X) := Real.log (weight x)

theorem radialLog_smooth : ContDiff ℝ ∞ radialLog :=
  weight_smooth.log (fun x => (weight_pos x).ne')

theorem radial_first (x : X) (i : Fin 3) :
    fderiv ℝ radialLog x (axis i) = x i / (weight x)^2 := by
  have he := (Real.hasDerivAt_log (weight_pos x).ne').comp_hasFDerivAt x
    (weight_smooth.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (Real.log ∘ weight) x _ = _
  rw [he.fderiv,smul_apply,weight_derivative,smul_eq_mul]
  simp [axis,EuclideanSpace.inner_single_right,div_eq_mul_inv]
  ring

theorem radial_second (x : X) (i j : Fin 3) :
    weight x ^ 2 * fderiv ℝ (fun y => fderiv ℝ radialLog y (axis i)) x (axis j) =
      (axis j) i - 2 * (x i / weight x) * (x j / weight x) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  have hn : (1:ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hi' := (hasDerivAt_inv hn).comp_hasFDerivAt x
    (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_add 1)
  have hd := (L.hasFDerivAt (x := x)).mul hi'
  have he : (fun y => fderiv ℝ radialLog y (axis i)) = (⇑L) * ((fun y : ℝ => y⁻¹) ∘ (fun y => 1 + ‖id y‖^2)) := by
    funext y
    rw [radial_first,weight,Real.sq_sqrt (by positivity),div_eq_mul_inv]
    rfl
  have hw : weight x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hp := weight_pos x
  rw [he,hd.fderiv]
  have hproj (y : X) : L y = y i := rfl
  simp only [smul_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    innerSL_apply_apply,smul_eq_mul,hproj,Function.comp_apply,id_eq]
  have hi : inner ℝ x (axis j) = x j := by simp [axis,EuclideanSpace.inner_single_right]
  rw [hi]
  rw [← hw]
  field_simp
  ring

theorem radial_ratio (x : X) (i : Fin 3) : |x i / weight x| ≤ 1 := by
  rw [abs_div,abs_of_pos (weight_pos _),div_le_one (weight_pos _)]
  exact (PiLp.norm_apply_le x i).trans (norm_le_weight _)

theorem radial_first_bound (x : X) (i : Fin 3) :
    weight x * |fderiv ℝ radialLog x (axis i)| ≤ 1 := by
  have hw := weight_pos x
  rw [radial_first,← abs_of_pos hw,← abs_mul,abs_of_pos hw]
  rw [show weight x * (x i / weight x ^ 2) = x i / weight x by field_simp]
  exact radial_ratio x i

theorem radial_second_bound (x : X) (i j : Fin 3) :
    weight x ^ 2 * |fderiv ℝ (fun y => fderiv ℝ radialLog y (axis i)) x (axis j)| ≤ 3 := by
  rw [← abs_of_nonneg (sq_nonneg (weight x)),← abs_mul,radial_second]
  refine (abs_sub _ _).trans ?_
  have hi : |(axis j) i| ≤ 1 := by simp [axis]; split <;> norm_num
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := mul_le_mul (radial_ratio x i) (radial_ratio x j) (abs_nonneg _) zero_le_one
  rw [mul_assoc]
  linarith

theorem mixed_one {f : X → ℝ} (i : Fin 3) :
    derivs axis (unitIndex i) f = fun y => fderiv ℝ f y (axis i) := by
  rw [Mixed.derivs_axis,coordinateDirections_unit]
  rfl

theorem mixed_two {f : X → ℝ} {U : Set X} (hf : ContDiffOn ℝ ∞ f U)
    (ho : IsOpen U) {x : X} (hx : x ∈ U) (i j : Fin 3) :
    derivs axis (unitIndex i + unitIndex j) f x =
      fderiv ℝ (fun y => fderiv ℝ f y (axis i)) x (axis j) := by
  rw [Mixed.derivs_step axis hf ho _ _ hx,mixed_one]

end Curvature.Weighted.Elliptic
