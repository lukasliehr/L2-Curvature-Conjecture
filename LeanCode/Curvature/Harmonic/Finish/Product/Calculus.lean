import Curvature.Harmonic.Finish.Product.Sobolev
import Curvature.Elliptic.DifferenceQuotient.Flux

/-!
# Ordered derivatives of a matrix applied to a vector

For `st:fd019-3:finish-chart`, use the Frobenius estimate before
summing over the coordinate directions. Each first-order term has
coefficient one. There are exactly two mixed terms in the Hessian.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish

open Sobolev Extension.Ball.Density
open RicciCoordinates (Mat)
open Elliptic.DifferenceQuotient (matrixAction)

variable {P : X → Mat 3} {U : X → X} {x : X}

theorem action_smooth (hP : ContDiff ℝ ∞ P) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun x => euclideanOperator (P x) (U x)) :=
  ((matrixAction 3).contDiff.comp hP).clm_apply hU

theorem action_compact (hk : HasCompactSupport P) (U : X → X) :
    HasCompactSupport (fun x => euclideanOperator (P x) (U x)) := by
  apply hk.mono
  intro x hx h
  change P x = 0 at h
  exact hx (by simp [h,euclideanOperator_apply])

theorem action_norm (A : Mat 3) (z : X) : ‖euclideanOperator A z‖ ≤ ‖A‖ * ‖z‖ :=
  (euclideanOperator A).le_of_opNorm_le (opNorm_le_frobenius A) z

private theorem action_first (hP : DifferentiableAt ℝ P x) (hU : DifferentiableAt ℝ U x)
    (v : X) : fderiv ℝ (fun y => euclideanOperator (P y) (U y)) x v =
      euclideanOperator (P x) (fderiv ℝ U x v) + euclideanOperator (fderiv ℝ P x v) (U x) :=
  DFunLike.congr_fun ((matrixAction 3).hasFDerivAt_of_bilinear
    hP.hasFDerivAt hU.hasFDerivAt).fderiv v

private theorem action_second (hP : ContDiff ℝ ∞ P) (hU : ContDiff ℝ ∞ U)
    (x : X) (i j : Fin 3) : D₂ (fun y => euclideanOperator (P y) (U y)) x i j =
      (euclideanOperator (P x) (D₂ U x i j) + euclideanOperator (D₁ P x i) (D₁ U x j)) +
      (euclideanOperator (D₁ P x j) (D₁ U x i) + euclideanOperator (D₂ P x i j) (U x)) := by
  have he : (fun y => fderiv ℝ (fun z => euclideanOperator (P z) (U z)) y (axis j)) =
      fun y => euclideanOperator (P y) (fderiv ℝ U y (axis j)) +
        euclideanOperator (fderiv ℝ P y (axis j)) (U y) :=
    funext fun _ => action_first (df hP.contDiffAt) (df hU.contDiffAt) _
  have hp := df (x := x) hP.contDiffAt
  have hu := df (x := x) hU.contDiffAt
  have hp' : DifferentiableAt ℝ (fun y => fderiv ℝ P y (axis j)) x :=
    (df' hP.contDiffAt).clm_apply (differentiableAt_const _)
  have hu' : DifferentiableAt ℝ (fun y => fderiv ℝ U y (axis j)) x :=
    (df' hU.contDiffAt).clm_apply (differentiableAt_const _)
  have h₁ := (matrixAction 3).hasFDerivAt_of_bilinear hp.hasFDerivAt hu'.hasFDerivAt
  have h₂ := (matrixAction 3).hasFDerivAt_of_bilinear hp'.hasFDerivAt hu.hasFDerivAt
  change H (fun y => euclideanOperator (P y) (U y)) x (axis i) (axis j) = _
  rw [← H_apply (action_smooth hP hU).contDiffAt, he]
  erw [fderiv_fun_add h₁.differentiableAt h₂.differentiableAt, add_apply,
    action_first hp hu', action_first hp' hu, H_apply hP.contDiffAt, H_apply hU.contDiffAt]
  rfl

private theorem row_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {v : Gradient 3 E}
    {w : Fin 3 → F} {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖w i‖ ≤ C * ‖v i‖) :
    ‖row w‖ ≤ C * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [row_sq, mul_pow, gradient_norm_sq v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq (mul_pow _ _ _)

private theorem block_bound {E : Type*} [NormedAddCommGroup E] {v : Hessian 3 E}
    {w : Fin 3 → Fin 3 → X} {C : ℝ} (hc : 0 ≤ C) (h : ∀ i j, ‖w i j‖ ≤ C * ‖v i j‖) :
    ‖block w‖ ≤ C * ‖v‖ :=
  row_bound (v := v) (w := fun i => row (w i)) hc fun i => row_bound (v := v i) hc (h i)

private theorem mixed_bound (V : Gradient 3 (Mat 3)) (W : Gradient 3 X) :
    ‖block (fun i j => euclideanOperator (V i) (W j))‖ ≤ ‖V‖ * ‖W‖ := by
  rw [mul_comm]
  apply row_bound (v := V) (w := fun i => row fun j => euclideanOperator (V i) (W j)) (norm_nonneg W)
  intro i
  rw [mul_comm]
  exact row_bound (v := W) (norm_nonneg _) (fun j => action_norm _ _)

theorem action_D₁ (hP : ContDiff ℝ ∞ P) (hU : ContDiff ℝ ∞ U) (x : X) :
    ‖D₁ (fun y => euclideanOperator (P y) (U y)) x‖ ≤
      ‖P x‖ * ‖D₁ U x‖ + ‖D₁ P x‖ * ‖U x‖ := by
  have he : D₁ (fun y => euclideanOperator (P y) (U y)) x =
      row (fun i => euclideanOperator (P x) (D₁ U x i)) +
      row (fun i => euclideanOperator (D₁ P x i) (U x)) :=
    PiLp.ext fun i => action_first (df hP.contDiffAt) (df hU.contDiffAt) (axis i)
  rw [he,mul_comm ‖D₁ P x‖]
  refine (norm_add_le _ _).trans (add_le_add
    (row_bound (norm_nonneg _) (fun i => action_norm _ _)) (row_bound (norm_nonneg _) ?_))
  exact fun i => (action_norm _ _).trans_eq (mul_comm _ _)

theorem action_D₂ (hP : ContDiff ℝ ∞ P) (hU : ContDiff ℝ ∞ U) (x : X) :
    ‖D₂ (fun y => euclideanOperator (P y) (U y)) x‖ ≤
      (‖P x‖ * ‖D₂ U x‖ + ‖D₁ P x‖ * ‖D₁ U x‖) +
      (‖D₁ P x‖ * ‖D₁ U x‖ + ‖D₂ P x‖ * ‖U x‖) := by
  have he : D₂ (fun y => euclideanOperator (P y) (U y)) x =
      (block (fun i j => euclideanOperator (P x) (D₂ U x i j)) +
       block (fun i j => euclideanOperator (D₁ P x i) (D₁ U x j))) +
      (block (fun i j => euclideanOperator (D₁ P x j) (D₁ U x i)) +
       block (fun i j => euclideanOperator (D₂ P x i j) (U x))) :=
    PiLp.ext fun i => PiLp.ext fun j => action_second hP hU x i j
  rw [he,mul_comm ‖D₂ P x‖]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (block_bound (norm_nonneg _) (fun _ _ => action_norm _ _)) (mixed_bound _ _)))
    ((norm_add_le _ _).trans (add_le_add ?_ (block_bound (norm_nonneg _) ?_))))
  · rw [block_flip (fun i j => euclideanOperator (D₁ P x i) (D₁ U x j))]
    exact mixed_bound _ _
  · exact fun i j => (action_norm _ _).trans_eq (mul_comm _ _)

/-- The constant vector has norm one and both of its derivative arrays
are zero. Thus projection onto a column does not enlarge the H² norm. -/
theorem h2_column (hP : ContDiff ℝ ∞ P) (i : Fin 3) :
    h2 univ (fun x => euclideanOperator (P x) (axis i)) ≤ h2 univ P := by
  let e := fun _ : X => axis i
  have he₁ : D₁ e = 0 := by
    funext x
    ext j
    simp [e,D₁,first]
  have he₂ : D₂ e = 0 := by
    funext x
    ext j k
    simp [e,D₂,second,first,fderiv_fun_const]
  have h₀ (x) : ‖euclideanOperator (P x) (axis i)‖ ≤ ‖P x‖ := by
    simpa only [norm_axis,mul_one] using action_norm (P x) (axis i)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, h2_sq, h2_sq]
  refine add_le_add (add_le_add (ENNReal.pow_le_pow_left (eLpNorm_mono h₀))
    (ENNReal.pow_le_pow_left (eLpNorm_mono ?_))) (ENNReal.pow_le_pow_left (eLpNorm_mono ?_))
  · intro x
    have h := action_D₁ hP (U := e) contDiff_const x
    rw [he₁,Pi.zero_apply,norm_zero,mul_zero,zero_add] at h
    simpa only [e,norm_axis,mul_one] using h
  · intro x
    have h := action_D₂ hP (U := e) contDiff_const x
    rw [he₁,he₂] at h
    simpa only [e,norm_axis,Pi.zero_apply,norm_zero,mul_zero,mul_one,zero_add] using h

end Curvature.Harmonic.Finish
