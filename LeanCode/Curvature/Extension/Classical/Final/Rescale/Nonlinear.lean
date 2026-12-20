import Curvature.Extension.Classical.Final.Rescale.Cartesian

/-! # Exact nonlinear identity on the rescaled exterior shell -/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Final
open Interior
open Radial (partial₁)

variable (R : ℝ)

theorem scalar_vector_rescale (a : ℝ) (u : X) :
    (WithLp.toLp 2 (R^2 * a, R^2 • u) : SourceValue) = R^2 • WithLp.toLp 2 (a,u) := rfl

theorem Nloc_rescale (V U : X → Matrix3) (x : X) :
    Nloc (fun y => V (R • y)) (fun y => R • U (R • y)) x =
      R^2 • Nloc V U (R • x) := by
  let g := fun y => Radial.euclideanMetric + V y
  let k := fun y => project (g y) (U y)
  have he : (fun y => project (g (R • y)) (R • U (R • y))) =
      fun y => R • k (R • y) := funext fun _ => scaled_project _ _ _
  change localLinear _ _ x - WithLp.toLp 2
    (scalarCurvature partial₁ (fun y => g (R • y)) x -
      normKsq (fun y => g (R • y)) (fun y => project (g (R • y)) (R • U (R • y))) x,
      divergence partial₁ (fun y => g (R • y))
        (fun y => project (g (R • y)) (R • U (R • y))) x) = _
  rw [linear_rescale,he,curvature_rescale,length_rescale,divergence_rescale,
    ← mul_sub,scalar_vector_rescale,← smul_sub]
  rfl

theorem first_rescale (v : X → CorrectionValue) (x : X) :
    Interior.first (rescaleCorrection R v) x = Interior.first v (R • x) := rfl

theorem second_rescale (v : X → CorrectionValue) (x : X) :
    second (rescaleCorrection R v) x = R • second v (R • x) := rfl

theorem matrix_second_rescale (v : X → CorrectionValue) :
    matrixField (second (rescaleCorrection R v)) = fun x => R • matrixField (second v) (R • x) := by
  funext x
  rw [matrixField,second_rescale,Submodule.coe_smul_of_tower,map_smul]
  rfl

theorem metricValue_rescale (v : X → CorrectionValue) (x : X) :
    metricValue (rescaleCorrection R v) x = metricValue v (R • x) := rfl

theorem nonlinear_rescale (v : X → CorrectionValue) :
    nonlinear (rescaleCorrection R v) = rescaleSource R (nonlinear v) := by
  funext x
  rw [nonlinear,matrix_second_rescale]
  exact Nloc_rescale R (matrixField (Interior.first v)) (matrixField (second v)) x

theorem rescale_Nloc {f : X → SourceValue} {v : X → CorrectionValue} {R : ℝ}
    (hR : 4 ≤ R) (he : EqOn f (nonlinear v) (Weighted.exterior (5/4) : Set X)) :
    EqOn (rescaleSource R f) (nonlinear (rescaleCorrection R v)) (shellG : Set X) := by
  rw [nonlinear_rescale]
  intro x hx
  have hh : R • x ∈ Weighted.exterior (5/4) := by
    change 5/4 < ‖R • x‖
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ R)]
    nlinarith [hx.1]
  exact congrArg (fun y => R^2 • y) (he hh)

end Curvature.Extension.Classical.Final
