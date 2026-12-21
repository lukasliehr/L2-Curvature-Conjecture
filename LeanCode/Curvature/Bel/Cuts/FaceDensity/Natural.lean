import Curvature.Bel.Cuts.FaceDensity.Measure

/-!
# The time–space determinant in a cut chart

For `st:fd021-1:face-density` the domain and codomain use the same
linear time–space splitting. Thus the Euclidean Jacobian is the
determinant of the actual Fréchet derivative in the product model.
-/

open Filter MeasureTheory Set Matrix Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts

open Sobolev (Domain axis)

variable {ι : Type*} [Fintype ι] {d : Data ι} {i : ι} (C : FaceChart d i)

theorem split_zero : LevelCoordinate.insert (0 : Fin 4) = Einstein.spacetime := by
  ext z j
  cases j using Fin.cases <;> simp [LevelCoordinate.insert,Einstein.point]

theorem Level.Param.det_full (y : ChartSpace) :
    (C.full y).det = (fderiv ℝ C.e (0,y)).det := by
  rw [Level.Param.full,split_zero]
  exact LinearMap.det_conj (fderiv ℝ C.e (0,y)).toLinearMap Einstein.spacetime.toLinearEquiv

theorem Level.Param.density_eq (y : ChartSpace) :
    C.density y = |(fderiv ℝ C.e (0,y)).det| :=
  congrArg abs (C.det_full y)

theorem Data.sigma_restrict :
    (d.σ i).restrict C.e.target =
      Measure.map C.X ((volume.restrict C.Y).withDensity fun y => ENNReal.ofReal (C.density y)) :=
  C.sigma_restrict

theorem Data.face_pullback_null {A : Set ChartPoint} (hA : d.σ i A = 0) :
    volume {y ∈ C.Y | C.X y ∈ A} = 0 := C.pullback_null hA

theorem Data.face_integral {f : ChartPoint → ℝ} (hf : IntegrableOn f C.e.target (d.σ i)) :
    IntegrableOn (fun y => C.density y * f (C.X y)) C.Y volume ∧
      (∫ x in C.e.target, f x ∂d.σ i) = ∫ y in C.Y, C.density y * f (C.X y) :=
  C.integral_chart hf

end Curvature.Bel.Cuts
