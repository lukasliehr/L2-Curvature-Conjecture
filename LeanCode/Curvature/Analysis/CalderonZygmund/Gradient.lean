import Curvature.Analysis.CalderonZygmund.Setting

/-!
# Newtonian gradient kernel

Definition 11.14 (`st:fd011-1:gradient-kernel`). The zero value at
the origin is built into division in the real numbers.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

def G (i : Fin 3) (x : X) := x i / (4 * π * ‖x‖^3)

@[simp] theorem G_zero (i : Fin 3) : G i 0 = 0 := by simp [G]

theorem G_measurable (i : Fin 3) : Measurable (G i) := by
  have hi : Measurable (fun x : X => x i) := (EuclideanSpace.proj i).continuous.measurable
  unfold G
  fun_prop

end Curvature.Elliptic.CZ
