import Curvature.Sharp.Single.Local
import Curvature.Sharp.Setting.Slices.Value

/-!
# Weak spatial multipliers on a planar slab

Definition `st:sharp-a:single-def`. The time primitive and the
multiplier class use the same slab measure. In particular every
energy input of finite mixed norm gives an element of this class.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp

variable {T : ℝ} (u : Energy T ℂ)

theorem Energy.hasM (h : Q T u.v < ⊤) : HasM T u.v u.dx := by
  refine ⟨u.v_measurable.aestronglyMeasurable,h,u.dx_mem,?_⟩
  filter_upwards [u.gradient,u.value_joint] with t ht he
  exact gradient_congr ht he EventuallyEq.rfl

def Energy.multiplier (h : Q T u.v < ⊤) : Multiplier T :=
  Multiplier.ofMem (u.hasM h)

theorem Energy.multiplier_size (h : Q T u.v < ⊤) :
    (u.multiplier h).M = eLpNorm u.dx 2 (slab T) + Q T u.v :=
  Multiplier.ofMem_size _

end Curvature.Sharp
