import Curvature.Optical.Bootstrap.Shear.Estimates.Quadratic
import Curvature.Optical.Bootstrap.Shear.Estimates.Operator

/-!
# Input to the real resolvent and full-gradient estimates

For `st:fd112-2:shear`, the expansion gradient is required only
in the slab pivot. The mixed estimate applies to the remaining
three terms and to the error obtained by restoring the trace.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Shear

open Sharp (Cutoff slab)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy)
open Sobolev (Gradient)
open Heat (Profiles)
open Resolvent (Slab mixed mixed_add shear_energy zeta_energy)

variable {C : Cutoff} {p : Profiles} {K₀ h η s R : ℝ} (A : SmallFace C p K₀ h η s)

local notation "V" => ListSpace 1
local notation "Y" => Gradient 2 (ListSpace 2)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

theorem input : Resolvent.Input A Resolvent.second (A.setting.list A.H)
    (A.setting.list A.setting.zeta) (source A) (remainder A) where
  smooth := smooth A
  valid := valid A
  field := (shear_energy A).trans_lt ENNReal.ofReal_lt_top
  potential := (zeta_energy A).trans_lt ENNReal.ofReal_lt_top
  error := (source_bound A).trans_lt ENNReal.ofReal_lt_top
  borel := (Resolvent.mixed_mem ((source_bound A).trans_lt ENNReal.ofReal_lt_top)).1
  last := remainder_mem A
  equation := equation A

def cost (K₀ R : ℝ) :=
  max 1 (max (operatorCost K₀ R)
    (dataCost R (Resolvent.fieldCost K₀) (sourceCost K₀) (traceCost K₀)))

theorem cost_one (K₀ R : ℝ) : 1 ≤ cost K₀ R := le_max_left _ _

theorem estimates {T : Slab s V →L[ℝ] Slab s Y} {P G : PlaneEvent → Y} {d : Slab s Y}
    (ht : Resolvent.Operator Resolvent.second C s R T)
    (ho : Resolvent.Output A Resolvent.second (input A) T R P G d) :
    energy s P + mixed C s (G + traceError A) ≤ ENNReal.ofReal (cost K₀ R * η) := by
  have hn := (norm_nonneg T).trans ht.bound
  have he := data_bound hn (Resolvent.fieldCost_pos K₀).le (sourceCost_nonneg K₀)
    (traceCost_nonneg K₀) A.input.size ho.energy_le ho.mixed_le
    (zeta_energy A) (shear_energy A) (source_bound A) (traceError_bound A)
  refine (add_le_add le_rfl (mixed_add C s G (traceError A))).trans (he.trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) A.positive.le)

end Curvature.Optical.Bootstrap.Shear
