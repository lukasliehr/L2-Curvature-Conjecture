import Curvature.Initial.Inversion.Exterior
import Curvature.Initial.Inversion.Operator
import Curvature.Initial.Inversion.Integrals.Operators

/-!
# The annular position and the signed physical row

The two signs in Definition 67.1 use a sum for the position
and a difference for the physical row. The same inverse radius
is used in both position terms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Initial.Inversion
open FIO (Scalar)
open FIO.Homogeneous (Dot First includeH1 includeH1_value)
open Sobolev (Hs L2Class Domain)
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
variable {g gbar : Field} {u : Seed} {R₀ : ℝ} (D : Data g gbar u R₀)

def position : Inputs →ₗ[ℂ] (X → ℂ) :=
  ((M D plus).comp radius.symm.toLinearMap).comp (LinearMap.fst ℂ Dstar Dstar) +
  ((M D minus).comp radius.symm.toLinearMap).comp (LinearMap.snd ℂ Dstar Dstar)

def physicalRow : Inputs →ₗ[ℂ] (X → ℂ) :=
  (Q D plus).comp (LinearMap.fst ℂ Dstar Dstar) -
  (Q D minus).comp (LinearMap.snd ℂ Dstar Dstar)

theorem position_formula (h : Inputs) :
    position D h = M D plus (radius.symm h.1) + M D minus (radius.symm h.2) := rfl

theorem physical_formula (h : Inputs) :
    physicalRow D h = Q D plus h.1 - Q D minus h.2 := rfl

theorem exterior (h : Inputs) {x : X} (hx : R₀ ≤ ‖x‖) :
    position D h x = flatValue (sumInput h) x := by
  rw [position_formula,Pi.add_apply,M_exterior _ _ _ hx,M_exterior _ _ _ hx,
    sumInput_eq,flat_add,Pi.add_apply]
  rfl

end Curvature.Initial.Inversion
