import Curvature.Optical.Bootstrap.Shear.Estimates.Trace
import Curvature.Optical.Bootstrap.Shear.Rows
import Curvature.Optical.Bootstrap.Resolvent.Optical.Trace
import Curvature.Optical.Bootstrap.Resolvent.Lapse

/-!
# Restoring the differentiated trace

For `st:fd112-2:shear`, the trace-gradient operator sends a to
T₂(na/2) plus the insertion of na against half the metric. Apply
both terms to the same slab class of the expansion gradient.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Shear

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient)
open Heat (Profiles)
open Resolvent (Slab Bounded lapseCost lapse_bounded lapse_ae w_mem)

variable {C : Cutoff} {p : Profiles} {K₀ h η s R : ℝ} (A : SmallFace C p K₀ h η s)

local notation "V" => ListSpace 1
local notation "Y" => Gradient 2 (ListSpace 2)
local notation "U" => Slab s V →L[ℝ] Slab s Y

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

def halve : V →L[ℝ] V := (1/2 : ℝ) • ContinuousLinearMap.id ℝ V

def operator (T : U) : U :=
  ((T.comp (halve.compLpL 2 _)) + insertTrace.compLpL 2 _).comp (Resolvent.lapse A V)

def operatorCost (K₀ R : ℝ) :=
  (R * ‖halve‖ + ‖insertTrace‖) * max 1 (lapseCost K₀)

theorem operator_bound {T : U} (hT : Bounded C s R T) :
    Bounded C s (operatorCost K₀ R) (operator A T) :=
  ((hT.comp (Bounded.map C s halve)).add (Bounded.map C s insertTrace)).comp
    (lapse_bounded A V)

def wClass : Slab s V := (w_mem A).toLp _

theorem weighted_ae :
    ⇑(Resolvent.lapse A V (wClass A)) =ᵐ[slab s] fun x => A.setting.n x • A.setting.list A.w x := by
  filter_upwards [lapse_ae A (wClass A),(w_mem A).coeFn_toLp] with x hx hw
  exact hx.trans (congrArg (A.setting.n x • ·) hw)

theorem remainder_ae :
    ⇑(halve.compLpL 2 _ (Resolvent.lapse A V (wClass A))) =ᵐ[slab s] remainder A :=
  (halve.coeFn_compLpL _).trans ((weighted_ae A).fun_comp halve)

theorem remainder_mem : MemLp (remainder A) 2 (slab s) :=
  (Lp.memLp _).ae_eq (remainder_ae A)

theorem operator_ae (T : U) (hr : MemLp (remainder A) 2 (slab s)) :
    ⇑(operator A T (wClass A)) =ᵐ[slab s] fun x =>
      T (hr.toLp _) x + insertTrace (A.setting.n x • A.setting.list A.w x) := by
  have he : halve.compLpL 2 _ (Resolvent.lapse A V (wClass A)) = hr.toLp _ :=
    Lp.ext ((remainder_ae A).trans hr.coeFn_toLp.symm)
  rw [operator,ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.comp_apply,he]
  refine (Lp.coeFn_add _ _).trans (EventuallyEq.rfl.add ?_)
  exact (insertTrace.coeFn_compLpL _).trans ((weighted_ae A).fun_comp insertTrace)

theorem full_equation (T : U) (hr : MemLp (remainder A) 2 (slab s)) (d : Slab s Y)
    (G : PlaneEvent → Y) (he : Resolvent.gradient A (A.setting.list A.H) =ᵐ[slab s]
      fun x => d x + G x + T (hr.toLp _) x) :
    Resolvent.gradient A (A.setting.list A.setting.χ) =ᵐ[slab s]
      fun x => d x + (G + traceError A) x + operator A T (wClass A) x := by
  filter_upwards [RaySup.mem_strip s,he,traceError_ae A,operator_ae A T hr] with x hx hh hτ ht
  rw [gradient_eq A hx,hh,Pi.add_apply,hτ,Function.comp_apply,ht]
  abel

end Curvature.Optical.Bootstrap.Shear
