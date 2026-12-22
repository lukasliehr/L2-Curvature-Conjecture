import Curvature.Optical.Bootstrap.Joint.Data

/-!
# Substitution in the two weak transport equations

For `st:fd112-2:mass`, replace each differentiated input by its
bulk representative before multiplying by the smooth coefficients.
The two unknowns in the linear terms are the original L² classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab time Q primitive)
open Sharp.Frame (ListSpace)
open Sharp.Euclidean (energy M)
open Resolvent (Slab mixed gradient)
open Sobolev (Gradient L2Class)
open Planar.Euclidean (Output)
open Planar.Bands (realFourier)
open Integrated (term)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {V W E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

theorem pd_time :
    Hodge.WeakTime s (A.setting.list A.setting.Pd) (A.setting.list (A.setting.Dt A.setting.Pd)) :=
  Energy.time_weak A.setting A.planar (fun _ _ => rfl) (fun _ _ => rfl) A.Pd_smooth

theorem pd_sum {z : PlaneEvent} (hz : z ∈ Planar.strip s) :
    A.setting.list (Hodge.Geometry.dP (A.setting.n * A.setting.defect)) z =
      A.setting.list (A.setting.Dt A.setting.Pd) z + A.setting.list A.setting.Gd z := by
  rw [Hodge.Setting.list,A.d_gradient.1 _ hz,map_add]
  rfl

variable {K : ℝ} (I : Inputs A K)

theorem trace_equation :
    Hodge.WeakTime s (A.setting.list A.w)
      (knownTrace A I + linearTrace A I.Tχ (actual A I)) := by
  refine Sobolev.HasWeakDeriv.congr (Trace.equation A) EventuallyEq.rfl ?_
  rw [← Sharp.slab_open]
  filter_upwards [RaySup.mem_strip s,I.chi.equation,I.chi.last.coeFn_toLp] with z hz he hw
  change Resolvent.gradient A (A.setting.list A.setting.χ) z = _ at he
  simp only [Trace.rhs,knownTrace,linearTrace,actual,term,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.neg_apply,he,hw,pd_sum A hz,map_add,smul_add,neg_smul]
  abel

theorem mass_equation :
    Hodge.WeakTime s A.mass (knownMass A I + linearMass A I.Tζ (actual A I)) := by
  refine Sobolev.HasWeakDeriv.congr (Mass.equation A) EventuallyEq.rfl ?_
  rw [← Sharp.slab_open]
  filter_upwards [I.zeta.equation,I.chi.last.coeFn_toLp,I.zeta.last.coeFn_toLp] with z he hw hm
  simp only [Mass.rhs,knownMass,linearMass,actual,term,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.neg_apply,he,hw,hm,sub_add_cancel,map_add,smul_add,neg_smul]
  abel

end Curvature.Optical.Bootstrap.Joint
