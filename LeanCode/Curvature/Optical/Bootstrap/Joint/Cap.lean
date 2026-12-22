import Curvature.Optical.Bootstrap.Joint.Cap.Initial
import Curvature.Optical.Bootstrap.Joint.Cap.Transfer
import Curvature.Optical.Bootstrap.Joint.Trace
import Curvature.Optical.Bootstrap.Mass.Time

/-!
# Scalar and covector heat estimates after the joint iteration

For `st:fd112-2:mass`, the iteration uses the scalar mass itself.
The geometric heat operator acts on the identical one-entry list.
Keep the specified values on all slices, including the caps, while
using the open strip for joint measurability of the mass.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace)
open Heat (Profiles)
open Massive (heatCost)
open Massive.EnergyProduct (restrict)
open Resolvent (mixed)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

namespace Cap

def scalarWords : ℝ →L[ℝ] ListSpace 0 :=
  LinearMap.toContinuousLinearMap {
    toFun a := WithLp.toLp 2 fun _ => a
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem scalarWords_le : ‖scalarWords‖ ≤ 1 := by
  refine scalarWords.opNorm_le_bound zero_le_one fun a => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]
  exact le_rfl

theorem scalar_list (f : PlaneEvent → ℝ) :
    A.setting.list (scalarField f) = scalarWords ∘ f := by
  refine funext fun z => PiLp.ext fun w => ?_
  have hw : w = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [hw]
  exact scalar_entry A f z

end Cap

theorem mass_list_path (hm : ClassicalPath (s := s) A.mass) :
    ClassicalPath (s := s) (A.setting.list (scalarField A.mass)) := by
  rw [Cap.scalar_list]
  exact hm.map Cap.scalarWords

theorem w_heat (hw : ClassicalPath (s := s) (A.setting.list A.w)) :
    mixed C s (A.setting.list A.w) ≤ A.besov (A.setting.list A.w) ∧
    A.comparison.B0 p (restrict s (A.setting.list A.w)) ≤
      ENNReal.ofReal (heatCost (massiveCost K₀) 1 p) * A.besov (A.setting.list A.w) := by
  have hh : AEStronglyMeasurable (A.setting.list A.w) (slab s) := by
    rw [Sharp.slab_closed]
    exact (Trace.w_smooth A).continuousOn.aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  exact Cap.transfer A (ContinuousLinearMap.id ℝ (ListSpace 1)) ContinuousLinearMap.norm_id_le hh hw

theorem mass_heat (hm : ClassicalPath (s := s) A.mass) :
    mixed C s A.mass ≤ A.besov A.mass ∧
    A.comparison.B0 p (restrict s (A.setting.list (scalarField A.mass))) ≤
      ENNReal.ofReal (heatCost (massiveCost K₀) 0 p) * A.besov A.mass := by
  have hh : AEStronglyMeasurable A.mass (slab s) := by
    rw [Sharp.slab_open]
    have hc : ContinuousOn A.mass (Sharp.openSlab s) :=
      fun _ hz => (A.mass_regular hz).1.continuousAt.continuousWithinAt
    exact hc.aestronglyMeasurable (Sharp.openSlab s).isOpen.measurableSet
  rw [Cap.scalar_list]
  exact Cap.transfer A Cap.scalarWords Cap.scalarWords_le hh hm

end Curvature.Optical.Bootstrap.Joint
