import Curvature.Optical.Massive.Data.Blocks
import Curvature.Optical.Massive.EnergySpace.Exhaustion

/-!
# The actual moving component correction

For `st:fm110-2:energy-space`, read the connection on all slots
in the real parallel component lists. The derivative index is the
Cartesian direction. On the closed slab, the correction is a continuous
matrix with a uniform L⁴ bound depending only on the comparison
constant and the number of slots.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sharp.Euclidean (SliceGradient)
open Sobolev (L2Class Hs Gradient axis HasWeakDeriv HasWeakGradient)
open Heat.Parameter (Time)

variable {s C₀ h η K : ℝ} (F : Family C₀ h η s) (r : ℕ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def clock (t : ℝ) : Time s :=
  if ht : t ∈ Icc 0 s then ⟨t,ht⟩ else ⟨0,left_mem_Icc.mpr F.time.1.le⟩

theorem clock_eq (t : Time s) : clock F t = t := by
  rw [clock,dif_pos t.property]

theorem clock_continuous : Continuous (fun z : Strip s => (clock F z.val.1,z.val.2)) := by
  refine Continuous.prodMk ?_ continuous_subtype_val.snd
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  refine continuous_subtype_val.fst.congr ?_
  intro z
  exact congrArg Subtype.val (clock_eq F ⟨z.val.1,z.property.1⟩).symm

def matrix (L : Leaf K) (x : X) : ListSpace r →L[ℝ] Gradient 2 (ListSpace r) :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => L.coefficients r x u (axis i)
    map_add' u v := PiLp.ext fun i => by
      change L.coefficients r x (u+v) (axis i) = _ + _
      rw [map_add,add_apply]
      rfl
    map_smul' c u := PiLp.ext fun i => by
      change L.coefficients r x (c • u) (axis i) = _
      rw [map_smul,smul_apply]
      rfl }

theorem matrix_apply (L : Leaf K) (x : X) (u : ListSpace r) (i : Fin 2) :
    matrix r L x u i = L.correction x (axis i) u := rfl

theorem matrix_continuous :
    ContinuousOn (fun z : Base => matrix r (F.leaf (clock F z.1)) z.2) (Strip s) := by
  refine continuousOn_clm_apply.mpr fun u => continuousOn_iff_continuous_restrict.mpr ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun w => ?_))
  change Continuous (fun z : Strip s => matrix r (F.leaf (clock F z.val.1)) z.val.2 u i w)
  simp only [matrix_apply,Leaf.correction,Sharp.Frame.Slot.action_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    ((F.joint.omega (axis i) _ _).comp (clock_continuous F)).mul continuous_const

def scale (K : ℝ) (r : ℕ) := √2 * r * √K

theorem matrix_bound (L : Leaf K) (x : X) :
    ‖matrix r L x‖ ≤ scale K r * L.length x := by
  have hn := L.length_nonneg x
  exact ContinuousLinearMap.opNorm_le_bound _ (by unfold scale; positivity)
    (fun u => L.change_bound (fun _ => u) x)

theorem matrix_four (L : Leaf K) :
    eLpNorm (matrix r L) 4 volume ≤ ENNReal.ofReal (scale K r * K) := by
  rw [ENNReal.ofReal_mul (by unfold scale; positivity)]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (g := L.length) (.of_forall fun x => ?_) 4) (mul_le_mul_right L.bound _)
  rw [Real.norm_of_nonneg (L.length_nonneg x)]
  exact matrix_bound r L x

def shift : Shift s (scale (4*C₀) r * (4*C₀)) (ListSpace r) where
  B z := matrix r (F.leaf (clock F z.1)) z.2
  continuous := matrix_continuous F r
  four t _ := matrix_four r (F.leaf (clock F t))

theorem shift_apply (t : Time s) (x : X) (u : ListSpace r) (i : Fin 2) :
    (shift F r).B (t,x) u i = (F.leaf t).correction x (axis i) u := by
  change matrix r (F.leaf (clock F t)) x u i = _
  rw [clock_eq]
  rfl

end Curvature.Optical.Massive.EnergySpace
