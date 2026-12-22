import Curvature.Optical.Bootstrap.Resolvent.Optical.Trace
import Curvature.Optical.Bootstrap.Resolvent.Comparison.Words
import Curvature.Optical.Bootstrap.Resolvent.Products.Linear

/-!
# Scalar defect inputs to the weighted ray estimate

Step 1 of `st:fd112-2:scalar`. The rank-zero component is the given
real scalar, and the slot isometry reads the covector identity with
the derivative index first. This transports the primitive and error
without changing the real component energies or the ray norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff slab Q)
open Sharp.Frame (ListSpace Word)
open Sharp.Euclidean (energy)
open Heat (Profiles)
open Sobolev (Gradient)
open Resolvent (mixed gradientWords scalar_entry energy_isometry mixed_map)
open Massive.FaceTraces.Inputs (row)
open Massive.Commutator (list_smooth)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

def defect : PlaneEvent → ListSpace 0 := A.setting.list (scalarField A.setting.defect)

def defectSlot : ListSpace 1 →L[ℝ] Gradient 2 (ListSpace 0) :=
  (gradientWords 0).symm.toContinuousLinearEquiv.toContinuousLinearMap

def defectP := defectSlot ∘ A.setting.list A.setting.Pd

def defectG := defectSlot ∘ A.setting.list A.setting.Gd

theorem defect_smooth : ContDiffOn ℝ ∞ (defect A) (Planar.strip s) :=
  list_smooth A.setting A.defect_smooth

theorem defect_eq : Q s (defect A) = Q s A.setting.defect := by
  have he (z : PlaneEvent) : ‖defect A z‖ = ‖A.setting.defect z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(defect A z : ListSpace 0)‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]
    have hh (i : Word 0) : defect A z i = A.setting.defect z :=
      (congrArg (fun w => defect A z w) (Subsingleton.elim i Fin.elim0)).trans
        (scalar_entry A A.setting.defect z)
    exact congrArg (fun x : ℝ => ‖x‖^2) (hh _)
  unfold Q Sharp.xt
  exact eLpNorm_congr_ae (.of_forall fun _ => eLpNorm_congr_norm_ae (.of_forall fun _ => he _))

theorem defect_entry {z : PlaneEvent} (hz : z ∈ Planar.strip s) (i : Word 1) :
    Resolvent.gradient A (defect A) z (i 0) Fin.elim0 =
      A.setting.list (Hodge.Geometry.dP (A.setting.n * A.setting.defect)) z i := by
  let f (x : X) := (A.setting.n • defect A) (z.1,x)
  let T : ListSpace 0 →L[ℝ] ℝ := EuclideanSpace.proj Fin.elim0
  have hf : ContDiff ℝ ∞ f :=
    CutTrace.smooth_slice (A.setting.n_smooth.smul (defect_smooth A)) hz.1
  have ht : T ∘ f = fun x => (A.setting.n * A.setting.defect) (z.1,x) := by
    funext x
    exact congrArg (A.setting.n (z.1,x) * ·) (scalar_entry A A.setting.defect (z.1,x))
  have hd := (T.hasFDerivAt.comp z.2
    (hf.differentiable (by simp) z.2).hasFDerivAt).fderiv
  rw [ht] at hd
  change row A.setting (A.setting.n • defect A) (i 0) z Fin.elim0 = _
  letI : IsEmpty (Fin (0+0)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [row,PiLp.sub_apply,Hodge.Components.action_apply,Finset.sum_of_isEmpty,sub_zero,
    Hodge.Setting.list,Defect.one]
  change T (fderiv ℝ f z.2 (A.setting.e z.1 z.2 (i 0))) =
    Tensor.oneFormEquiv X (BroadFace.Chart.dP (A.setting.n * A.setting.defect) z)
      (A.setting.e z.1 z.2 (i 0))
  rw [BroadFace.Chart.dP_apply,hd,ContinuousLinearMap.comp_apply]

theorem defect_gradient {z : PlaneEvent} (hz : z ∈ Planar.strip s) :
    Resolvent.gradient A (defect A) z =
      defectSlot (A.setting.list (A.setting.Dt A.setting.Pd) z) + defectG A z := by
  have he : gradientWords 0 (Resolvent.gradient A (defect A) z) =
      A.setting.list (Hodge.Geometry.dP (A.setting.n * A.setting.defect)) z := by
    apply PiLp.ext
    intro i
    change Resolvent.gradient A (defect A) z (i 0) (Fin.tail i) = _
    rw [Subsingleton.elim (Fin.tail i) Fin.elim0]
    exact defect_entry A hz i
  have h := congrArg defectSlot he
  rw [Hodge.Setting.list,A.d_gradient.1 z hz,map_add,map_add] at h
  exact ((gradientWords 0).symm_apply_apply _).symm.trans h

theorem defect_weak :
    Hodge.WeakTime s (defectP A) (Resolvent.gradient A (defect A) - defectG A) := by
  have ht := Energy.time_weak A.setting A.planar (fun _ _ => rfl) (fun _ _ => rfl) A.Pd_smooth
  refine Sobolev.HasWeakDeriv.congr (ht.postcomp defectSlot) EventuallyEq.rfl ?_
  rw [← Sharp.slab_open]
  filter_upwards [RaySup.mem_strip s] with z hz
  rw [Pi.sub_apply,defect_gradient A hz,add_sub_cancel_right]
  rfl

theorem defect_energy : energy s (defect A) ≤ ENNReal.ofReal (Low.flat K₀ 0 * η) :=
  A.flat_size A.defect_smooth A.defect

theorem defectP_energy : energy s (defectP A) ≤ ENNReal.ofReal (Low.vCost K₀ * η) :=
  (energy_isometry (s := s) (gradientWords 0).symm (A.setting.list A.setting.Pd)).trans_le A.Pd_flat

theorem defectG_mixed : mixed C s (defectG A) ≤ ENNReal.ofReal (Defect.errorCost K₀ * η) := by
  have h : ‖defectSlot‖ ≤ 1 := defectSlot.opNorm_le_bound zero_le_one fun v =>
    ((gradientWords 0).symm.norm_map v).trans_le (one_mul _).symm.le
  exact (mixed_map C s defectSlot _).trans
    ((mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr h)).trans A.Gd_bound)

def defectCost (K₀ : ℝ) := Low.flat K₀ 0 + Low.vCost K₀ + |Defect.errorCost K₀|

theorem defectCost_pos (K₀ : ℝ) : 0 < defectCost K₀ :=
  add_pos_of_pos_of_nonneg (add_pos (Low.flat_pos K₀ _) (Low.vCost_pos K₀)) (abs_nonneg _)

theorem defect_bound : energy s (defect A) + energy s (defectP A) + mixed C s (defectG A) ≤
    ENNReal.ofReal (defectCost K₀ * η) := by
  have hf := Low.flat_pos K₀ 0
  have hv := Low.vCost_pos K₀
  have hη := A.positive
  rw [defectCost,add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (add_le_add (defect_energy A) (defectP_energy A))
    ((defectG_mixed A).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_abs_self _) hη.le)))

end Curvature.Optical.Bootstrap.Scalar
