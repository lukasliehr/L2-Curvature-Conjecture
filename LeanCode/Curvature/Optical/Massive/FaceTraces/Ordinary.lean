import Curvature.Optical.Massive.FaceTraces.Data
import Curvature.Optical.Massive.Slice.Negative
import Curvature.Optical.Massive.Continuous

/-!
# Ordinary shift in a fixed moving frame

The pivot shift is exactly contraction of the fixed-space gradient
plus the imaginary multiple of the inclusion. All changes of area
preserve the same spatial representative.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X)
open Sobolev (L2Class Hs Gradient)
open Slice (half)
open Graph (read Models)
open Heat.Parameter (Time)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C s : ℝ} {D : Block W}
    {P : Small C₀ h η} (M : Models D P C)

def B : H W ≃L[ℂ] V W :=
  (Hs.zeroEquiv 2 W).symm.toContinuousLinearEquiv.trans M.plus.e.symm

def grad : V W →L[ℂ] H (G W) :=
  (Hs.zeroEquiv 2 (G W)).toContinuousLinearEquiv.toContinuousLinearMap.comp M.gradient.out

theorem B_apply (v : H W) :
    B M v = M.plus.e.symm ((Hs.zeroEquiv 2 W).symm v) := rfl

theorem B_bound (v : H W) : ‖B M v‖ ≤ 2 * ‖v‖ :=
  (M.plus.e.symm.toContinuousLinearMap.le_of_opNorm_le M.plus.inverse _).trans_eq
    (congrArg (2 * ·) ((Hs.zeroEquiv 2 W).symm.norm_map v))

theorem grad_B (v : H W) : grad M (B M v) = M.R₀ v := rfl

theorem grad_read (u : V W) :
    read P (D.gradient₁ P.toPlane (M.gradient.graphMap u)) = grad M u := by
  rw [← Graph.zero_read,M.gradient.graph_gradient,Hs.physical_zero]
  rfl

theorem shift_apply (hd : D.Clifford) (u : V W) :
    (B M).symm u = D.A.compLpL 2 volume (grad M u) +
      Complex.I • Hs.physical zero_le_one u := by
  let v := M.gradient.graphMap u
  have he : M.plus.area.symm (Graph.operator D P v +
      Complex.I • D.include₁ P.toPlane v) = u := (M.lift hd).apply_symm_apply u
  have he' : (B M).symm u = read P (Graph.operator D P v +
      Complex.I • D.include₁ P.toPlane v) := by
    have hh := congrArg (B M).symm he.symm
    refine hh.trans ?_
    change (B M).symm (B M (read P _)) = _
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  rw [he',map_add,map_smul,show D.include₁ P.toPlane v = _ from M.gradient.graphMap_value u,
    Graph.write_read]
  congr 1
  let w := D.gradient₁ P.toPlane v
  have hh : read P w = grad M u := grad_read M u
  rw [← hh]
  apply Lp.ext
  exact (Graph.read_ae P _).trans (EventuallyEq.trans
    (P.plane.ae_iff.mp (D.A.coeFn_compLpL w)) (EventuallyEq.trans
      ((Graph.read_ae P w).symm.fun_comp D.A) (D.A.coeFn_compLpL _).symm))

theorem B_strong (F : Family C₀ h η s) (M : ∀ t, Models D (F.slice t) C) :
    Strong (fun t => (B (M t)).toContinuousLinearMap) 2 := by
  have hh := ContinuousInverse.inverse (ContinuousInverse.Coefficients.family F)
    le_rfl zero_le_one (fun t => (M t).plus)
  exact ⟨by norm_num,fun t => (B (M t)).toContinuousLinearMap.opNorm_le_bound
    (by norm_num) (B_bound (M t)),fun v => hh.continuous ((Hs.zeroEquiv 2 W).symm v)⟩

theorem grad_strong (F : Family C₀ h η s) (M : ∀ t, Models D (F.slice t) C) (hC : 0 ≤ C) :
    Strong (fun t => grad (M t)) (2*C) := by
  have hh := ContinuousInverse.gradient (ContinuousInverse.Coefficients.family F)
    le_rfl zero_le_one hC (fun t => (M t).gradient)
  refine ⟨hh.nonneg,fun t => (grad (M t)).opNorm_le_bound hh.nonneg fun u => ?_,fun u =>
    (Hs.zeroEquiv 2 (G W)).continuous.comp (hh.continuous u)⟩
  exact ((Hs.zeroEquiv 2 (G W)).norm_map _).trans_le (hh.bound t u)

end Curvature.Optical.Massive.FaceTraces
