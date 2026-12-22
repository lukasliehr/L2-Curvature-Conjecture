import Curvature.Initial.CapIncrements.Normal
import Curvature.Initial.CapIncrements.Chain
import Curvature.Initial.NarrowCap.Phase

/-!
# Chordal coordinates for the normal

Both partials are controlled on the unscaled disk first. Rescaling
then gains a factor of the cap scale for each derivative.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapIncrements
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart frame)
open Coercivity (velocity size smallDisk)
open DiagonalCaps (Geometry Caps)
open StructuredSymbol (Pair)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {ν : Sphere}

def omega (A : Caps) (b : Frame ν) (z : Plane) := chart b (A.scale • z)

theorem scale_le (A : Caps) : A.scale ≤ 1 := by
  have hh : A.c * A.scale ≤ 1/4 := A.small
  linarith [le_mul_of_one_le_left A.scale_pos.le A.radius]

theorem scale_mem (A : Caps) {z : Plane} (hz : z ∈ closedBall (0:Plane) A.c) :
    A.scale • z ∈ smallDisk := by
  rw [smallDisk,mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg A.scale_pos.le,mul_comm]
  exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) A.scale_pos.le).trans
    (A.small.trans (by linarith [Real.pi_gt_three]))

theorem omega_mem (A : Caps) (b : Frame ν) {z : Plane} (hz : z ∈ closedBall (0:Plane) A.c) :
    omega A b z ∈ A.cap ν := by
  rw [A.mem_cap,omega,CapArea.chart_radius b (Coercivity.disk_subset (scale_mem A hz)),
    norm_smul,Real.norm_of_nonneg A.scale_pos.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) A.scale_pos.le

theorem omega_image (A : Caps) (b : Frame ν) :
    omega A b '' closedBall (0:Plane) A.c = A.cap ν := by
  refine Subset.antisymm (image_subset_iff.mpr (fun z hz => omega_mem A b hz)) ?_
  intro w hw
  rw [A.mem_cap] at hw
  have hn : w ≠ -ν := by
    rintro rfl
    change ‖-ν.val - ν.val‖ ≤ _ at hw
    rw [← neg_add',norm_neg,← two_smul ℝ,norm_smul,norm_eq_of_mem_sphere,
      Real.norm_of_nonneg (by norm_num)] at hw
    linarith [show A.c * A.scale ≤ 1/4 from A.small]
  refine ⟨A.scale⁻¹ • CapArea.inverse b w.val,?_,?_⟩
  · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr A.scale_pos.le),
      inv_mul_le_iff₀ A.scale_pos,← CapArea.chart_radius b (CapArea.inverse_mem b hn),
      CapArea.right_inv b hn,mul_comm]
    exact hw
  rw [omega,smul_inv_smul₀ A.scale_pos.ne',CapArea.right_inv b hn]

def normalCost (C₁ : ℝ) := 3 * (Coercivity.coordinate_bounds.choose * (4*C₁))

theorem normalCost_ge {C₁ : ℝ} (hc : 1 ≤ C₁) : 2 ≤ normalCost C₁ := by
  unfold normalCost
  nlinarith [Coercivity.coordinate_bounds.choose_spec.1]

variable (P : Pair) (h : CapTests.NormalHessian P.G P.C₁) (x : Space)
include h in
theorem unscaled (b : Frame ν) :
    Bound (π/2) (normalCost P.C₁) (fun z => P.G.N (chart b z) x) := by
  let V := fun z => P.G.N (chart b z) x
  have hs (z : Plane) (hz : z ∈ smallDisk) : ContDiffAt ℝ ∞ V z :=
    (contMDiffOn_iff_contDiffOn.mp ((normal_smooth P x).comp_contMDiffOn
      (CapArea.chart_smooth b))).contDiffAt (isOpen_ball.mem_nhds (Coercivity.disk_subset hz))
  have hi {z : Plane} (hz : z ∈ smallDisk) (j : Fin 3) :=
    Coercivity.coordinate_bounds.choose_spec.2 b _ ((component_smooth P x j).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) z hz
  have hl := zero_le_one.trans Coercivity.coordinate_bounds.choose_spec.1
  refine ⟨hs,fun z _ => (norm_normal P.G x _).trans (normalCost_ge P.C₁_ge),?_,?_⟩
  · intro z hz i
    refine norm_coord (M := Coercivity.coordinate_bounds.choose * (4*P.C₁)) fun j => ?_
    change |(EuclideanSpace.proj j : Space →L[ℝ] ℝ) (velocity V (axis i) z)| ≤ _
    rw [← composition_first (hs z hz)]
    exact ((hi hz j).1 i).trans (mul_le_mul_of_nonneg_left
      ((component_first P x _ j).trans (by linarith [P.C₁_ge])) hl)
  intro z hz i k
  refine norm_coord (M := Coercivity.coordinate_bounds.choose * (4*P.C₁)) fun j => ?_
  change |(EuclideanSpace.proj j : Space →L[ℝ] ℝ)
    (velocity (velocity V (axis k)) (axis i) z)| ≤ _
  rw [← composition_second (hs z hz)]
  exact ((hi hz j).2 i k).trans (mul_le_mul_of_nonneg_left
    ((add_le_add (component_first P x _ j) (h x _ j)).trans_eq (by ring)) hl)

theorem Bound.rescale {u : Plane → Space} {C K : ℝ} (hu : Bound (π/2) C u)
    (A : Caps) (L : Space →L[ℝ] Space) (c : Space)
    (ht : ∀ a, A.scale * ‖L a‖ ≤ ‖a‖) (hc : C ≤ K)
    (hv : ∀ z ∈ closedBall (0:Plane) A.c, ‖L (u (A.scale • z)) + c‖ ≤ K) :
    Bound A.c K (fun z => L (u (A.scale • z)) + c) := by
  have hs {z} (hz : z ∈ closedBall (0:Plane) A.c) := hu.smooth _ (scale_mem A hz)
  refine ⟨fun z hz => (L.contDiff.contDiffAt.comp z
    ((hs hz).comp z (contDiffAt_id.const_smul A.scale))).add contDiffAt_const,hv,?_,?_⟩
  · intro z hz i
    rw [affine_first ((hs hz).differentiableAt (by simp)),norm_smul,
      Real.norm_of_nonneg A.scale_pos.le]
    exact (ht _).trans ((hu.first _ (scale_mem A hz) i).trans hc)
  intro z hz i j
  rw [affine_second (hs hz),norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (show A.scale^2 ≤ A.scale by rw [sq]; exact mul_le_of_le_one_left A.scale_pos.le (scale_le A))
    (norm_nonneg _)).trans ((ht _).trans ((hu.second _ (scale_mem A hz) i j).trans hc))

include h in
theorem normal_bound (b : Frame ν) :
    Bound P.caps.c (normalCost P.C₁) (fun z => P.G.N (omega P.caps b z) x) := by
  simpa only [ContinuousLinearMap.id_apply,add_zero,omega] using!
    (unscaled P h x b).rescale P.caps (ContinuousLinearMap.id ℝ Space) 0
      (fun a => mul_le_of_le_one_left (norm_nonneg a) (scale_le P.caps)) le_rfl
      (fun z hz => by rw [add_zero]; exact (unscaled P h x b).value _ (scale_mem P.caps hz))

end Curvature.Initial.CapIncrements
