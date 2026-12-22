import Curvature.Initial.Bounds.Geometry
import Curvature.Initial.Coercivity.Setting

/-!
# Removing the affine part at the cap centre

For `st:initial-coercivity:narrow-cap`, the auxiliary vector is
chosen for one spatial point only. The actual residual is defined
using the given phase and its canonical angular gradient. Its
value and first derivative vanish at the centre.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.NarrowCap
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart lift)
open Coercivity (velocity gradient size smallDisk)
open Inversion (Seed)
open Bounds (Φ)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

def Smooth (p : Seed) : Prop :=
  ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ p

def subtract (p : Seed) (x d : Space) (w : Sphere) := p (x,w) - ⟪d,w.val⟫

def AffineBound (p : Seed) (x : Space) (C : ℝ) : Prop :=
  ∃ d : Space, ∀ w : Sphere, ∀ j ≤ 2, size (subtract p x d) j w ≤ C

variable {ν : Sphere} (b : Frame ν) {p : Seed} (hp : Smooth p)
    {x d : Space} {C : ℝ}

def residual (b : Frame ν) (p : Seed) (x : Space) (v : Plane) :=
  p (x,chart b v) - ⟪Φ p ν x,CapArea.image b v⟫

theorem image_zero : CapArea.image b 0 = ν.val := by simp [CapArea.image]

theorem chart_zero : chart b 0 = ν := by
  apply Subtype.ext
  rw [CapArea.chart_apply b (mem_ball_self (by norm_num : (0:ℝ) < 2)),image_zero]

theorem perpendicular (u : planeAt ν) : ⟪ν.val,u.val⟫ = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← Angular.planeAt_eq]
  exact u.property

theorem center (p : Seed) (x : Space) (ν : Sphere) : ⟪Φ p ν x,ν.val⟫ = p (x,ν) := by
  rw [Φ,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
    real_inner_comm ν.val _,perpendicular]
  ring

theorem residual_zero (p : Seed) (x : Space) : residual b p x 0 = 0 := by
  rw [residual,image_zero,chart_zero,center,sub_self]

theorem affine_eq (p : Seed) (x d : Space) (v : Plane) (hv : v ∈ disk) :
    residual b p x v = (subtract p x d ∘ chart b) v - ⟪Φ p ν x - d,CapArea.image b v⟫ := by
  rw [residual,Function.comp_apply,subtract,CapArea.chart_apply b hv,inner_sub_left]
  ring

include hp

theorem angular (x : Space) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun w => p (x,w)) :=
  hp.comp (contMDiff_const.prodMk contMDiff_id)

theorem sub_smooth (x d : Space) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (subtract p x d) :=
  (angular hp x).sub ((innerSL ℝ d).contDiff.contMDiff.comp contMDiff_coe_sphere)

theorem smooth_residual (x : Space) : ContDiffOn ℝ ∞ (residual b p x) disk := by
  have hc := contMDiffOn_iff_contDiffOn.mp ((angular hp x).comp_contMDiffOn
    (CapArea.chart_smooth b))
  exact hc.sub ((innerSL ℝ (Φ p ν x)).contDiff.comp_contDiffOn (CapArea.smooth_image b))

theorem first_zero (x : Space) (v : Plane) : velocity (residual b p x) v 0 = 0 := by
  have h₀ : (0 : Plane) ∈ disk := mem_ball_self (by norm_num)
  let f := fun w => p (x,w)
  let L := innerSL ℝ (Φ p ν x)
  have hc : ContDiffOn ℝ ∞ (f ∘ chart b) disk :=
    contMDiffOn_iff_contDiffOn.mp ((angular hp x).comp_contMDiffOn (CapArea.chart_smooth b))
  have hd := ((CapArea.smooth_image b).contDiffAt (isOpen_ball.mem_nhds h₀)).differentiableAt
    (by simp)
  have hf := (hc.contDiffAt (isOpen_ball.mem_nhds h₀)).differentiableAt (by simp)
  have hh := Coercivity.chain_first b ((angular hp x).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) h₀ v
  change velocity ((f ∘ chart b) - L ∘ CapArea.image b) v 0 = 0
  rw [velocity,fderiv_sub hf (L.differentiableAt.comp _ hd),
    (L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,sub_apply,ContinuousLinearMap.comp_apply,
    CapArea.derivative_zero]
  change velocity (f ∘ chart b) v 0 - ⟪Φ p ν x,lift b v⟫ = 0
  rw [hh,image_zero,velocity,CapArea.derivative_zero,Φ,inner_add_left,real_inner_smul_left,
    CapArea.lift_orthogonal,mul_zero,zero_add]
  exact sub_eq_zero.mpr (Coercivity.gradient_pair f ν (b.repr.symm v)).symm

theorem difference_pair (x d : Space) (z : Plane) :
    ⟪Φ p ν x - d,lift b z⟫ = velocity (subtract p x d ∘ chart b) z 0 := by
  have h₀ : (0 : Plane) ∈ disk := mem_ball_self (by norm_num)
  let q := subtract p x d ∘ chart b
  let L := innerSL ℝ (Φ p ν x - d)
  have hc : ContDiffOn ℝ ∞ q disk :=
    contMDiffOn_iff_contDiffOn.mp ((sub_smooth hp x d).comp_contMDiffOn (CapArea.chart_smooth b))
  have hd := ((CapArea.smooth_image b).contDiffAt (isOpen_ball.mem_nhds h₀)).differentiableAt
    (by simp)
  have hf := (hc.contDiffAt (isOpen_ball.mem_nhds h₀)).differentiableAt (by simp)
  have he : residual b p x =ᶠ[𝓝 0] q - L ∘ CapArea.image b :=
    (isOpen_ball.eventually_mem h₀).mono fun v hv => affine_eq b p x d v hv
  have hz := first_zero b hp x z
  rw [velocity,he.fderiv_eq,fderiv_sub hf (L.differentiableAt.comp _ hd),
    (L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,sub_apply,ContinuousLinearMap.comp_apply,
    CapArea.derivative_zero] at hz
  exact (sub_eq_zero.mp hz).symm

include b in
theorem center_sub (h : ∀ w : Sphere, ∀ j ≤ 2, size (subtract p x d) j w ≤ C) :
    ‖Φ p ν x - d‖ ≤ 2*C := by
  let u := Φ p ν x - d
  let z := CapArea.drop b u
  have h₀ : (0 : Plane) ∈ disk := mem_ball_self (by norm_num)
  have hu : |CapArea.height ν u| ≤ C := by
    have hh := h ν 0 (by decide)
    simp only [size,Coercivity.square,Fintype.sum_subsingleton _ Fin.elim0,Coercivity.jet_zero,
      Real.sqrt_sq_eq_abs] at hh
    rw [CapArea.height,show u = Φ p ν x - d from rfl,inner_sub_left,center]
    exact hh
  have hz : ‖z‖ ≤ C := by
    have ht : ⟪u,lift b z⟫ = ‖z‖^2 := by
      have he : u = lift b z + CapArea.height ν u • ν.val := by unfold z; rw [CapArea.lift_drop,sub_add_cancel]
      refine (congrArg (fun y => ⟪y,lift b z⟫) he).trans ?_
      rw [inner_add_left,real_inner_smul_left,CapArea.lift_orthogonal,mul_zero,add_zero,
        real_inner_self_eq_norm_sq,CapArea.norm_lift]
    have he := difference_pair b hp x d z
    have hb := Coercivity.one_eval (subtract p x d) (Coercivity.tangent b h₀ z)
    rw [← Coercivity.first_jet b ((sub_smooth hp x d).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),← he] at hb
    have hn : ‖Coercivity.tangent b h₀ z‖ = ‖z‖ := by
      change ‖fderiv ℝ (CapArea.image b) 0 z‖ = _
      rw [CapArea.derivative_zero,CapArea.norm_lift]
    rw [hn,chart_zero,show Φ p ν x - d = u from rfl,ht,abs_of_nonneg (sq_nonneg _)] at hb
    have he' := hb.trans (mul_le_mul_of_nonneg_right (h ν 1 (by decide)) (norm_nonneg z))
    rcases (norm_nonneg z).eq_or_lt with hh | hh
    · exact hh.symm.trans_le ((abs_nonneg _).trans hu)
    exact le_of_mul_le_mul_right ((sq ‖z‖).symm.trans_le he') hh
  have he : u = lift b z + CapArea.height ν u • ν.val := by
    unfold z
    rw [CapArea.lift_drop,sub_add_cancel]
  change ‖u‖ ≤ _
  rw [he,two_mul]
  exact (norm_add_le ..).trans (add_le_add ((CapArea.norm_lift b z).trans_le hz)
    (by rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs]; exact hu))

end Curvature.Initial.NarrowCap
