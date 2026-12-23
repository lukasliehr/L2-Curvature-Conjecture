import Curvature.Optical.Cylinder.Basic
import Curvature.Optical.FixedFace.Joint

/-!
# The null vectors of the phase on the manifold

For `st:fm109-2:fixed-face-data`. The function `u = -U` on the manifold with time faces has the
slice gradient `-∇U`. Hence its null lapse, spatial normal and null generator in the convention
of the cylinder are `b`, `V` and `L = T + V`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Heat.Plane (X)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {z : ChartPoint}

theorem T_pair (z Y : ChartPoint) : B.metric z (B.T z) Y = -(B.n z * Y.1) := by
  rw [B.normal z Y,neg_mul]

theorem T_unit (hz : z ∈ Lapse.slab S) : B.metric z (B.T z) (B.T z) = -1 := by
  rw [B.normal z,Lapse.Fields.T,neg_mul,mul_inv_cancel₀ (B.n_pos hz).ne']

theorem slice_metric (z : ChartPoint) (v w : ChartSpace) : B.metric z (0,v) (0,w) = B.g z v w := by
  simp [Lapse.Fields.metric_apply]

theorem T_slice (z : ChartPoint) (v : ChartSpace) : B.metric z (B.T z) (0,v) = 0 := by
  simp [B.normal z]

theorem slice_T (z : ChartPoint) (v : ChartSpace) : B.metric z (0,v) (B.T z) = 0 := by
  simp [Lapse.Fields.metric_apply,Lapse.Fields.T]

/-- The differential of U on the slab. -/
def dU (z : ChartPoint) : ChartPoint →L[ℝ] ℝ := fderivWithin ℝ C.U (Lapse.slab S) z

theorem neg_deriv (hz : z ∈ Lapse.slab S) :
    fderivWithin ℝ (fun z => -C.U z) (product B).slab z = -C.dU z :=
  fderivWithin_fun_neg (B.unique _ hz)

theorem grad_pair (hz : z ∈ Lapse.slab S) (v : ChartSpace) :
    B.g z (grad B C.U z) v = C.dU z (0,v) := by
  have hi : (B.g z).IsInvertible := by
    have h := (product B).h_invertible (p := z) hz
    rwa [product_h] at h
  have hd := ((product B).slice_deriv (C.U_diff hz) hz).fderiv
  rw [grad,hi.self_apply_inverse,hd]
  rfl

theorem length_pos (hz : z ∈ Lapse.slab S) : 0 < length B z (grad B C.U z) := by
  have h := C.negative z hz
  rw [C.optical z hz] at h
  linarith

theorem b_pos (hz : z ∈ Lapse.slab S) : 0 < b B C.U z := inv_pos.mpr (C.length_pos hz)

theorem length_sq (hz : z ∈ Lapse.slab S) (v : ChartSpace) : length B z v ^ 2 = B.g z v v :=
  Real.sq_sqrt (B.nonneg hz v)

theorem V_unit (hz : z ∈ Lapse.slab S) : B.g z (V B C.U z) (V B C.U z) = 1 := by
  have h := C.length_pos hz
  rw [V,map_smul,map_smul,smul_apply,← length_sq hz,smul_eq_mul,smul_eq_mul,b]
  field_simp

theorem V_pair (hz : z ∈ Lapse.slab S) (v : ChartSpace) :
    B.g z (V B C.U z) v = b B C.U z * C.dU z (0,v) := by
  rw [V,map_smul,smul_apply,C.grad_pair hz,smul_eq_mul]

/-- The function `u = -U` on the manifold. -/
def u (q : Carrier B) : ℝ := -C.U (incl q)

theorem u_smooth : SmoothScalar A C.u :=
  smooth_scalar (J := (product B).domain) (F := fun z => -C.U z) fun z hz =>
    (C.smooth_U z hz).postcomp hz isOpen_univ (mem_univ _) contDiff_neg.contDiffOn

variable (q : Carrier B)

theorem u_deriv (v : TangentSpace A q) : mvfderiv A C.u q v = -C.dU (incl q) (dι q v) := by
  have hz := mem_slab q
  have h := Product.restrict_deriv (P := product B) (q := q) (F := fun z => -C.U z)
    (C.U_diff hz).neg v
  rw [C.neg_deriv hz] at h
  exact h

theorem u_normal : mvfderiv A C.u q (normal A (metric B) (clock B) q) =
    length B (incl q) (grad B C.U (incl q)) := by
  rw [u_deriv,normal_eq]
  have h := C.optical _ (mem_slab q)
  change C.dU (incl q) (B.T (incl q)) = _ at h
  rw [h,neg_neg]

theorem sliceGradient_eq : dι q (Coarea.sliceGradient A (metric B) (clock B) C.u q) =
    (0,-grad B C.U (incl q)) := by
  have hz := mem_slab q
  have hn := (B.n_pos hz).ne'
  have h : dι q (gradient A (metric B) C.u q) =
      -(length B (incl q) (grad B C.U (incl q))) • B.T (incl q) +
        (0,-grad B C.U (incl q)) := by
    refine Product.restrict_gradient (P := product B) (q := q) (F := fun z => -C.U z)
      (C.U_diff hz).neg fun Y => ?_
    have hY : Y = (B.n (incl q) * Y.1) • B.T (incl q) + (0,Y.2) := by
      refine Prod.ext ?_ ?_
      · simp only [Lapse.Fields.T,Prod.fst_add,Prod.smul_fst,smul_eq_mul,add_zero]
        field_simp
      · simp [Lapse.Fields.T]
    have hT : C.dU (incl q) (B.T (incl q)) = -length B (incl q) (grad B C.U (incl q)) :=
      C.optical _ hz
    rw [product_metric,C.neg_deriv hz]
    change _ = -C.dU (incl q) Y
    conv_rhs => rw [hY,map_add,map_smul,hT,← C.grad_pair hz]
    rw [map_add,map_smul,add_apply,smul_apply,T_pair]
    have hs : B.metric (incl q) (0,-grad B C.U (incl q)) Y =
        -B.g (incl q) (grad B C.U (incl q)) Y.2 := by simp [Lapse.Fields.metric_apply]
    rw [hs]
    simp only [smul_eq_mul]
    ring
  rw [Coarea.sliceGradient,map_add,map_smul,h,u_normal,normal_eq,neg_smul]
  abel

theorem b_cylinder : Cylinder.b A (metric B) (clock B) C.u q = b B C.U (incl q) := by
  rw [Cylinder.b,metric_apply,sliceGradient_eq,slice_metric,map_neg,map_neg,neg_apply,neg_neg]
  rfl

theorem N_cylinder : dι q (Cylinder.N A (metric B) (clock B) C.u q) = (0,V B C.U (incl q)) := by
  rw [Cylinder.N,map_smul,sliceGradient_eq,b_cylinder,V]
  ext1 <;> simp

theorem L_cylinder : dι q (Cylinder.L A (metric B) (clock B) C.u q) = L B C.U (incl q) := by
  rw [Cylinder.L,map_add,normal_eq,N_cylinder,L]

theorem Lbar_cylinder : dι q (Cylinder.B A (metric B) (clock B) C.u q) =
    Lbar B C.U (incl q) := by
  rw [Cylinder.B,map_sub,normal_eq,N_cylinder,Lbar]

theorem optical_cylinder : mvfderiv A C.u q (normal A (metric B) (clock B) q) =
    (Cylinder.b A (metric B) (clock B) C.u q)⁻¹ := by
  rw [u_normal,b_cylinder,b,inv_inv]

end Curvature.Optical.FixedFace.Charts
