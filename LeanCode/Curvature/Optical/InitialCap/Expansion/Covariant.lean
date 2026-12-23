import Curvature.Optical.InducedConnection.Chart
import Curvature.Optical.InitialCap.Expansion.FieldNorms

/-!
# The intrinsic derivative of the angular derivative of the normal

For Lemma `st:fd096-3:expansion`. The angular derivative of the normal is tangent to the sections.
In graph coordinates it is a vector field, and its Levi-Civita derivative for the induced metric
is the tangential part of the ambient derivative. This gives order one half with a multiple of the
size.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Inversion (Seed)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Sharp (X)
open Sharp.Frame (Word)
open Heat.Plane (Comparable)
open InducedConnection (project project_pair InChart)
open Bootstrap

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The Levi-Civita derivative of a vector field on a plane, with the vector slot lowered. -/
def connectionForm {K : ℝ} (P : Comparable K) (Y : X → X) (y : X) : Chart.Form X :=
  (P.g y).comp (fderiv ℝ Y y + (Chart.christoffel P.g y).flip (Y y))

theorem connectionForm_apply {K : ℝ} (P : Comparable K) (Y : X → X) (y a b : X) :
    connectionForm P Y y a b =
      P.g y (fderiv ℝ Y y a + Chart.christoffel P.g y a (Y y)) b := rfl

namespace Section
variable {u : Seed} {w : Sphere} {v : ℝ} (S : Section u w v)

/-- The tangent space of a section is the kernel of the differential of the phase. -/
theorem tangent_range (hu : ContMDiff (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ u) (y : Plane)
    (a : Ambient) : (∃ z, fderiv ℝ S.X y z = a) ↔ Dx u w (S.X y) a = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [S.X_fderiv,map_add,map_smul]
    exact S.slope_identity hu y z
  · intro ha
    have hn : Dx u w (S.X y) w.val ≠ 0 := by
      intro h₀
      refine S.X_regular y (ContinuousLinearMap.ext fun q => ?_)
      have hp : q - ⟪w.val,q⟫ • w.val ∈ planeAt w := by
        rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,
          inner_sub_right,real_inner_smul_right,sphere_inner,mul_one,sub_self]
      have hs := S.slope_identity hu y (S.L.symm ⟨_,hp⟩)
      rw [LinearIsometryEquiv.apply_symm_apply,h₀,mul_zero,add_zero] at hs
      change Dx u w (S.X y) (q - ⟪w.val,q⟫ • w.val) = 0 at hs
      rwa [map_sub,map_smul,h₀,smul_zero,sub_zero] at hs
    have hp : a - ⟪w.val,a⟫ • w.val ∈ planeAt w := by
      rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_sub_right,real_inner_smul_right,sphere_inner,mul_one,sub_self]
    refine ⟨S.L.symm ⟨_,hp⟩,?_⟩
    have hs := S.slope_identity hu y (S.L.symm ⟨_,hp⟩)
    rw [LinearIsometryEquiv.apply_symm_apply] at hs
    change Dx u w (S.X y) (a - ⟪w.val,a⟫ • w.val) + _ = 0 at hs
    rw [map_sub,map_smul,ha,zero_sub,smul_eq_mul,neg_add_eq_zero] at hs
    rw [S.X_fderiv,LinearIsometryEquiv.apply_symm_apply,← mul_right_cancel₀ hn hs]
    exact sub_add_cancel _ _

variable {K : ℝ} (P : Comparable K) (g : Field) (W : Ambient → Ambient)

/-- The tangential part of an ambient vector field along a section, in graph coordinates. -/
def planar (y : Plane) : Plane :=
  project (fderiv ℝ S.X y) (P.g y) (field g (S.X y)) (W (S.X y))

/-- The intrinsic derivative of the tangential part of an ambient vector field. -/
def covariant : Bootstrap.Field 2 := fun y =>
  FixedFace.bilinear (fun z => connectionForm P (S.planar P g W) z.2) (0,y)

end Section

namespace Family
variable {ι : Type*} (F : Family ι)

/-- The graph map of a section in the induced and the ambient metric. -/
theorem inChart (i : ι) :
    InChart (F.Y i) (F.P i).g (field (F.C i).g) univ univ where
  source := (F.P i).chart
  target := ⟨isOpen_univ,(field_smooth (F.C i).metric.smooth).contDiffOn,
    fun x _ => dot_symm (F.C i) (F.r i) x,fun x _ =>
      ((F.C i).phys (F.w i)).invertible (domain_all (F.C i) (F.r i) (F.w i) x)⟩
  smooth := (F.Y_smooth i).contDiffOn
  mapsTo := mapsTo_univ _ _
  metric _ _ _ _ := rfl

/-- The angular derivative of the normal in graph coordinates. -/
def omega (i : ι) (y : X) : X :=
  (F.S i).planar (F.P i) (F.C i).g (fun x => (F.C i).W (F.w i) x (F.e i)) y

theorem omega_tangent (i : ι) (y : X) : fderiv ℝ (F.Y i) y (F.omega i y) = F.V i y := by
  have hw := W_normal (F.C i) (F.r i) (F.w i) (F.Y i y) (F.e i)
  rw [dot_symm (F.C i) (F.r i),F.flat_eq,neg_eq_zero] at hw
  obtain ⟨z,hz⟩ := ((F.S i).tangent_range (F.C i).seed y (F.V i y)).mpr
    ((mul_eq_zero.mp hw).resolve_left (b_pos (F.C i) (F.r i) _ _).ne')
  have hp := (F.inChart i).project_tangent (mem_univ y) z
  have he : F.omega i y = z := by
    refine Eq.trans ?_ hp
    change project _ _ _ (F.V i y) = project _ _ _ (fderiv ℝ (F.S i).X y z)
    rw [hz]
    rfl
  rw [he]
  exact hz

theorem omega_smooth (i : ι) : ContDiff ℝ ∞ (F.omega i) :=
  (contDiffOn_univ.mp (F.inChart i).smooth_project).clm_apply (F.V_smooth i)

/-- The intrinsic derivative is the tangential part of the ambient one. -/
theorem omega_form (i : ι) (y a b : X) : connectionForm (F.P i) (F.omega i) y a b =
    F.lowered i y (fderiv ℝ (F.Y i) y a) (fderiv ℝ (F.Y i) y b) := by
  have h := (F.inChart i).vector_along (mem_univ y)
    ((F.omega_smooth i).differentiable (by simp) y) a
  have he : (fun y => fderiv ℝ (F.Y i) y (F.omega i y)) = F.V i := funext (F.omega_tangent i)
  have hi := ((F.C i).phys (F.w i)).invertible (domain_all (F.C i) (F.r i) (F.w i) (F.Y i y))
  rw [connectionForm_apply,h,project_pair ((F.P i).chart.invertible y (mem_univ y)),he,
    F.omega_tangent,F.V_fderiv,_root_.sub_apply,bend_apply]
  change field (F.C i).g (F.Y i y) (F.covariant i y a -
    ((F.C i).phys (F.w i)).Γ (F.Y i y) (fderiv ℝ (F.Y i) y a) (F.V i y) +
    ((F.C i).phys (F.w i)).Γ (F.Y i y) (fderiv ℝ (F.Y i) y a) (F.V i y)) _ = _
  rw [sub_add_cancel,covariant_apply]
  exact DFunLike.congr_fun (hi.self_apply_inverse _) _

/-- The intrinsic derivative of the angular derivative of the normal has order one half. -/
theorem tensor_DW : F.HalfTensor fun i => (F.S i).covariant (F.P i) (F.C i).g
    (fun x => (F.C i).W (F.w i) x (F.e i)) := by
  intro w
  refine ((F.half_lowered.apply' (F.tame_tangent (w 0)).coef).apply'
    (F.tame_tangent (w 1)).coef).congr fun i y => ?_
  refine (words_bilinear (Root.frame (F.P i) y)
    (fun z => connectionForm (F.P i) (F.omega i) z.2) (0,y) w).trans ?_
  rw [F.omega_form,(F.S i).tangent_eq,(F.S i).tangent_eq,F.frame_eq i,F.frame_eq i]
  rfl

end Family
end Curvature.Optical.InitialCap
