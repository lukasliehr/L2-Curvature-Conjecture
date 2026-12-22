import Curvature.Initial.SeedChart.Basic
import Curvature.Optical.PreparedInitial.Exterior

/-!
# The scalar product gives the identity chart

At fixed direction the Riesz isometry is constant in space.
This yields the exact derivative formula for the chart, hence
also for its perturbation from the Cartesian identity.
-/

open Filter Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SeedChart
open Angular (Sphere planeAt identifyPlane tangentIncl)
open Parabolic.Graph (Ambient)
open SelectedAngular (Seed globalSize mixed mixedSize)
open Bounds (Φ deviation)
open Optical (Dx angular)
open Inversion (flat flat_smooth_phase)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


theorem flat_angular (w : Sphere) (x : Ambient) (v : planeAt w) :
    angular flat w x v = ⟪x,v.val⟫ :=
  Optical.PreparedInitial.angular_exterior (u := flat) (K := ∅)
    (fun _ _ _ => rfl) (notMem_empty x) w v

theorem flat_gradient (w : Sphere) (x : Ambient) :
    (InnerProductSpace.toDual ℝ (planeAt w)).symm (angular flat w x) = CapArea.project w x := by
  apply (InnerProductSpace.toDual ℝ (planeAt w)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  have ho : ⟪w.val,v.val⟫ = 0 := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← Angular.planeAt_eq]
    exact v.property
  rw [flat_angular]
  exact (Coercivity.projected_pair ho x).symm

theorem flat_chart (w : Sphere) : Φ flat w = id := by
  funext x
  rw [chart_formula flat_smooth_phase]
  change ⟪x,w.val⟫ • w.val +
    ((InnerProductSpace.toDual ℝ (planeAt w)).symm (angular flat w x)).val = x
  rw [flat_gradient,Coercivity.project_apply,real_inner_comm,add_sub_cancel]

variable {u : Seed} {b : ℝ} (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
    (hb : b ∈ Icc (0:ℝ) (1/8))
    (h : globalSize (deviation u) ≤ ENNReal.ofReal b)
include hs

theorem deviation_smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (deviation u) :=
  hs.sub flat_smooth_phase

theorem angular_deviation (w : Sphere) (x : Ambient) :
    angular (deviation u) w x = angular u w x - angular flat w x := by
  ext v
  obtain ⟨y,rfl⟩ := (identifyPlane w).surjective v
  rw [sub_apply,Optical.angular_apply,Optical.angular_apply,Optical.angular_apply]
  exact DFunLike.congr_fun (mfderiv_sub
    ((angular_smooth hs x) w |>.mdifferentiableAt (by simp))
    ((angular_smooth flat_smooth_phase x) w |>.mdifferentiableAt (by simp))) y

theorem chart_deviation (w : Sphere) : Φ (deviation u) w = Φ u w - id := by
  funext x
  rw [Pi.sub_apply,← flat_chart w,chart_formula (deviation_smooth hs),chart_formula hs,
    chart_formula flat_smooth_phase,angular_deviation hs, map_sub,deviation,Pi.sub_apply,sub_smul]
  abel

theorem chart_add (w : Sphere) : Φ u w = id + Φ (deviation u) w := by
  rw [chart_deviation hs,add_sub_cancel]

theorem smooth (w : Sphere) : ContDiff ℝ ∞ (Φ u w) := by
  rw [funext (chart_formula hs w)]
  have hL : ContDiff ℝ ∞ (sharp w) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := planeAt w →L[ℝ] ℝ) (F := Ambient) (sharp w)
  exact ((spatial_smooth hs w).smul contDiff_const).add (hL.comp (smooth_angular hs w))

theorem derivative_formula (w : Sphere) (x v : Ambient) :
    fderiv ℝ (Φ u w) x v = Dx u w x v • w.val + sharp w (mixed u w x v) := by
  let L : ℝ →L[ℝ] Ambient := ContinuousLinearMap.toSpanSingleton ℝ w.val
  have hh := L.hasFDerivAt.comp x ((spatial_smooth hs w).differentiable (by simp) x).hasFDerivAt
  have hg := (sharp w).hasFDerivAt.comp x
    ((smooth_angular hs w).differentiable (by simp) x).hasFDerivAt
  have he : Φ u w = (L ∘ fun x => u (x,w)) + (sharp w ∘ angular u w) :=
    funext (chart_formula hs w)
  rw [he,(hh.add hg).fderiv]
  rfl

theorem derivative_error (w : Sphere) (x : Ambient) :
    fderiv ℝ (Φ u w) x - ContinuousLinearMap.id ℝ Ambient =
      fderiv ℝ (Φ (deviation u) w) x := by
  rw [chart_deviation hs]
  exact (((smooth hs w).differentiable (by simp) x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv.symm

end Curvature.Initial.SeedChart
