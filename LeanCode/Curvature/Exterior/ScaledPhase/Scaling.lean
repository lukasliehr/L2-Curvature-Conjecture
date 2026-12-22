import Curvature.Exterior.ScaledPhase.Germs

/-!
# Rescaling the phase and its derivatives

In Definition 70.23 (`st:fd094-2:scaled-phase`) the inverse scaling
of the value cancels the scale factor from each first derivative.
Time derivatives here are within the whole closed interval, including
the two endpoints.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Topology Real RealInnerProductSpace Curvature.Optical.Slab
noncomputable section

namespace Curvature.Exterior.ScaledPhase

open Angular (Sphere Space)
open Optical.NormalData (column momentum)

variable {Λ R R₀ S t s : ℝ} (d : ScaledPhase Λ R R₀ S)

theorem spatial_u (ht : t ∈ Icc 0 S) (w : Sphere) :
    ContDiff ℝ ∞ (fun x => d.u (t,x,w)) :=
  contMDiff_iff_contDiff.mp ((d.smooth_u.spatial_prod ht).comp
    (contMDiff_id.prodMk contMDiff_const))

theorem p_eq (hs : s ∈ d.J) (Y : Space) (w : Sphere) :
    d.p s Y w = momentum d.u (R*s) (R • Y) w := by
  let L : Space →L[ℝ] Space := R • ContinuousLinearMap.id ℝ Space
  let f := fun y : Space => d.u (R*s,y,w)
  have hf : DifferentiableAt ℝ f (L Y) :=
    (d.spatial_u (d.scaled_time hs) w).differentiable (by simp) _
  have he := (hf.hasFDerivAt.comp Y L.hasFDerivAt).const_smul R⁻¹
  change column (fderiv ℝ (R⁻¹ • (f ∘ L)) Y) = column (fderiv ℝ f (L Y))
  rw [he.fderiv]
  apply congrArg column
  ext v
  simp only [smul_apply,ContinuousLinearMap.comp_apply,L,
    ContinuousLinearMap.id_apply,map_smul,inv_smul_smul₀ d.scale_pos.ne']

theorem p_ne_zero (hs : s ∈ d.J) (Y : Space) (w : Sphere) : d.p s Y w ≠ 0 := by
  rw [d.p_eq hs]
  exact d.nonzero _ (d.scaled_time hs) _ _

theorem ψ_time (hs : s ∈ d.J) (Y : Space) (w : Sphere) :
    HasDerivWithinAt (fun v => d.ψ v Y w) (d.H s Y (d.p s Y w)) d.J s := by
  have ht : HasDerivWithinAt (fun v : ℝ => R*v) R d.J s :=
    (hasDerivAt_const_mul R).hasDerivWithinAt
  have h := ((d.equation _ (d.scaled_time hs) (R • Y) w).comp s ht
    (fun _ hv => d.scaled_time hv)).const_mul R⁻¹
  rw [mul_comm _ R,inv_mul_cancel_left₀ d.scale_pos.ne'] at h
  rw [d.p_eq hs]
  exact h

theorem ψ_affine {Y : Space} (hY : R₀ < R * ‖Y‖) (w : Sphere) :
    d.ψ 0 Y w = ⟪Y,w.val⟫ := by
  have hy : R₀ < ‖R • Y‖ := by rwa [norm_smul,Real.norm_of_nonneg d.scale_pos.le]
  rw [ψ,mul_zero,d.affine _ hy,real_inner_smul_left,inv_mul_cancel_left₀ d.scale_pos.ne']

theorem p_affine {Y : Space} (hY : R₀ < R * ‖Y‖) (w : Sphere) :
    d.p 0 Y w = w.val := by
  have he : (fun X => d.ψ 0 X w) =ᶠ[𝓝 Y] innerSL ℝ w.val := by
    filter_upwards [(continuous_const.mul continuous_norm).continuousAt
      (lt_mem_nhds hY)] with X hx
    exact (d.ψ_affine hx w).trans (real_inner_comm _ _)
  rw [p,he.gradient_eq]
  exact HasGradientAt.gradient (innerSL ℝ w.val).hasFDerivAt

end Curvature.Exterior.ScaledPhase
