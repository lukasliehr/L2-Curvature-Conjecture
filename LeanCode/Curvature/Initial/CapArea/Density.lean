import Curvature.Initial.CapArea.Basic

/-!
# The Gram determinant of the chordal chart

For `st:fm085-1:cap-area`, differentiate on the full open disk,
including its centre. Separate the radial rank-one correction
before evaluating the two-by-two determinant.
-/

open Filter MeasureTheory Metric Set Module
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapArea
open Angular (Sphere Space)
variable {ν : Sphere} (e : Frame ν) {v : Plane}

theorem derivative (hv : v ∈ disk) (u : Plane) :
    fderiv ℝ (image e) v u = (-⟪v,u⟫) • ν.val +
      (scale v • lift e u + (-⟪v,u⟫/(4*scale v)) • lift e v) := by
  let c : ℝ → Plane := fun t => v + t • u
  have hc : HasDerivAt c u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add v
  have hc₀ : c 0 = v := by simp [c]
  have h₁ : HasDerivAt (fun t => 1-‖c t‖^2/2) (-⟪v,u⟫) 0 := by
    simpa only [hc₀,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      (hc.norm_sq.div_const 2).const_sub 1
  have h₂ : HasDerivAt (fun t => scale (c t)) (-⟪v,u⟫/(4*scale v)) 0 := by
    have hu := ((hc.norm_sq.div_const 4).const_sub 1).sqrt
      (by rw [hc₀]; exact (radicand hv).ne')
    refine hu.congr_deriv ?_
    dsimp only [scale]
    rw [hc₀]
    ring
  have hh := (h₁.smul_const ν.val).add (h₂.smul ((lift e).hasFDerivAt.comp_hasDerivAt 0 hc))
  simp only [Function.comp_apply,hc₀] at hh
  have hd := ((smooth_image e).contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.hasLineDerivAt u).unique hh

theorem derivative_zero (u : Plane) : fderiv ℝ (image e) 0 u = lift e u := by
  rw [derivative e (mem_ball_self (by norm_num : (0:ℝ)<2))]
  simp [scale]

def correction (v : Plane) := (1/2:ℝ) + ‖v‖^2 / (16*scale v^2)

theorem gram (hv : v ∈ disk) (u z : Plane) :
    ⟪fderiv ℝ (image e) v u,fderiv ℝ (image e) v z⟫ =
      scale v^2 * ⟪u,z⟫ + correction v * ⟪v,u⟫ * ⟪v,z⟫ := by
  have hn := (scale_pos hv).ne'
  have he (w : Plane) : ⟪lift e w,ν.val⟫ = 0 := by rw [real_inner_comm,lift_orthogonal]
  rw [derivative e hv,derivative e hv,correction]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    lift_orthogonal,he,lift_inner,norm_lift,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
    real_inner_comm u v]
  field_simp
  ring

private theorem algebra (a s : ℝ) (ha : 0 < a) (hs : a^2 = 1-s/4) :
    a^4 + a^2*(1/2 + s/(16*a^2))*s = 1 := by
  have he : a^2*(1/2 + s/(16*a^2)) = a^2/2 + s/16 := by field_simp
  rw [he,show a^4 = (a^2)^2 by ring,hs]
  ring

theorem gram_det (hv : v ∈ disk) :
    (Matrix.gram ℝ (fun i => fderiv ℝ (image e) v
      (EuclideanSpace.basisFun (Fin 2) ℝ i))).det = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have he (i j) : ⟪b i,b j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal _ _
  have hx (i) : ⟪v,b i⟫ = v i := by simp [b,EuclideanSpace.inner_single_right]
  change (Matrix.gram ℝ (fun i => fderiv ℝ (image e) v (b i))).det = 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply,gram e hv,he,hx,if_true,Fin.zero_ne_one,
    one_ne_zero,if_false]
  have h := algebra (scale v) (‖v‖^2) (scale_pos hv) (scale_sq hv)
  change scale v^4 + scale v^2 * correction v * ‖v‖^2 = 1 at h
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at h
  linear_combination h

theorem density (hv : v ∈ disk) :
    surfaceJacobian (fderiv ℝ (fun x => (chart e x).val) v) = 1 := by
  have he : (fun x => (chart e x).val) =ᶠ[𝓝 v] image e :=
    (isOpen_ball.eventually_mem hv).mono fun _ h => chart_apply e h
  rw [he.fderiv_eq,surfaceJacobian,gram_det e hv,Real.sqrt_one]

end Curvature.Initial.CapArea
