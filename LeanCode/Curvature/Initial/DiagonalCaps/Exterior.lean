import Curvature.Initial.DiagonalCaps.Geometry

/-!
# Flat exterior identities for cap phases

The closed exterior in (G1) includes the sphere of radius R₀.
Use continuity of the first derivatives up to that sphere, with
only the finite orders in the qualitative hypotheses.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.DiagonalCaps
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form)
open FIO (Scalar)
open Differentiate (unit)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Geometry
variable (G : Geometry) (w : Sphere) {x : Ambient}

theorem exterior_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Ambient → E} {L : Ambient →L[ℝ] E} {c : E}
    (hc : ContDiff ℝ 1 F) (hf : ∀ z, G.R₀ ≤ ‖z‖ → F z = L z + c) (hx : G.R₀ ≤ ‖x‖) :
    fderiv ℝ F x = L := by
  have he : EqOn (fderiv ℝ F) (fun _ => L) (closedBall 0 G.R₀)ᶜ := by
    intro y hy
    have hu : G.R₀ < ‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
    have hh : F =ᶠ[𝓝 y] fun z => L z + c :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hu)).mono fun z hz => hf z hz.le
    exact (hh.fderiv_eq (𝕜 := ℝ)).trans (L.hasFDerivAt.add_const c).fderiv
  apply he.closure (hc.continuous_fderiv one_ne_zero) continuous_const
  rw [closure_compl,interior_closedBall _ (zero_lt_one.trans_le G.radius).ne']
  simpa [mem_ball] using hx

theorem grad_exterior (hx : G.R₀ ≤ ‖x‖) : G.metric.grad (G.phase w).u x = w.val := by
  have hu : fderiv ℝ (G.phase w).u x = innerSL ℝ w.val := by
    apply G.exterior_deriv (c := 0) ((G.spatial w).of_le (by norm_num)) _ hx
    intro z hz
    rw [add_zero,innerSL_apply_apply,real_inner_comm]
    exact G.affine w z hz
  apply (G.metric.invertible (mem_univ x)).injective
  ext1 v
  rw [G.metric.gradient_pair (mem_univ x),hu,innerSL_apply_apply]
  change _ = form (G.g x) w.val v
  rw [G.flat x hx,Parabolic.Graph.form_one]

theorem a_exterior (hx : G.R₀ ≤ ‖x‖) : G.a w x = 1 := by
  rw [a,Double.Phase.a,G.grad_exterior w hx]
  change (√(form (G.g x) w.val w.val))⁻¹ = 1
  rw [G.flat x hx,Parabolic.Graph.form_one,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,Real.sqrt_one,inv_one]

theorem N_exterior (hx : G.R₀ ≤ ‖x‖) : G.N w x = w.val := by
  change G.a w x • G.metric.grad (G.phase w).u x = w.val
  rw [G.a_exterior w hx,G.grad_exterior w hx,one_smul]

theorem Γ_exterior (hx : G.R₀ ≤ ‖x‖) (u v : Ambient) : G.metric.Γ x u v = 0 := by
  have hd : fderiv ℝ G.metric.dot x = 0 := by
    have hc : ContDiff ℝ 2 G.metric.dot := contDiffOn_univ.mp G.metric.dot_regular
    apply G.exterior_deriv (c := form 1) (hc.of_le (by norm_num)) _ hx
    intro z hz
    change form (G.g z) = _ + _
    rw [G.flat z hz,zero_apply,zero_add]
  apply (G.metric.invertible (mem_univ x)).injective
  ext1 t
  rw [G.metric.lower (mem_univ x),hd]
  simp

theorem nablaN_exterior (hx : G.R₀ ≤ ‖x‖) (v : Ambient) : G.metric.nabla (G.N w) x v = 0 := by
  have hd : fderiv ℝ (G.N w) x = 0 := by
    have hc : ContDiff ℝ 2 (G.N w) := contDiffOn_univ.mp (G.phase w).normal_regular
    apply G.exterior_deriv (c := w.val) (hc.of_le (by norm_num)) _ hx
    intro z hz
    rw [G.N_exterior w hz,zero_apply,zero_add]
  rw [Double.Metric.nabla_apply,hd,G.Γ_exterior hx,zero_apply,add_zero]

theorem theta_exterior (hx : G.R₀ ≤ ‖x‖) : G.theta w x = 0 := by
  ext u v
  rw [theta,Double.Phase.theta_apply,G.nablaN_exterior w hx,map_zero,zero_apply,zero_apply,zero_apply]

theorem alpha_exterior (hx : G.R₀ ≤ ‖x‖) : G.alpha w x = 0 :=
  G.nablaN_exterior w hx _

end Geometry
end Curvature.Initial.DiagonalCaps
