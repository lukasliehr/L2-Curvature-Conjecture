import Curvature.Initial.Continuity.Prefix
import Curvature.Initial.Local.Data
import Curvature.Parabolic.Graph.CoefficientMap.Exterior
import Curvature.Parabolic.Graph.CoefficientMap.Directions

/-!
# The incoming affine solution

For `st:initial-cont:flat-start`, all positively ordered derivatives
vanish also on the unit sphere. In particular the connection vanishes
on the entire incoming collar, including its upper face.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.Flat
open Parabolic
open Parabolic.Graph
open RicciCoordinates (grad Mat)
open Sobolev (axis Hs)

variable {g k : Field} {f : Label → ℝ} {s : ℝ} {x : Ambient}

theorem derivative_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Ambient → E} {u : E} (hc : ContDiff ℝ ∞ F) (hf : ∀ z, 1 < ‖z‖ → F z = u)
    (hx : 1 ≤ ‖x‖) : fderiv ℝ F x = 0 := by
  have he : EqOn (fderiv ℝ F) (fun _ => 0) (closedBall 0 1)ᶜ := by
    intro y hy
    have hu : 1 < ‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
    have hh : F =ᶠ[𝓝 y] fun _ => u :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hu)).mono hf
    rw [hh.fderiv_eq,fderiv_const_apply]
  apply he.closure (hc.continuous_fderiv (by simp)) continuous_const
  rw [closure_compl,interior_closedBall _ one_ne_zero]
  simpa [mem_ball] using hx

theorem grad_zero (h : Local.Prepared 1 g k) (hx : 1 ≤ ‖x‖) : grad g x = 0 := by
  funext i
  rw [grad,RicciCoordinates.part,derivative_zero h.metric (fun _ hx => (h.exterior _ hx).1) hx]
  rfl

theorem lower (hs : s ≤ -1) (y : Plane) : 1 ≤ ‖point y s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [point_norm_sq]
  nlinarith [sq_nonneg ‖y‖]

theorem slope_zero (he : ∀ y, f (s,y) = s) (y : Plane) : slope f (s,y) = 0 := by
  apply PiLp.ext
  intro i
  change spatial i f (s,y) = 0
  simp [spatial,lineDeriv,he]

theorem hessian_zero (he : ∀ y, f (s,y) = s) (y : Plane) : hessian f (s,y) = 0 := by
  ext i j
  change spatial i (spatial j f) (s,y) = 0
  simp [spatial,lineDeriv,he]

theorem position (he : ∀ y, f (s,y) = s) (y : Plane) : Φ f (s,y) = point y s := by
  simp [Φ,he]

theorem metric_one (h : Local.Prepared 1 g k) (hs : s ≤ -1) (he : ∀ y, f (s,y) = s)
    (y : Plane) : metric g f (s,y) = 1 := by
  rw [metric,position he,slope_zero he,(h.exterior_closed _ (lower hs y)).1,Coefficient.gamma_one]
  ext i j
  simp [Coefficient.square]

theorem normal_axis (h : Local.Prepared 1 g k) (hs : s ≤ -1) (he : ∀ y, f (s,y) = s)
    (y : Plane) : Graph.normal g f (s,y) = axis (Fin.last 2) := by
  rw [Graph.normal,position he,slope_zero he,(h.exterior_closed _ (lower hs y)).1,N,Coefficient.W_one]
  simp [q,euclideanOperator_one,Coefficient.point_last]

theorem weight_one (h : Local.Prepared 1 g k) (hs : s ≤ -1) (he : ∀ y, f (s,y) = s)
    (y : Plane) : weight g f (s,y) = 1 := by
  rw [weight,position he,slope_zero he,(h.exterior_closed _ (lower hs y)).1,Coefficient.W_one]
  simp

theorem rhs_one (h : Local.Prepared 1 g k) (hs : s ≤ -1) (he : ∀ y, f (s,y) = s)
    (y : Plane) : rhs g k f (s,y) = 1 := by
  have hh := h.exterior_closed _ (lower hs y)
  rw [rhs,hessian_zero he,source,position he,slope_zero he,hh.1,hh.2,grad_zero h (lower hs y),
    Coefficient.B_one]
  simp [Graph.trace]

def zeroPath (J : Set ℝ) : Continuation.Path J where
  order _ _ := 0
  common _ _ _ := map_zero _
  smooth _ _ _ _ _ := contDiffOn_const

theorem height (J : Set ℝ) (w : Label) : (zeroPath J).height w = w.1 := by
  have hz : Hs.realRepresentative (0 : H 2) w.2 = 0 := by
    apply norm_le_zero_iff.mp
    simpa using Hs.realRepresentative_bound (by norm_num) (0 : H 2) w.2
  change w.1 + Hs.realRepresentative (0 : H 2) w.2 = w.1
  rw [hz,add_zero]

theorem solves (h : Local.Prepared 1 g k) {J : Set ℝ} (t : ℝ) (ht' : t ≤ -1)
    (y : Plane) :
    HasDerivWithinAt (fun s => (zeroPath J).height (s,y))
      (rhs g k (zeroPath J).height (t,y)) J t := by
  rw [rhs_one h ht' (fun y => height J (t,y))]
  simp_rw [height]
  exact (hasDerivAt_id' t).hasDerivWithinAt

end Curvature.Initial.Continuity.Flat
