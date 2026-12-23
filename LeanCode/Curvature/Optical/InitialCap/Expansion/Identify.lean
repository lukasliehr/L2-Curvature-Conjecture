import Curvature.Initial.SelectedGraphs.Setup
import Curvature.Initial.ForcedStrip.VectorTrace.Slots.Algebra
import Curvature.Initial.NormalPacket.Uniform
import Curvature.Initial.LowBounds.Fields
import Curvature.Optical.InitialCap.LowNorms
import Curvature.Optical.InitialCap.Expansion.Cutoff

/-!
# The expansion and the lapse in the core and in the exterior

Step 2 of Lemma `st:fd096-3:expansion`. The graph equation and the vanishing metric trace give
`τ₀ = b - 1` in the core. In the exterior the expansion and the lapse are components of the
fields that are controlled there.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane Label)
open RicciCoordinates (Mat form field)
open Sobolev (axis Gradient classicalGradient)
open Sharp (X)
open DiagonalCaps (H1real)
open Continuity (frame frame_resolution)
open Cap.Outer (ρ)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

section Trace
variable (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) (x : Ambient)
include r

theorem trace_entries (T : Chart.Form Ambient) :
    (C.phys w).trace x T = ∑ i, ∑ j, (C.g x)⁻¹ i j * T (axis i) (axis j) :=
  Cap.Outer.trace_entries (C.phys w) (domain_all C r w x) T

theorem trace_frame (T : Chart.Form Ambient) :
    (C.phys w).trace x T = ∑ i, T (frame (C.g x) i) (frame (C.g x) i) := by
  rw [trace_entries C r]
  exact (ForcedStrip.frame_form (C.metric.positive x) T).symm

/-- The trace of a form on the planes orthogonal to the normal. -/
theorem trace_pull (T : Chart.Form Ambient) :
    (C.phys w).trace x (pull T (C.proj w x)) =
      (C.phys w).trace x T - T (C.N w x) (C.N w x) := by
  let n := C.N w x
  let e := frame (C.g x)
  let c := fun i => field C.g x (e i) n
  have hr : ∑ i, c i • e i = n := frame_resolution (C.metric.positive x) n
  have hp (i) : C.proj w x (e i) = e i - c i • n := by
    rw [proj_apply C w x,dot_symm C r]
  have hu : ∑ i, c i * c i = 1 := by
    have h := congrArg (fun v => field C.g x v n) hr
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] at h
    exact h.trans (N_unit C r w x)
  have h₁ : ∑ i, c i * T n (e i) = T n n := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (T n) hr
  have h₂ : ∑ i, c i * T (e i) n = T n n := by
    have h := congrArg (fun v => T v n) hr
    simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] using h
  rw [trace_frame C r,trace_frame C r]
  have hs (i) : pull T (C.proj w x) (e i) (e i) =
      T (e i) (e i) - c i * T n (e i) - c i * T (e i) n + c i * c i * T n n := by
    change T (C.proj w x (e i)) (C.proj w x (e i)) = _
    rw [hp]
    simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
    ring
  change ∑ i, pull T (C.proj w x) (e i) (e i) = ∑ i, T (e i) (e i) - T n n
  simp only [hs,Finset.sum_add_distrib,Finset.sum_sub_distrib,h₁,h₂,← Finset.sum_mul,hu]
  ring

theorem trace_linear_neg (T : Chart.Form Ambient) :
    (C.phys w).trace x (-T) = -(C.phys w).trace x T := by
  rw [trace_entries C r,trace_entries C r]
  simp only [_root_.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem trace_linear_sub (T T' : Chart.Form Ambient) :
    (C.phys w).trace x (T - T') = (C.phys w).trace x T - (C.phys w).trace x T' := by
  rw [trace_entries C r,trace_entries C r,trace_entries C r]
  simp only [_root_.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem tau_eq : C.tau w x = -(C.phys w).trace x (C.theta w x) -
    ((C.phys w).trace x (field C.k x) - field C.k x (C.N w x) (C.N w x)) := by
  rw [Slice.tau,Slice.chi,trace_linear_sub C r,trace_linear_neg C r,trace_pull C r]

end Trace

section Outer
variable (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere)
variable {D η : ℝ} (h : Cap.Outer.Phase D η C.u)
include r h

theorem tau_field : C.tau w = Cap.Outer.field (Cap.Outer.actual C.g C.k C.u) w Cap.Outer.trace := by
  funext x
  rw [h.trace_eq r C.k x w]
  have he : C.chi w x = -Cap.Outer.projected (r.project w x)
      (r.a w x • r.cartesian.hess (fun y => C.u (y,w)) x + form (C.k x)) := by
    ext v z
    rw [Slice.chi,Slice.theta,bridge_proj C r]
    change -(C.b w x * _) - _ = -(r.a w x * _ + _)
    rw [neg_add]
    rfl
  rw [Slice.tau,he]
  exact trace_linear_neg C r w x _

theorem b_field : C.b w = Cap.Outer.field (Cap.Outer.actual C.g C.k C.u) w Cap.Outer.lapse := by
  funext x
  exact (h.a_eq r C.k x w).symm

end Outer

section Core
variable (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) {F : ForcedStrip.Phase}
    {g k : Field} (m : CoreAgreement.Match g F r) (hk : EqOn C.k k SelectedCartesian.core)
    (h₃ : ForcedStrip.S3 g k F)
    (ht : ∀ x ∈ SelectedCartesian.core, ∑ i, ∑ j, (C.g x)⁻¹ i j * C.k x i j = 0)

include m h₃ hk ht in
/-- The graph equation in the core. -/
theorem tau_core {x : Ambient} (hx : x ∈ SelectedCartesian.core) : C.tau w x = C.b w x - 1 := by
  have hi : x ∈ F.S w := (m.inside w hx).1
  have h := h₃ w x hi
  have hH : (C.phys w).trace x (C.theta w x) = F.H g w x := by
    rw [trace_frame C r,ForcedStrip.Phase.H,m.metric hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bridge_theta C r,m.theta w hx]
  have hz : (C.phys w).trace x (field C.k x) = 0 := by
    rw [trace_entries C r,← ht x hx]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show field C.k x (axis i) (axis j) = C.k x i j from
        RicciCoordinates.form_axis _ i j]
  have hn : field C.k x (C.N w x) (C.N w x) = form (k x) (F.N g w x) (F.N g w x) := by
    rw [bridge_N C r,m.normal w hx,field,hk hx,(form (k x)).map_neg,
      _root_.neg_apply,(form (k x) _).map_neg,neg_neg]
  rw [tau_eq C r,hH,hz,hn,bridge_b C r,m.lapse w hx]
  linarith

include m in
theorem normal_core {x : Ambient} (hx : x ∈ SelectedCartesian.core)
    (hp : ∀ x, (g x).PosDef) : C.normal w x (C.b w) = -F.q g w x := by
  have h := m.derivative (m.lapse w) w hx
  have hb : C.b w = r.a w := rfl
  rw [Slice.normal,hb,h,bridge_N C r,m.normal w hx,map_neg,ForcedStrip.Phase.q,F.nScalar_eq hp]

end Core

end Curvature.Optical.InitialCap
