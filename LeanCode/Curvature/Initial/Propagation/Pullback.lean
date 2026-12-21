import Curvature.Initial.Propagation.Within

/-!
# Pulling back the ambient derivative lengths

A single open chart covers every truncation. These formulas compare
the derivatives taken using its open image with the actual derivatives
on each prefix, whose supporting time intervals can differ.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Propagation
open Parabolic
open Parabolic.Graph (Field Plane Label Ambient Φ speed)
open GraphExtension (U plus Phi_at)
open Continuity (frame length box Prefix cartesian box_mono gradA thetaExt projection)
open RicciCoordinates (form field)
open Sobolev (axis)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {b c t : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    (h : GraphExtension.Chart g k b c (plus f))
    (p : Prefix t f dt) (ht : -2 < t) (htb : t ≤ b) (he : EqOn (speed (plus f)) dt (box b))
include h ht htb

theorem derivative_of_lapse (hw : w ∈ box t) (u : Ambient) (he : EqOn (speed (plus f)) dt (box b)) :
    cartesian p.cap f dt (Continuity.a g f dt) u w =
      fderiv ℝ (GraphExtension.lapse c g (plus f)) (Φ f w) u := by
  have hh := h.open_U.mem_nhds (h.maps_original (box_mono htb hw))
  exact p.cartesian_eq hw u ((h.smooth_lapse.contDiffAt hh).differentiableAt (by simp))
    (fun _ hz => (h.lapse_at he (box_mono htb hz)).symm) ht
    ((p.smooth_a h.prepared.metric h.prepared.positive).differentiableOn
      (by simp) _ (box_mono p.le_cap hw))

include he in
theorem grad_eq (hw : w ∈ box t) :
    gradA p.cap g f dt w = gradient c g (plus f) (Φ f w) := by
  unfold gradA Continuity.scalarGrad gradient Graph.metricGradient
  exact congrArg (euclideanOperator (g (Φ f w))⁻¹)
    (PiLp.ext fun i => derivative_of_lapse h p ht htb hw (axis i) he)

include he in
theorem grad_length (hw : w ∈ box t) :
    Continuity.gradLength p.cap g f dt w = gradientSize c g (plus f) (Φ f w) := by
  rw [Continuity.gradLength,grad_eq h p ht htb he hw]
  rfl

omit ht htb in
theorem christ_eq (v z : Ambient) :
    Continuity.christ g f w v z = Chart.christoffel (field g) (Φ f w) v z := by
  have hd := Local.of_radius h.prepared.toData
  exact Graph.connection_eq_christoffel hd.patch.metric₂ hd.metric.contDiffOn (mem_univ _) _ _

include he in
theorem tangent_eq (hw : w ∈ box t) (v : Ambient) :
    Continuity.tangentDerivative p.cap g f dt (gradA p.cap g f dt) w v =
      tangent c g (plus f) (Φ f w) v := by
  have hh := h.open_U.mem_nhds (h.maps_original (box_mono htb hw))
  have hg {x : Label} (hx : x ∈ box t) := grad_eq h p ht htb he hx
  have hx : EqOn (gradA p.cap g f dt) (gradient c g (plus f) ∘ Φ f) (box t) :=
    fun _ hz => hg hz
  have hc := p.cartesian_eq hw (projection g f w v)
    (((grad_smooth h).contDiffAt hh).differentiableAt (by simp)) hx ht (grad_within p h.prepared hw)
  rw [Continuity.tangentDerivative,Continuity.covVector,hc,hg hw,
    christ_eq h,tangent,h.projection_at (box_mono htb hw)]
  rfl

include he in
theorem tangent_length (hw : w ∈ box t) :
    Continuity.tangentLength p.cap g f dt w = tangentSize c g (plus f) (Φ f w) := by
  simp only [Continuity.tangentLength,tangentSize,tangent_eq h p ht htb he hw]

omit ht in
theorem smaller (ht' : -1 ≤ t) : GraphExtension.Chart g k t c (plus f) := by
  obtain ⟨δ,hδ,hh⟩ := h.speed_lower
  refine ⟨h.prepared,htb.trans_lt h.before,ht',h.rising,⟨δ,hδ,fun _ hz =>
    hh _ (box_mono htb hz)⟩,fun _ hz => h.slope_le _ (box_mono htb hz),?_⟩
  intro n m v
  obtain ⟨C,hC,hv⟩ := h.rapid n m v
  exact ⟨C,hC,fun _ hz => hv _ (box_mono htb hz)⟩

set_option maxHeartbeats 450000 in
theorem derivative_eq (ht' : -1 ≤ t) (hw : w ∈ box t) (u v z : Ambient) :
    Continuity.derivativeTheta p.cap g f dt w u v z =
      derivativeShape c g (plus f) (Φ f w) u v z := by
  have hh := h.open_U.mem_nhds (h.maps_original (box_mono htb hw))
  have ha := ((shape_smooth h).contDiffAt hh).differentiableAt (by simp)
  have hc := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval ha.hasFDerivAt v) z
  have he (x : Label) (hx : x ∈ box t) (v z : Ambient) :
      thetaExt p.cap g f dt x v z = shape c g (plus f) (Φ f x) v z :=
    ((smaller h htb ht').second_at p hx v z).symm.trans (shape_eq h _ _ _).symm
  have ht' := p.cartesian_eq hw u hc.differentiableAt (fun x hx => he x hx v z) ht
    (shape_within p h.prepared hw v z)
  rw [Continuity.derivativeTheta,ht',hc.fderiv,he _ hw,he _ hw,christ_eq h,christ_eq h]
  rfl

theorem derivative_length (ht' : -1 ≤ t) (hw : w ∈ box t) :
    Continuity.thetaLength p.cap g f dt w = derivativeSize c g (plus f) (Φ f w) :=
  congrArg (Continuity.norm₃ (g (Φ f w))) (funext fun u => funext fun v => funext fun z =>
    derivative_eq h p ht htb ht' hw u v z)

end Curvature.Initial.Propagation
