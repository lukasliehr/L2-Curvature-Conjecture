import Curvature.Initial.ForcedStrip.Cap.Joint
import Curvature.Initial.ForcedStrip.Geometry

/-!
# Smooth extensions of the angular fields

For `st:initial-angular:setting` (P1,Q) use one ambient Cartesian
basis. The chart chosen to present each leaf need not depend
smoothly on the direction. Spatial differentiation of the joint
phase and of the normal uses the actual strip differential.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field form)

variable {CL ε : ℝ} {F : Phase} {g k : Field} (H : S1 CL ε g k) (h : S2 F)

include h in
theorem S2.joint_u : JointRegular F (fun w y => F.u (y,w)) := by
  intro w x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h.local_u w x hx
  exact ⟨O,v,ho,hxO,hv,fun z y hy hz => (he (y,z) hy hz).symm⟩

include h in
theorem S2.joint_du : JointRegular F F.du := h.joint_u.differential

include H

theorem S1.joint_form (F : Phase) : JointRegular F (fun _ => field g) :=
  JointRegular.fixed (contDiffOn_univ.mp (Local.of_radius H.data).patch.chart.smooth)

theorem S1.joint_inverse (F : Phase) :
    JointRegular F (fun _ x => (form (g x)).inverse) :=
  JointRegular.fixed (contDiffOn_univ.mp (Local.of_radius H.data).patch.chart.smooth_inverse)

theorem S1.joint_connection (F : Phase) :
    JointRegular F (fun _ => Chart.christoffel (field g)) :=
  JointRegular.fixed (contDiffOn_univ.mp (Local.of_radius H.data).patch.chart.smooth_christoffel)

include h

theorem S2.joint_gradient : JointRegular F (F.gradient g) :=
  (H.joint_inverse F).apply h.joint_du

theorem S2.joint_a : JointRegular F (F.a g) :=
  (((H.joint_form F).apply (h.joint_gradient H)).apply (h.joint_gradient H)).inv_sqrt
    (fun w _ hx => h.gradient_pos H.data.positive w hx)

theorem S2.joint_N : JointRegular F (F.N g) :=
  (h.joint_a H).smul (h.joint_gradient H)

theorem S2.joint_projection (u : Ambient) :
    JointRegular F (fun w x => F.projection g w x u) :=
  (JointRegular.constant u).sub
    ((((H.joint_form F).apply (JointRegular.constant u)).apply (h.joint_N H)).smul
      (h.joint_N H))

theorem S2.joint_vectorDP (u : Ambient) :
    JointRegular F (fun w x => F.vectorDP g w (F.N g w) x u) :=
  ((h.joint_N H).differential.apply (h.joint_projection H u)).add
    (((H.joint_connection F).apply (h.joint_projection H u)).apply (h.joint_N H))

theorem S2.joint_theta (u v : Ambient) :
    JointRegular F (fun w x => F.theta g w x u v) :=
  ((H.joint_form F).apply (h.joint_vectorDP H u)).apply (h.joint_projection H v)

theorem S2.joint_thetaArray : JointRegular F (F.thetaArray g) :=
  JointRegular.array fun i =>
    h.joint_theta H (Sobolev.axis (i.2 0)) (Sobolev.axis (i.2 1))

end Curvature.Initial.ForcedStrip
