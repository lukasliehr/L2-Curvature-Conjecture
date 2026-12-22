import Curvature.Initial.SelectedCartesian.Smooth
import Curvature.Initial.SelectedLog.Basic
import Curvature.Initial.CoreAgreement.Covariant
import Curvature.Initial.LowBounds.Tangent
import Curvature.Geometry.Bochner.Scalar

/-!
# The full mixed Hessian in the original metric on the core
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedLapse
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Label Plane)
open Inversion (Seed)
open ForcedStrip (Low Datum Types Phase)
open ForcedStrip.Norms (stripLp)
open ForcedStrip.VectorTrace.Elliptic (frame_sq)
open ShellPointwise (gradLength)
open SelectedLog (mixed)
open Continuity (frame length dV box)
open SelectedCartesian (core)
open CoreAgreement (Match)
open Local (rotate)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g k : Field} {u : Seed} {F : Phase} {w : Sphere}
    {τ : Types} {CL ε C d : ℝ} {S : WithTop ℝ}

variable (r : Bounds.Regular g u) (w : Sphere)
local notation "a" => r.a w

include r in
theorem metric : Chart.IsMetricOn (RicciCoordinates.field g) univ := by
  let h : Local.SmoothData g g := ⟨r.metric.smooth,r.metric.smooth,r.metric.positive,
    fun x => Matrix.isHermitian_iff_isSymm.mp (r.metric.positive x).isHermitian⟩
  exact h.patch.chart

theorem lapse : ContDiff ℝ ∞ a := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hh := (SelectedCartesian.radial_a r w x).comp (f := fun y : Ambient => (y,w.val))
    x (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [Function.comp_def,Coercivity.radial_unit] using! hh

theorem hessian (x v y : Ambient) :
    r.cartesian.hess a x v y = RicciCoordinates.form (g x) (r.cartesian.nabla (r.cartesian.grad a) x v) y := by
  have h := (metric r).scalarGradient_deriv (lapse r w).contDiffOn (mem_univ x) v
  have he : r.cartesian.nabla (r.cartesian.grad a) x v = (r.cartesian.dot x).inverse (r.cartesian.hess a x v) := h
  change _ = r.cartesian.dot x _ y
  rw [he,(r.cartesian.invertible (mem_univ x)).self_apply_inverse]

variable (m : Match g F r)

include m in
theorem grad_eq : EqOn (gradLength r a)
    (Low.vectorSize g (F.gradScalar g w (F.a g w))) core := by
  intro x hx
  rw [gradLength,m.scalar (m.lapse w) w hx]
  rfl

include m in
theorem mixed_eq {v : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) v 2 d) (he : EqOn (F.f w) v.solution.f (box 2)) :
    EqOn (mixed r w a) (F.vectorPLength g w (F.gradScalar g w (F.a g w))) core := by
  intro x hx
  obtain ⟨⟨s,y⟩,hz,rfl⟩ := (m.inside w hx).1
  let p := F.X w (s,y)
  let L := F.vectorDCLM g w p (F.gradScalar g w (F.a g w))
  have hh (X Y : Ambient) : r.cartesian.hess a p (r.project w p X) Y =
      RicciCoordinates.form (g p) (L (F.projection g w p X)) Y := by
    rw [hessian,m.project w hx,m.nabla (m.scalar (m.lapse w) w) w hx]
    rfl
  change √(∑ i, ∑ j, r.cartesian.hess a p (r.project w p (frame (g p) i)) (frame (g p) j)^2) =
    √(∑ i, length (g p) (L (F.leafFrame g w p i))^2)
  simp_rw [hh,frame_sq (r.metric.positive p)]
  exact congrArg Real.sqrt (LowBounds.projected_trace H he hz.1 y L)

end Curvature.Initial.SelectedLapse
