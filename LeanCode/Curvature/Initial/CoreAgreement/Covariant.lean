import Curvature.Initial.CoreAgreement.Basic

/-!
# Connections, both normal derivatives and the extended shape tensor

Every differentiated field is compared on the open core first.
For the second derivative of the normal, the correction on the
covariant slot is retained. The two projections in the shape
tensor are taken in the metric of the actual graph.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}

open SelectedCartesian (second)

private theorem nabla_smooth (r : Bounds.Regular h u) (w : Sphere) :
    ContDiff ℝ ∞ (r.cartesian.nabla (r.N w)) := by
  have hd : Local.SmoothData h h := ⟨r.metric.smooth,r.metric.smooth,r.metric.positive,
    fun x => Matrix.isHermitian_iff_isSymm.mp (r.metric.positive x).isHermitian⟩
  have hc : ContDiff ℝ ∞ r.cartesian.Γ := contDiffOn_univ.mp hd.patch.chart.smooth_christoffel
  have hn := SelectedCartesian.normal_smooth r w
  refine contDiffOn_univ.mp (contDiffOn_clm_apply.mpr fun v => ?_)
  exact (((hn.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiff_const (c := v))).add (((hc.clm_apply (contDiff_const (c := v))).clm_apply hn))).contDiffOn

namespace Match
variable (m : Match g F r)
include m

theorem connection (hx : x ∈ core) :
    r.cartesian.Γ x = Chart.christoffel (field g) x := by
  have he : EqOn r.cartesian.dot (field g) core := fun _ hy => congrArg form (m.metric hy)
  rw [Double.Metric.Γ,Chart.christoffel,Chart.christoffel,he hx,(germ he hx).fderiv_eq]

theorem nabla {V W : Ambient → Ambient} (he : EqOn V W core) (w : Sphere)
    (hx : x ∈ core) (v : Ambient) :
    r.cartesian.nabla V x v = F.vectorD g w W x v := by
  rw [Double.Metric.nabla_apply,Phase.vectorD,m.derivative he w hx,m.connection hx,he hx]

theorem first (w : Sphere) (hx : x ∈ core) (v : Ambient) :
    r.cartesian.nabla (r.N w) x v = F.vectorD g w (F.N g w) x v :=
  m.nabla (m.normal w) w hx v

theorem second_normal (w : Sphere) (hx : x ∈ core) (v z : Ambient) :
    second r.cartesian (r.N w) x v z = F.vectorDD g w (F.N g w) x v z := by
  let V := fun y => r.cartesian.nabla (r.N w) y z
  have he : EqOn V (fun y => F.vectorD g w (F.N g w) y z) core :=
    fun _ hy => m.first w hy z
  have hd := ((nabla_smooth r w).differentiable (by simp) x).hasFDerivAt
  have hh : fderiv ℝ V x v = fderiv ℝ (r.cartesian.nabla (r.N w)) x v z :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ Ambient z).hasFDerivAt.comp x hd).fderiv) v
  rw [second,← hh,Phase.vectorDD,← m.nabla he w hx,Double.Metric.nabla_apply _ V]
  change _ - r.cartesian.nabla (r.N w) x (r.cartesian.Γ x v z) =
    _ - F.vectorD g w (F.N g w) x (Chart.christoffel (field g) x v z)
  rw [m.first w hx (r.cartesian.Γ x v z),m.connection hx]

theorem firstLength (w : Sphere) :
    EqOn (SelectedCartesian.firstLength r.cartesian (r.N w))
      (F.vectorDLength g w (F.N g w)) core := by
  intro x hx
  simp only [SelectedCartesian.firstLength,Double.Metric.length,
    show r.cartesian.g x = g x from m.metric hx,m.first w hx,Phase.vectorDLength]

theorem secondLength (w : Sphere) :
    EqOn (SelectedCartesian.secondLength r.cartesian (r.N w))
      (F.vectorDDLength g w (F.N g w)) core := by
  intro x hx
  simp only [SelectedCartesian.secondLength,Double.Metric.length,
    show r.cartesian.g x = g x from m.metric hx,m.second_normal w hx,Phase.vectorDDLength]

theorem theta (w : Sphere) (hx : x ∈ core) (v z : Ambient) :
    r.theta w x v z = F.theta g w x v z := by
  change form (h x) (r.cartesian.nabla (r.N w) x (r.project w x v)) (r.project w x z) = _
  rw [m.metric hx,m.project w hx,m.project w hx,m.first w hx]
  rfl

theorem thetaArray (w : Sphere) :
    EqOn (CoreAgreement.thetaArray r w) (F.thetaArray g w) core :=
  fun _ hx => PiLp.ext fun _ => m.theta w hx _ _

theorem theta_gradient (w : Sphere) :
    EqOn (classicalGradient (CoreAgreement.thetaArray r w))
      (classicalGradient (F.thetaArray g w)) core :=
  gradient (m.thetaArray w)

theorem tensor {p q : ℕ} {V W : Ambient → AmbientTensor p q}
    (he : EqOn V W core) (w : Sphere) (hx : x ∈ core) (v : Ambient) :
    ForcedStrip.array (Tensor.covar (Tensor.frameMatrix (RicciCoordinates.basis 3)
      (r.cartesian.Γ x v)) (ForcedStrip.entries (V x))
        (ForcedStrip.entries (fderiv ℝ V x v))) = F.tensorD g w W x v := by
  rw [Phase.tensorD,m.connection hx,he hx,m.derivative he w hx]

end Match
end Curvature.Initial.CoreAgreement
