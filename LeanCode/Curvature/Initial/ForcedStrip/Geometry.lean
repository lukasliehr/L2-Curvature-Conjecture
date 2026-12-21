import Curvature.Initial.ForcedStrip.Geometry.Tensor
import Curvature.Initial.ForcedStrip.Phase.Contractions
import Curvature.Initial.ForcedStrip.Geometry.Tangent

/-!
# Geometric operators for the angular estimates

Definition 49.5(S3), `st:initial-angular:setting`. The pointwise
metric trace uses the fixed Cartesian frame, and scalar leaf
derivatives use the Levi-Civita connection of the pullback metric.
All closed faces keep their actual within-strip derivatives.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Phase
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field)
open Continuity (times frame)
open Sobolev (axis)

variable (F : Phase) {g : Field} (hg : ∀ x, (g x).PosDef) (w : Sphere)
    {x : Ambient} {s : ℝ} (h : S2 F)
include hg h

theorem normal_phase (hx : x ∈ F.S w) :
    F.nScalar g w (fun z => F.u (z,w)) x = (F.a g w x)⁻¹ := by
  rw [F.nScalar_eq hg]
  exact h.normal_du hg w hx

theorem drift_projection (hx : x ∈ F.S w) :
    F.projection g w x (F.drift g w x) = F.drift g w x :=
  F.projection_fixed w hg h hx _ (h.drift_tangent hg w hx)

theorem theta_normal (hx : x ∈ F.S w) (v : Ambient) :
    F.theta g w x (F.N g w x) v = 0 ∧ F.theta g w x v (F.N g w x) = 0 := by
  have he : F.projection g w x (F.N g w x) = 0 := by
    rw [projection,h.unit hg w hx,one_smul,sub_self]
  simp [theta,vectorDP,vectorD,he]

theorem dP_tangent (hx : x ∈ F.S w) (φ : Ambient → ℝ) :
    F.du w x (F.dP g w φ x) = 0 :=
  F.projected_tangent w hg h hx _

theorem hessian_push (hs : s ∈ times 2) (y u v : Plane) (φ : Ambient → ℝ) :
    F.hessianP g w φ (F.X w (s,y)) (F.push w s y u) (F.push w s y v) =
      F.leafHessian g w φ s y u v := by
  have hz : (s,y) ∈ Continuity.box 2 := ⟨hs,trivial⟩
  have he (z : Plane) := F.projection_fixed w hg h (F.mem w hz) _ (F.push_du w h hs y z)
  rw [hessianP,F.u_X w hz,F.foot_X,he,he,F.foot_push w hs,F.foot_push w hs]

omit h in
theorem laplace_trace (hs : s ∈ times 2) (hsmooth : ContDiff ℝ ∞ g) (y : Plane)
    (φ : Ambient → ℝ) :
    F.laplaceP g w φ (F.X w (s,y)) =
      ∑ i, ∑ j, (F.gamma g w s y)⁻¹ i j *
        F.leafHessian g w φ s y (Sobolev.axis i) (Sobolev.axis j) := by
  have hm := EntireGraph.induced_metric (F.orthogonal w) hg (F.slice w hs) hsmooth
  have hz : (s,y) ∈ Continuity.box 2 := ⟨hs,trivial⟩
  rw [laplaceP,F.u_X w hz,F.foot_X,Chart.scalarLaplace]
  exact (hm.metricTrace_eq_sum (mem_univ y) (RicciCoordinates.basis 2)
    (F.leafHessian g w φ s)).trans (by
      simp only [field,RicciCoordinates.gram_form,RicciCoordinates.basis_apply]
      rfl)

omit h in
theorem theta_sq_pair (x : Ambient) :
    F.normThetaSq g w x = pairTwo g (F.theta g w) (F.theta g w) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  let u := F.shape g w x (frame (g x) i)
  have he := congrArg (form (g x) u) (Continuity.frame_resolution (hg x) u)
  rw [map_sum] at he
  refine he.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul,smul_eq_mul,RicciCoordinates.form_symm
    (Matrix.isHermitian_iff_isSymm.mp (hg x).isHermitian)]
  unfold u
  rw [F.shape_pair hg]

omit h in
theorem pairTwo_eq (x : Ambient) (T U : Ambient → Chart.Form Ambient) :
    pairTwo g (fun y u v => T y u v) (fun y u v => U y u v) x =
      ∑ b, ∑ d, (g x)⁻¹ b d * (∑ a, ∑ c, (g x)⁻¹ a c *
        (T x (axis a) (axis b) * U x (axis c) (axis d))) := by
  unfold pairTwo
  simp_rw [frame_product (hg x)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg ((g x)⁻¹ b d * ·)
    (frame_product (hg x) ((T x).flip (axis b)) ((U x).flip (axis d)))

end Curvature.Initial.ForcedStrip.Phase
