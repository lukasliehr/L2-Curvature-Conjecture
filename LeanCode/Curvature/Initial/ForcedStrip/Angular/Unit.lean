import Curvature.Initial.ForcedStrip.Angular.Basic
import Curvature.Initial.ForcedStrip.Angular.Jet
import Curvature.Initial.ForcedStrip.Levels.Joint

/-!
# Varying the unit normal and the phase equation

Lemma 49.11 (`st:initial-angular:normalization-lemma`). Both quadratic
forms are fixed at the ambient base point. The angular derivative of
the second form on fixed arguments agrees with the Cartesian array
variation used in the closure norms.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)

set_option maxHeartbeats 450000

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient}

namespace Datum

variable (H : Datum T CL ε g k F) (d : Direction w) (hx : x ∈ F.inside w)
include H hx

theorem normal_jet :
    Jet (fun t => F.N g (d.arc t) x) (F.N g w x) (F.W w g d x) (F.Z w g d x) :=
  (H.inverse.joint_N H.ambient).jet d H.inverse hx

theorem lapse_jet :
    Jet (fun t => F.a g (d.arc t) x) (F.a g w x) (F.v w g d x) (F.secondLapse w g d x) :=
  (H.inverse.joint_a H.ambient).jet d H.inverse hx

theorem mean_jet :
    Jet (fun t => F.H g (d.arc t) x) (F.H g w x) (F.H₁ w g d x) (F.H₂ w g d x) :=
  (H.inverse.joint_H H.ambient).jet d H.inverse hx

theorem theta_jet (X Y : Ambient) :
    Jet (fun t => F.theta g (d.arc t) x X Y) (F.theta g w x X Y)
      (F.δtheta w g d 1 x X Y) (F.δtheta w g d 2 x X Y) :=
  (H.inverse.joint_theta H.ambient X Y).jet d H.inverse hx

theorem shape_jet (X : Ambient) :
    Jet (fun t => F.shape g (d.arc t) x X) (F.shape g w x X)
      (F.δshape w g d 1 x X) (F.δshape w g d 2 x X) :=
  (H.inverse.joint_shape H.ambient X).jet d H.inverse hx

theorem alpha_jet :
    Jet (fun t => F.alpha g (d.arc t) x) (F.alpha g w x)
      (F.δα w g d 1 x) (F.δα w g d 2 x) :=
  (H.inverse.joint_alpha H.ambient).jet d H.inverse hx

theorem p_jet :
    Jet (fun t => F.dP g (d.arc t) (F.a g (d.arc t)) x) (F.dP g w (F.a g w) x)
      (F.δp w g d 1 x) (F.δp w g d 2 x) :=
  (H.inverse.joint_dP_a H.ambient).jet d H.inverse hx

theorem theta_components (I : Slot 0 2) :
    F.T₁ w g d x I = F.δtheta w g d 1 x (Sobolev.axis (I.2 0)) (Sobolev.axis (I.2 1)) ∧
    F.T₂ w g d x I = F.δtheta w g d 2 x (Sobolev.axis (I.2 0)) (Sobolev.axis (I.2 1)) :=
  (((H.inverse.joint_thetaArray H.ambient).jet d H.inverse hx).linear
    (EuclideanSpace.proj I)).eq (H.theta_jet d hx _ _) .rfl

theorem normal_quadratic (B : RicciCoordinates.Mat 3) (hB : B.IsSymm) :
    Jet (fun t => form B (F.N g (d.arc t) x) (F.N g (d.arc t) x))
      (form B (F.N g w x) (F.N g w x)) (2 * form B (F.N g w x) (F.W w g d x))
      (2 * form B (F.W w g d x) (F.W w g d x) + 2 * form B (F.N g w x) (F.Z w g d x)) := by
  have hh := (H.normal_jet d hx).bilinear (H.normal_jet d hx) (form B)
  rw [form_symm hB (F.W w g d x) (F.N g w x),form_symm hB (F.Z w g d x) (F.N g w x),
    smul_eq_mul,← two_mul,show form B (F.N g w x) (F.Z w g d x) +
      2 * form B (F.W w g d x) (F.W w g d x) + form B (F.N g w x) (F.Z w g d x) = _
      from (show ∀ a b : ℝ, a + 2*b + a = 2*b + 2*a from fun _ _ => by ring) _ _] at hh
  exact hh

theorem normalize_normal :
    form (g x) (F.N g w x) (F.W w g d x) = 0 ∧
    form (g x) (F.N g w x) (F.Z w g d x) =
      -form (g x) (F.W w g d x) (F.W w g d x) := by
  have hj := H.normal_quadratic d hx (g x)
    (Matrix.isHermitian_iff_isSymm.mp (H.ambient.data.positive x).isHermitian)
  have he := hj.eq (Jet.const 1) ((H.inverse.arc_inside d hx).mono
    fun t ht => H.inverse.unit H.ambient.data.positive (d.arc t) ht.1)
  exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

theorem normalize_mean :
    F.H₁ w g d x = -F.v w g d x + 2 * form (k x) (F.N g w x) (F.W w g d x) ∧
    F.H₂ w g d x = -F.secondLapse w g d x +
      2 * form (k x) (F.W w g d x) (F.W w g d x) +
      2 * form (k x) (F.N g w x) (F.Z w g d x) := by
  have hj := (H.mean_jet d hx).sub (H.normal_quadratic d hx (k x) (H.ambient.data.symm x))
  have he := hj.eq ((Jet.const 1).sub (H.lapse_jet d hx)) ((H.inverse.arc_inside d hx).mono
    fun t ht => H.equation (d.arc t) x ht.1)
  exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

end Datum
end Curvature.Initial.ForcedStrip
