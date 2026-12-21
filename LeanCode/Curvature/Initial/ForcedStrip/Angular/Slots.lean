import Curvature.Initial.ForcedStrip.Angular.Unit
import Curvature.Initial.ForcedStrip.Levels.Normal
import Curvature.Initial.ForcedStrip.LapseMultipliers.Split

/-!
# Varying the normal slots and tangent trace

Lemma 49.11(b) (`st:initial-angular:normalization-lemma`). Freeze the
tangent frame and the normal at the original direction when varying
the trace. The normal slot of the twice differentiated tensor is
generally nonzero.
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

theorem theta_variation_symm (X Y : Ambient) :
    F.δtheta w g d 1 x X Y = F.δtheta w g d 1 x Y X ∧
    F.δtheta w g d 2 x X Y = F.δtheta w g d 2 x Y X :=
  (H.theta_jet d hx X Y).eq (H.theta_jet d hx Y X)
    ((H.inverse.arc_inside d hx).mono fun _ ht => H.theta_symm ht.1 X Y)

theorem shape_variation_pair (X Y : Ambient) :
    form (g x) (F.δshape w g d 1 x X) Y = F.δtheta w g d 1 x X Y ∧
    form (g x) (F.δshape w g d 2 x X) Y = F.δtheta w g d 2 x X Y := by
  have he := (H.shape_jet d hx X).linear ((form (g x)).flip Y)
  simp only [ContinuousLinearMap.flip_apply] at he
  refine he.eq (H.theta_jet d hx X Y) ?_
  exact .of_forall fun t => F.shape_pair H.ambient.data.positive (d.arc t) x X Y

theorem normal_slots (X : Ambient) :
    F.δtheta w g d 1 x (F.N g w x) X = -F.theta g w x (F.W w g d x) X ∧
    F.δtheta w g d 2 x (F.N g w x) X =
      -2 * F.δtheta w g d 1 x (F.W w g d x) X - F.theta g w x (F.Z w g d x) X := by
  have he := ((H.shape_jet d hx X).bilinear (H.normal_jet d hx) (form (g x))).eq
    (Jet.const 0) ((H.inverse.arc_inside d hx).mono fun t ht =>
      (F.shape_pair H.ambient.data.positive _ x X (F.N g (d.arc t) x)).trans
        (F.theta_normal H.ambient.data.positive (d.arc t) H.inverse ht.1 X).2)
  rw [(H.shape_variation_pair d hx X _).1,(H.shape_variation_pair d hx X _).2,
    (H.shape_variation_pair d hx X _).1,F.shape_pair H.ambient.data.positive,
    F.shape_pair H.ambient.data.positive,smul_eq_mul] at he
  rw [(H.theta_variation_symm d hx X _).1,(H.theta_variation_symm d hx X _).2,
    (H.theta_variation_symm d hx X _).1,H.theta_symm hx.1 X,H.theta_symm hx.1 X] at he
  exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

theorem double_normal_slots :
    F.δtheta w g d 1 x (F.N g w x) (F.N g w x) = 0 ∧
    F.δtheta w g d 2 x (F.N g w x) (F.N g w x) =
      2 * F.theta g w x (F.W w g d x) (F.W w g d x) := by
  have he := H.normal_slots d hx (F.N g w x)
  have hn := F.theta_normal H.ambient.data.positive w H.inverse hx.1
  rw [(hn _).2,(hn _).2,(H.theta_variation_symm d hx (F.W w g d x) _).1,
    (H.normal_slots d hx (F.W w g d x)).1] at he
  exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

theorem shape_normal_slot :
    F.δshape w g d 1 x (F.N g w x) = -F.shape g w x (F.W w g d x) := by
  have he : form (g x) (F.δshape w g d 1 x (F.N g w x)) =
      form (g x) (-F.shape g w x (F.W w g d x)) := by
    ext1 Y
    rw [map_neg,neg_apply,(H.shape_variation_pair d hx _ Y).1,
      (H.normal_slots d hx Y).1,F.shape_pair H.ambient.data.positive]
  have hi := RicciCoordinates.form_invertible (H.ambient.data.positive x).det_pos.ne'
  have hh := congrArg (form (g x)).inverse he
  rwa [hi.inverse_apply_self,hi.inverse_apply_self] at hh

theorem tangent_traces :
    (∑ i, F.δtheta w g d 1 x (F.leafFrame g w x i) (F.leafFrame g w x i)) = F.H₁ w g d x ∧
    (∑ i, F.δtheta w g d 2 x (F.leafFrame g w x i) (F.leafFrame g w x i)) =
      F.H₂ w g d x - 2 * F.theta g w x (F.W w g d x) (F.W w g d x) := by
  let e := F.leafFrame g w x
  let n := F.N g w x
  have hJ := Jet.sum (fun i => H.theta_jet d hx (e i) (e i))
  have he := (H.mean_jet d hx).eq (hJ.add (H.theta_jet d hx n n))
    (.of_forall fun t => LapseMultipliers.split H hx.1 (F.thetaForm g (d.arc t) x))
  rw [(H.double_normal_slots d hx).1,(H.double_normal_slots d hx).2,add_zero] at he
  exact ⟨he.1.symm,eq_sub_of_add_eq he.2.symm⟩

end Datum
end Curvature.Initial.ForcedStrip
