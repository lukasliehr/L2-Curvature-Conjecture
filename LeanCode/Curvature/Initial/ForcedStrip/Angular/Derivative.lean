import Curvature.Initial.ForcedStrip.Angular.Projected
import Curvature.Initial.ForcedStrip.Angular.Slots

/-!
# Varying the normal derivative map

Lemma 49.11(a,c,d) (`st:initial-angular:normalization-lemma`).
Differentiate with a frozen Cartesian argument. The normal and the
leaf frame are inserted only after both angular differentiations.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)

set_option maxHeartbeats 550000

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient}

namespace Datum

variable (H : Datum T CL ε g k F) (d : Direction w) (hx : x ∈ F.inside w)
include H hx

theorem vectorD_normal_jet (X : Ambient) :
    Jet (fun t => F.vectorD g (d.arc t) (F.N g (d.arc t)) x X)
      (F.vectorD g w (F.N g w) x X)
      (F.vectorD g w (F.W w g d) x X)
      (F.vectorD g w (F.Z w g d) x X) :=
  (((H.inverse.joint_N H.ambient).differential_jet H d hx).linear
    (ContinuousLinearMap.apply ℝ Ambient X)).add
    ((H.normal_jet d hx).linear (Chart.christoffel (field g) x X))

theorem normal_derivative_map (X : Ambient) :
    F.vectorD g w (F.W w g d) x X =
      F.δshape w g d 1 x X + form (g x) X (F.W w g d x) • F.alpha g w x +
        form (g x) X (F.N g w x) • F.δα w g d 1 x ∧
    F.vectorD g w (F.Z w g d) x X =
      F.δshape w g d 2 x X + form (g x) X (F.Z w g d x) • F.alpha g w x +
        (2 * form (g x) X (F.W w g d x)) • F.δα w g d 1 x +
        form (g x) X (F.N g w x) • F.δα w g d 2 x := by
  have hc := (H.normal_jet d hx).linear (form (g x) X)
  have he := (H.vectorD_normal_jet d hx X).eq
    ((H.shape_jet d hx X).add (hc.smul (H.alpha_jet d hx)))
    ((H.inverse.arc_inside d hx).mono fun _ ht => H.vectorD_normal ht.1 X)
  simpa only [add_assoc] using he

theorem tangent_derivative_map (X : Ambient) (ht : form (g x) X (F.N g w x) = 0) :
    F.vectorD g w (F.W w g d) x X =
      F.δshape w g d 1 x X + form (g x) X (F.W w g d x) • F.alpha g w x ∧
    F.vectorD g w (F.Z w g d) x X =
      F.δshape w g d 2 x X + form (g x) X (F.Z w g d x) • F.alpha g w x +
        (2 * form (g x) X (F.W w g d x)) • F.δα w g d 1 x := by
  simpa only [ht,zero_smul,add_zero] using H.normal_derivative_map d hx X

theorem tangent_first (X : Ambient) (ht : form (g x) X (F.N g w x) = 0) :
    F.projection g w x (F.vectorD g w (F.W w g d) x X) =
      F.projection g w x (F.δshape w g d 1 x X) -
        ((F.a g w x)⁻¹ * form (g x) X (F.W w g d x)) • F.dP g w (F.a g w) x ∧
    form (g x) (F.vectorD g w (F.W w g d) x X) (F.N g w x) =
      -F.theta g w x X (F.W w g d x) := by
  have hp : form (g x) (F.dP g w (F.a g w) x) (F.N g w x) = 0 :=
    F.projected_unit H.ambient.data.positive w x _ (H.inverse.unit H.ambient.data.positive w hx.1)
  rw [(H.tangent_derivative_map d hx X ht).1,H.alpha_eq hx.1]
  constructor
  · rw [Phase.projection,Phase.projection,map_add,add_apply,map_smul,smul_apply,
      map_smul,smul_apply,hp,smul_zero,smul_zero,add_zero]
    module
  · rw [map_add,add_apply,map_smul,smul_apply,map_smul,smul_apply,hp,smul_zero,smul_zero,
      add_zero,(H.shape_variation_pair d hx X _).1,(H.theta_variation_symm d hx X _).1,
      (H.normal_slots d hx X).1,H.theta_symm hx.1]

theorem normal_first :
    F.vectorN g w (F.W w g d) x = F.δα w g d 1 x - F.shape g w x (F.W w g d x) ∧
    F.vectorN g w (F.W w g d) x =
      -F.shape g w x (F.W w g d x) - (F.a g w x)⁻¹ • F.dP g w (F.v w g d) x +
      ((F.a g w x)⁻¹ * F.q g w x) • F.W w g d x +
      ((F.a g w x)⁻¹ * fderivWithin ℝ (F.a g w) (F.S w) x (F.W w g d x)) • F.N g w x +
      ((F.a g w x)⁻¹^2 * F.v w g d x) • F.dP g w (F.a g w) x := by
  rw [Phase.vectorN,(H.normal_derivative_map d hx _).1,(H.normalize_normal d hx).1,
    zero_smul,add_zero,H.inverse.unit H.ambient.data.positive w hx.1,one_smul,
    H.shape_normal_slot d hx]
  constructor
  · abel
  · rw [(H.acceleration_variations d hx).1,(H.projected_gradient_variations d hx).1]
    module

theorem divP_first :
    F.divP g w (F.W w g d) x =
      F.H₁ w g d x - (F.a g w x)⁻¹ * form (g x) (F.W w g d x) (F.dP g w (F.a g w) x) := by
  let e := F.leafFrame g w x
  let W := F.W w g d x
  let p := F.dP g w (F.a g w) x
  let a := F.a g w x
  have hp := H.ambient.data.positive
  have hs := H.ambient.data.metric_symm x
  have ht (i) : form (g x) (e i) (F.N g w x) = 0 := by
    have hh := F.projected_unit hp w x (e i) (H.inverse.unit hp w hx.1)
    rwa [F.projection_fixed w hp H.inverse hx.1 (e i) (F.frame_du w g H.inverse hx.1 i)] at hh
  have hd (i) : form (g x) (F.vectorD g w (F.W w g d) x (e i)) (e i) =
      F.δtheta w g d 1 x (e i) (e i) - a⁻¹ * (form (g x) W (e i) * form (g x) p (e i)) := by
    rw [(H.tangent_derivative_map d hx _ (ht i)).1,H.alpha_eq hx.1,
      map_add,add_apply,map_smul,smul_apply,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
      (H.shape_variation_pair d hx _ _).1,form_symm hs (e i) (F.W w g d x)]
    unfold a W p
    ring
  have hr := congrArg (form (g x) p) (LapseMultipliers.resolve H hx.1 W)
  have hw : form (g x) W (F.N g w x) = 0 :=
    (form_symm hs _ _).trans (H.normalize_normal d hx).1
  simp only [hw,zero_smul,add_zero,map_sum,map_smul,smul_eq_mul] at hr
  change (∑ i, form (g x) (F.vectorD g w (F.W w g d) x (e i)) (e i)) =
    F.H₁ w g d x - a⁻¹ * form (g x) W p
  simp_rw [hd]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,(H.tangent_traces d hx).1,hr,form_symm hs p W]

end Datum
end Curvature.Initial.ForcedStrip
