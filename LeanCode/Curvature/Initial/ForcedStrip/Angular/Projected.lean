import Curvature.Initial.ForcedStrip.Angular.Unit
import Curvature.Initial.ForcedStrip.Angular.Mixed
import Curvature.Initial.ForcedStrip.Levels.Normal

/-!
# Varying the projected lapse gradient and acceleration

Lemma 49.11(d) (`st:initial-angular:normalization-lemma`). For a fixed
physical point the derivative acts on both factors of the projection.
Keep the normal component in the twice differentiated gradient.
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

theorem q_jet :
    Jet (fun t => F.q g (d.arc t) x) (F.q g w x)
      (F.r w g d x + fderivWithin ℝ (F.a g w) (F.S w) x (F.W w g d x))
      (F.nScalar g w (F.secondLapse w g d) x +
        2 * fderivWithin ℝ (F.v w g d) (F.S w) x (F.W w g d x) +
        fderivWithin ℝ (F.a g w) (F.S w) x (F.Z w g d x)) := by
  simp only [Phase.q,Phase.r,F.nScalar_eq H.ambient.data.positive]
  have he := ((H.inverse.joint_a H.ambient).differential_jet H d hx).apply
    (H.normal_jet d hx)
  rw [smul_eq_mul] at he
  exact he

omit hx in
theorem dP_eq (w : Sphere) (φ : Ambient → ℝ) (x : Ambient) :
    F.dP g w φ x = F.gradScalar g w φ x - F.nScalar g w φ x • F.N g w x := by
  rw [Phase.dP,Phase.projection,form_symm (H.ambient.data.metric_symm x)]
  rfl

theorem projected_gradient_variations :
    F.δp w g d 1 x =
      F.dP g w (F.v w g d) x - F.q g w x • F.W w g d x -
        fderivWithin ℝ (F.a g w) (F.S w) x (F.W w g d x) • F.N g w x ∧
    F.δp w g d 2 x =
      F.dP g w (F.secondLapse w g d) x - (2 * F.r w g d x) • F.W w g d x -
        (2 * fderivWithin ℝ (F.v w g d) (F.S w) x (F.W w g d x)) • F.N g w x -
        F.q g w x • F.Z w g d x -
        fderivWithin ℝ (F.a g w) (F.S w) x (F.Z w g d x) • F.N g w x -
        (2 * fderivWithin ℝ (F.a g w) (F.S w) x (F.W w g d x)) • F.W w g d x := by
  have he := (H.p_jet d hx).eq
    ((H.grad_a_jet d hx).sub ((H.q_jet d hx).smul (H.normal_jet d hx)))
    (.of_forall fun t => H.dP_eq (d.arc t) (F.a g (d.arc t)) x)
  rw [he.1,he.2,H.dP_eq,H.dP_eq,Phase.r]
  constructor <;> module

theorem acceleration_variations :
    F.δα w g d 1 x =
      ((F.a g w x)⁻¹^2 * F.v w g d x) • F.dP g w (F.a g w) x -
        (F.a g w x)⁻¹ • F.δp w g d 1 x ∧
    F.δα w g d 2 x =
      ((F.a g w x)⁻¹^2 * F.secondLapse w g d x -
        2 * (F.a g w x)⁻¹^3 * (F.v w g d x)^2) • F.dP g w (F.a g w) x +
      (2 * (F.a g w x)⁻¹^2 * F.v w g d x) • F.δp w g d 1 x -
        (F.a g w x)⁻¹ • F.δp w g d 2 x := by
  have hi := (H.lapse_jet d hx).inv (H.inverse.a_pos H.ambient.data.positive w hx.1).ne'
  have hj := ((Jet.const 0).sub hi).smul (H.p_jet d hx)
  have he := (H.alpha_jet d hx).eq hj ((H.inverse.arc_inside d hx).mono fun t ht => by
    simpa only [zero_sub] using H.alpha_eq ht.1)
  rw [he.1,he.2]
  constructor <;> module

end Datum
end Curvature.Initial.ForcedStrip
