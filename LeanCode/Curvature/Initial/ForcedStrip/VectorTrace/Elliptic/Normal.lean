import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Derivative
import Curvature.Initial.ForcedStrip.VectorTrace.Slots

/-!
# The normal slot in the graph Hessian estimate

For Proposition 49.20 (`st:initial-angular:vector-trace-prop`), use
the normal derivative of the tensor argument only via ∇_Y N = Θ Y.
The remaining derivative is tangential and falls on the one-form m.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Elliptic

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form Mat form_symm)
open Continuity (length frame)
open Norms (magnitude)
open LapseMultipliers (length_sq)
open Sobolev (sum_coord_axis axis)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {x : Ambient} {T : Ambient → AmbientTensor 0 2}

local notation "N" => F.N g w
local notation "e" => F.leafFrame g w
set_option maxHeartbeats 480000

theorem covTwo_theta (F : Phase) (g : Field) (w : Sphere) (x : Ambient) :
    covTwo (F.thetaArray g w x) = F.thetaForm g w x := by
  ext u v
  rw [← sum_coord_axis u,← sum_coord_axis v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,covTwo_axis]
  rfl

include H

theorem shape_le (x Y : Ambient) :
    length (g x) (F.shape g w x Y) ≤ magnitude g (F.thetaArray g w) x * length (g x) Y := by
  have hp := H.ambient.data.positive
  have he : F.shape g w x Y = sharp (g x) (F.thetaArray g w x) Y := by
    apply (RicciCoordinates.form_invertible (hp x).det_pos.ne').injective
    ext1 Z
    rw [F.shape_pair hp,sharp_pair (hp x),covTwo_theta]
    rfl
  rw [he]
  exact sharp_le (hp x) _ _

theorem J_normal_le (hT : Regular (F.S w) T) (hx : x ∈ F.S w)
    (Y : Ambient) (hY : F.du w x Y = 0) :
    length (g x) (J F g w T x Y (N x)) ≤
      (F.tensorPLength g w (normalForm F g w T) x +
        magnitude g (F.thetaArray g w) x * magnitude g T x) * length (g x) Y := by
  let Z := J F g w T x Y (N x)
  have hp := H.ambient.data.positive x
  have hn : 0 ≤ length (g x) Z := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Norms.length_nonneg _ _) (Norms.length_nonneg _ _))) (Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ h
  change length (g x) Z * length (g x) Z ≤ _
  rw [← sq,length_sq hp]
  have he := J_normal_pair H hT hx Y hY Z
  change form (g x) Z Z = _ at he
  rw [he]
  refine (le_abs_self _).trans ((abs_sub ..).trans ?_)
  have ha := (covOne_le hp _ Z).trans (mul_le_mul_of_nonneg_right
    (tensorD_length_le H hx Y hY (normalForm F g w T)) hn)
  have hb := (covTwo_le hp _ _ Z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shape_le (w := w) H x Y)
      (Norms.length_nonneg (g x) (T x))) hn)
  exact (add_le_add ha hb).trans_eq (by unfold magnitude; ring)

theorem scalar_tangent_le (hx : x ∈ F.S w) (Y : Ambient) (hY : F.du w x Y = 0)
    (f : Ambient → ℝ) :
    |fderivWithin ℝ f (F.S w) x Y| ≤ Low.vectorSize g (F.dP g w f) x * length (g x) Y := by
  have hp := H.ambient.data.positive
  have h := form_le (hp x) (F.dP g w f x) Y
  rw [Phase.dP,F.projection_adjoint hp,F.projection_fixed w hp H.inverse hx Y hY,
    F.scalar_musical hp] at h
  exact h

end Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
