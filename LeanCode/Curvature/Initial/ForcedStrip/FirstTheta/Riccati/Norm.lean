import Curvature.Initial.ForcedStrip.FirstTheta.Riccati.Terms
import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Curvature
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Metric

/-!
# The two normal projections and the quadratic and curvature terms

Lemma 49.23 (`st:initial-angular:first-T`). Charge each projection
velocity by the actual pointwise length of the normal variation.
The curvature term uses the three-dimensional comparison before
integration.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta.Riccati
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo sharp sharp_pair)
open VectorTrace.Elliptic (covTwo_theta covTwo_le sharp_le form_le shape_le normal_length)
open Low (vectorSize)
open Norms (magnitude)
open Continuity (length ricciLength)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient} (hx : x ∈ F.inside w)
    {X Y : Ambient} (hX : length (g x) X = 1) (hY : length (g x) Y = 1)

local notation "N" => F.N g w x
local notation "W" => F.W w g d
local notation "M" => vectorSize g W x
local notation "θ" => F.thetaArray g w
local notation "T" => F.T₁ w g d
local notation "δ" => velocity F g w d x
local notation "D" => F.tensorDLength g w θ x

include H hx

theorem velocity_le (hX : length (g x) X = 1) : length (g x) (δ X) ≤ M := by
  rw [velocity,LapseMultipliers.length_smul (H.ambient.data.positive x),
    normal_length H hx.1,mul_one,abs_neg]
  exact (form_le (H.ambient.data.positive x) X (W x)).trans_eq (by rw [hX,one_mul]; rfl)

theorem shape_velocity (X : Ambient) :
    F.δshape w g d 1 x X = sharp (g x) (T x) X := by
  apply (RicciCoordinates.form_invertible (H.ambient.data.positive x).det_pos.ne').injective
  ext1 Y
  rw [(H.shape_variation_pair d hx X Y).1,sharp_pair (H.ambient.data.positive x),
    FirstNormal.T_apply H d hx]

include hX hY

theorem square_le :
    |squareVariation F g w d x X Y| ≤ 2 * magnitude g θ x * magnitude g T x := by
  have hp := H.ambient.data.positive x
  have hu {Z} (hZ : length (g x) Z = 1) :
      length (g x) (F.δshape w g d 1 x Z) ≤ magnitude g T x := by
    rw [shape_velocity H d hx]
    exact (sharp_le hp _ _).trans_eq (by rw [hZ,mul_one]; rfl)
  have ht {Z} (hZ : length (g x) Z = 1) :
      length (g x) (F.shape g w x Z) ≤ magnitude g θ x :=
    (shape_le H x Z).trans_eq (by rw [hZ,mul_one])
  rw [squareVariation]
  refine (abs_add_le ..).trans ((add_le_add
    ((form_le hp _ _).trans (mul_le_mul (hu hX) (ht hY) (Real.sqrt_nonneg _)
      (Norms.length_nonneg _ _)))
    ((form_le hp _ _).trans (mul_le_mul (ht hX) (hu hY) (Real.sqrt_nonneg _)
      (Norms.length_nonneg _ _)))).trans_eq ?_)
  ring

theorem normalError_le : |normalError F g w d x X Y| ≤ 3 * M * D := by
  have hp := H.ambient.data.positive x
  have hl : 0 ≤ D := Real.sqrt_nonneg _
  have hn := FirstNormal.tensor_direction_le H w θ x N
  rw [normal_length H hx.1,mul_one] at hn
  have hd := FirstNormal.tensor_direction_le H w θ x (W x)
  have h₁ := covTwo_le hp (F.tensorD g w θ x (W x)) X Y
  have h₂ := covTwo_le hp (F.tensorN g w θ x) (δ X) Y
  have h₃ := covTwo_le hp (F.tensorN g w θ x) X (δ Y)
  rw [hX,hY,mul_one,mul_one] at h₁
  rw [hY,mul_one] at h₂
  rw [hX,mul_one] at h₃
  have h₄ := mul_le_mul hn (velocity_le H d hx hX) (Real.sqrt_nonneg _) hl
  have h₅ := mul_le_mul hn (velocity_le H d hx hY) (Real.sqrt_nonneg _) hl
  rw [normalError]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (h₁.trans hd) (h₂.trans h₄))) (h₃.trans h₅)).trans_eq ?_)
  unfold vectorSize
  ring

theorem curvatureVariation_le :
    |curvatureVariation F g w d x X Y| ≤ 8 * M * ricciLength g x := by
  have hn := normal_length H hx.1
  have h₁ := curvature_le H x (W x) X N Y
  have h₂ := curvature_le H x N (δ X) N Y
  have h₃ := curvature_le H x N X (W x) Y
  have h₄ := curvature_le H x N X N (δ Y)
  simp only [hn,hX,hY,mul_one] at h₁ h₂ h₃ h₄
  have hr : 0 ≤ 2 * ricciLength g x := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hx' := h₂.trans (mul_le_mul_of_nonneg_left (velocity_le H d hx hX) hr)
  have hy' := h₄.trans (mul_le_mul_of_nonneg_left (velocity_le H d hx hY) hr)
  rw [curvatureVariation]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add h₁ hx')) h₃)) hy').trans_eq ?_)
  unfold vectorSize
  ring

end Curvature.Initial.ForcedStrip.FirstTheta.Riccati
