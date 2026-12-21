import Curvature.Initial.ForcedStrip.Forcing.Velocity.Basic
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.First

/-!
# Pointwise bounds for the normal velocity remainder

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. In all terms
the lapse powers cost at most powers of two. Derivatives of the
projected lapse gradient and of the second form occur only once.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.Velocity
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form)
open Low (vectorSize)
open Norms (magnitude)
open Continuity (length)
open VectorTrace.Elliptic (sharp_le form_le shape_le normal_length)
open FirstNormal (length_add length_sub length_neg alpha_le tensor_direction_le)
open LapseMultipliers (length_smul)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient} (hx : x ∈ F.S w)
    (ha : 1/2 ≤ F.a g w x)

local notation "N" => F.N g w x
local notation "W" => F.W w g d
local notation "U" => F.vectorN g w W
local notation "L" => (F.a g w x)⁻¹
local notation "p" => F.dP g w (F.a g w)
local notation "t" => F.dP g w (F.v w g d)
local notation "v" => F.v w g d x
local notation "q" => F.q g w x
local notation "b" => h F g w d
local notation "θ" => F.thetaArray g w
local notation "D" => F.tensorDLength g w θ x
local notation "m" => magnitude g θ x
local notation "M" => vectorSize g W x
local notation "u" => vectorSize g U x
local notation "z" => vectorSize g t x
local notation "a₀" => vectorSize g p x
local notation "A" => vectorSize g (F.vectorN g w p) x
local notation "ℓ" => length (g x)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
include H hx

theorem shapeRate_le : ℓ (shapeRate F g w d x) ≤ D * M + m * u := by
  have hp := H.ambient.data.positive x
  have hd := tensor_direction_le H w θ x N
  rw [normal_length H hx,mul_one] at hd
  refine (length_add hp ..).trans (add_le_add ?_ (shape_le H _ _))
  exact (sharp_le hp _ _).trans (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))

theorem h_normal_le :
    |F.nScalar g w b x| ≤ u * a₀ + M * A := by
  have hp := H.ambient.data.positive x
  rw [h_normal H d hx]
  exact (abs_add_le ..).trans (add_le_add (form_le hp _ _) (form_le hp _ _))

include ha

theorem gradientPart_le :
    ℓ (gradientPart F g w d x) ≤ 4 * |q| * z + 2 * (m * z) + 4 * (a₀*z) := by
  have hp := H.ambient.data.positive x
  have hi := FirstNormal.inv_bound ha
  have hl := inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx)
  have he : L^2 ≤ 4 := (pow_le_pow_left₀ hl.le hi 2).trans_eq (by norm_num)
  rw [gradientPart]
  refine (length_sub hp ..).trans (add_le_add ((length_add hp ..).trans ?_) ?_)
  · simp only [length_smul hp,abs_mul,abs_pow,abs_of_pos hl]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (abs_nonneg _)) (Real.sqrt_nonneg _))
      (mul_le_mul hi (shape_le H _ _) (Real.sqrt_nonneg _) (by norm_num))
  · rw [length_smul hp,normal_length H hx,mul_one,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul he (form_le hp _ _) (abs_nonneg _) (by norm_num)

theorem qPart_le :
    ℓ (qPart F g w d x) ≤ 4 * |q|^2 * M + 2 * |q| * u := by
  have hp := H.ambient.data.positive x
  have hi := FirstNormal.inv_bound ha
  have hl := inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx)
  have he : L^2 ≤ 4 := (pow_le_pow_left₀ hl.le hi 2).trans_eq (by norm_num)
  rw [qPart]
  refine (length_add hp ..).trans ?_
  simp only [length_smul hp,abs_neg,abs_mul,abs_pow,sq_abs,abs_of_pos hl]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (abs_nonneg _)) (Real.sqrt_nonneg _))

theorem hPart_le :
    ℓ (hPart F g w d x) ≤
      4 * |q| * (M*a₀) + 2 * (u*a₀ + M*A) + 2 * (M*a₀) * (2*a₀) := by
  have hp := H.ambient.data.positive x
  have hi := FirstNormal.inv_bound ha
  have hl := inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx)
  have he : L^2 ≤ 4 := (pow_le_pow_left₀ hl.le hi 2).trans_eq (by norm_num)
  have hb : |b x| ≤ M*a₀ := form_le hp _ _
  rw [hPart]
  refine (length_add hp ..).trans ?_
  rw [length_smul hp,normal_length H hx,mul_one,length_smul hp]
  refine add_le_add ((abs_add_le ..).trans ?_) ?_
  · simp only [abs_neg,abs_mul,abs_pow,abs_of_pos hl]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right he (abs_nonneg _)) hb
      (abs_nonneg _) (by positivity)) (mul_le_mul hi (h_normal_le H d hx)
        (abs_nonneg _) (by norm_num))
  · rw [abs_mul,abs_of_pos hl]
    exact mul_le_mul (mul_le_mul hi hb (abs_nonneg _) (by norm_num))
      (alpha_le H hx ha) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num)
        ((abs_nonneg _).trans hb))

theorem lapsePart_le :
    ℓ (lapsePart F g w d x) ≤ 16 * |q| * |v| * a₀ + 4 * |v| * A := by
  have hp := H.ambient.data.positive x
  have hi := FirstNormal.inv_bound ha
  have hl := inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx)
  have he : L^2 ≤ 4 := (pow_le_pow_left₀ hl.le hi 2).trans_eq (by norm_num)
  have hu : 2 * L^3 ≤ 16 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hi 3) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by norm_num)
  rw [lapsePart]
  refine (length_add hp ..).trans ?_
  simp only [length_smul hp,abs_neg,abs_mul,abs_pow,abs_of_pos hl,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) (abs_nonneg _)) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (abs_nonneg _)) (Real.sqrt_nonneg _))

end Curvature.Initial.ForcedStrip.Forcing.Velocity
