import Curvature.Initial.RowForms.Ordinary
import Curvature.Initial.RowRegular.Form

/-!
# Norms of the two divided differences

Use the left centre for both sides. The division is by the
original cap separation. At the left centre the divided
difference vanishes, and its increment retains the ratio of
the cap scale to the separation.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowForms
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Sobolev (classicalGradient Gradient axis)
open DiagonalCaps (H1real)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Rows (Side)
open RowFields (side form FirstBound)
variable (P : Pair) (s : Side) (b : Bool) (i j k : Fin 3) {w : Sphere}
local notation "ε" => P.ε
local notation "C" => P.C₁
local notation "c" => P.caps.c
local notation "ν" => P.pair.left.center
local notation "d₀" => P.d
local notation "h₀" => P.caps.scale
local notation "B" => P.Ctr


def formCost (A : ℝ) := thetaCost A + 2 * π * A

theorem formCost_nonneg {A : ℝ} (ha : 0 ≤ A) : 0 ≤ formCost A :=
  add_nonneg (thetaCost_nonneg ha) (by positivity)

theorem distance : c * h₀ ≤ d₀ / 4 := by
  have hh := (mul_le_mul_of_nonneg_right P.pair.lower P.caps.scale_pos.le).trans P.pair.separated
  change _ ≤ P.pair.distance / 4
  unfold DiagonalCaps.Pair.distance
  linarith only [hh]

theorem near (hw : w ∈ (side P s).cap) : ‖w.val - (ν).val‖ ≤ 2 * d₀ := by
  have he := ((P.caps.mem_cap (side P s).center w).mp hw).trans (distance P)
  have hd := P.d_pos
  cases s with
  | left => exact he.trans (by linarith only [hd])
  | right =>
    have hk : ‖P.pair.right.center.val - (ν).val‖ = d₀ := by
      rw [norm_sub_rev]
      exact (dist_eq_norm ..).symm.trans (Subtype.dist_eq ..).symm
    exact (norm_sub_le_norm_sub_add_norm_sub _ P.pair.right.center.val _).trans
      ((add_le_add he hk.le).trans (by linarith only [hd]))

def divisor (P : Pair) : Side → ℝ
  | .left => -P.d⁻¹
  | .right => P.d⁻¹

theorem divisor_abs : |divisor P s| = d₀⁻¹ := by
  cases s <;> simp only [divisor,abs_neg,abs_of_pos (inv_pos.mpr P.d_pos)]

theorem divided_eq (w : Sphere) :
    coord (form P s true w) i j = divisor P s • (entry P w i j - entry P ν i j) := by
  cases s <;> funext x <;>
    simp only [form,if_true,coord,entry,divisor,neg_apply,sub_apply,smul_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,neg_mul]

theorem uniform (hw : w ∈ (side P s).cap) :
    Bound (coord (form P s b w) i j) (formCost C * ε) := by
  have hc := zero_le_one.trans P.C₁_ge
  have ht := thetaCost_nonneg hc
  have he := P.ε_pos
  cases b with
  | false =>
    exact (theta P w i j).enlarge (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2*π*C)) he.le)
  | true =>
    rw [divided_eq]
    refine ((difference P w ν i j).smul (divisor P s)).enlarge ?_
    rw [divisor_abs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (near P s hw) (by positivity : 0 ≤ π*C*ε)) (inv_pos.mpr P.d_pos).le).trans ?_
    rw [show (d₀)⁻¹ * (π*C*ε * (2*d₀)) = 2*π*C*ε by
      field_simp [P.d_pos.ne']]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht) he.le

theorem frozen_zero : coord (form P .left true ν) i j = 0 := by
  rw [divided_eq,sub_self,smul_zero]

theorem scale_le : h₀ ≤ √h₀ := by
  have hs : h₀ ≤ 1 := (le_mul_of_one_le_left P.caps.scale_pos.le P.caps.radius).trans
    (P.caps.small.trans (by norm_num))
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left P.caps.scale_pos.le hs)

theorem left_control (hw : w ∈ P.pair.left.cap) :
    Bound (coord (form P .left b w) i j - coord (form P .left b ν) i j)
      (π * C * c * ε * (√h₀ + h₀ / d₀)) := by
  have hc := P.C₁_ge
  have hr := P.caps.radius
  have he := P.ε_pos
  have hs := P.caps.scale_pos
  have hd := P.d_pos
  have hh := mul_le_mul_of_nonneg_left ((P.caps.mem_cap ν w).mp hw)
    (by positivity : 0 ≤ π*C*ε)
  cases b with
  | false =>
    refine (difference P w ν i j).enlarge (hh.trans ?_)
    rw [show π * C * ε * (c * h₀) = π * C * c * ε * h₀ by ring]
    exact mul_le_mul_of_nonneg_left ((scale_le P).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)
  | true =>
    rw [frozen_zero,sub_zero,divided_eq]
    refine ((difference P w ν i j).smul (divisor P .left)).enlarge ?_
    rw [divisor_abs]
    refine (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hd).le).trans ?_
    rw [show d₀⁻¹ * (π * C * ε * (c * h₀)) = π * C * c * ε * (h₀/d₀) by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

end Curvature.Initial.RowForms
