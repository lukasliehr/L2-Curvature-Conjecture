import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Products

/-!
# Pointwise derivative bounds on the second normal row and trace

Lemma 49.26 (`st:initial-angular:Z-bounds`). Measure derivatives
on Z only in the two tangent directions. This allows a mixed
fourth-norm estimate on that factor in all three contractions.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (frame length)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open FirstNormal (outer outer_apply outer_length closed_eq)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

open FirstNormal (tensor_leaf_le vector_leaf_le sum_two)

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₂" => F.secondLapse w g d
local notation "D" => F.T₁ w g d
local notation "T" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "α₁" => F.δα w g d 1
local notation "α₂" => F.δα w g d 2
local notation "L" => F.leafFrame g w
local notation "m" => normalForm F g w T
local notation "β" => B F g w d

local notation "u" => vectorSize g W
local notation "z₀" => vectorSize g Z
local notation "dZ" => F.vectorPLength g w Z
local notation "dW" => F.vectorDLength g w W
local notation "dN" => F.vectorDLength g w N
local notation "dD" => F.tensorDLength g w D
local notation "dθ" => F.tensorDLength g w θ
local notation "K" => kArray k
local notation "k₀" => magnitude g K
local notation "dk" => F.tensorDLength g w K
local notation "dw" => vectorSize g (F.dP g w v₂)

include H

theorem m_le (hx : x ∈ S) :
    magnitude g m x ≤ 2 * (magnitude g D x * u x) + magnitude g θ x * z₀ x := by
  have hp := H.ambient.data.positive x
  have hu : 0 ≤ u x := Real.sqrt_nonneg _
  have hz : 0 ≤ z₀ x := Real.sqrt_nonneg _
  have ht : 0 ≤ magnitude g D x := Norms.length_nonneg _ _
  have hθ : 0 ≤ magnitude g θ x := Norms.length_nonneg _ _
  refine FirstNormal.one_le hp (by positivity) ?_
  intro V
  rw [m_eq H d hx,add_mul,mul_assoc (2:ℝ)]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (covTwo_le hp _ _ _) (by norm_num))
    (covTwo_le hp _ _ _)

theorem dm_le (hx : x ∈ S) :
    F.tensorPLength g w m x ≤
      2 * (2 * (dD x * u x + magnitude g D x * dW x) +
        dθ x * z₀ x + magnitude g θ x * dZ x) := by
  have hp := H.ambient.data.positive x
  have ha : 0 ≤ dD x := Real.sqrt_nonneg _
  have hb : 0 ≤ dθ x := Real.sqrt_nonneg _
  have hr : 0 ≤ dW x := Real.sqrt_nonneg _
  have hs : 0 ≤ dZ x := Real.sqrt_nonneg _
  have hu : 0 ≤ u x := Real.sqrt_nonneg _
  have hz : 0 ≤ z₀ x := Real.sqrt_nonneg _
  have ht : 0 ≤ magnitude g D x := Norms.length_nonneg _ _
  have hθ : 0 ≤ magnitude g θ x := Norms.length_nonneg _ _
  rw [add_assoc (2 * _)]
  refine sum_two (by positivity) (fun _ => Norms.length_nonneg _ _) fun i =>
    FirstNormal.one_le hp (by positivity) ?_
  intro V
  have hv : 0 ≤ length (g x) V := Real.sqrt_nonneg _
  rw [m_derivative H d hx,add_mul,mul_assoc (2:ℝ),add_mul,add_mul]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
    (add_le_add ?_ ?_)) (by norm_num)) ((abs_add_le ..).trans (add_le_add ?_ ?_))
  · exact (covTwo_le hp _ _ V).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (tensor_leaf_le H hx D i) hu) hv)
  · exact (covTwo_le hp _ _ V).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vector_leaf_le H hx W i) ht) hv)
  · exact (covTwo_le hp _ _ V).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (tensor_leaf_le H hx θ i) hz) hv)
  · exact (covTwo_le hp _ _ V).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (projected_column_le H hx Z i) hθ) hv)

theorem dh_le (hx : x ∈ S) :
    vectorSize g (F.dP g w (VectorTrace.trace g T)) x ≤
      2 * (dw x + 2 * (dk x * u x * u x + k₀ x * dW x * u x + k₀ x * u x * dW x) +
        2 * (dk x * z₀ x + k₀ x * dN x * z₀ x + k₀ x * dZ x)) := by
  have hp := H.ambient.data.positive x
  let b := dw x + 2 * (dk x * u x * u x + k₀ x * dW x * u x + k₀ x * u x * dW x) +
    2 * (dk x * z₀ x + k₀ x * dN x * z₀ x + k₀ x * dZ x)
  have hk : 0 ≤ k₀ x := Norms.length_nonneg _ _
  have hu : 0 ≤ u x := Real.sqrt_nonneg _
  have hz : 0 ≤ z₀ x := Real.sqrt_nonneg _
  have hb : 0 ≤ b := by
    have h₁ : 0 ≤ dw x := Real.sqrt_nonneg _
    have h₂ : 0 ≤ dk x := Real.sqrt_nonneg _
    have h₃ : 0 ≤ dN x := Real.sqrt_nonneg _
    have h₄ : 0 ≤ dW x := Real.sqrt_nonneg _
    have h₅ : 0 ≤ dZ x := Real.sqrt_nonneg _
    unfold b
    positivity
  have he (i : Fin 2) :
      |fderivWithin ℝ (VectorTrace.trace g T) S x (L x i)| ≤ b := by
    have hv := scalar_tangent_le H hx (L x i) (F.frame_du w g H.inverse hx i) v₂
    rw [leaf_length H hx,mul_one] at hv
    have h₁ := covTwo_le hp (F.tensorD g w K x (L x i)) (N x) (Z x)
    have h₂ := covTwo_le hp (K x) (N x) (F.vectorD g w Z x (L x i))
    rw [normal_length H hx,mul_one] at h₁ h₂
    rw [h_derivative H d hx]
    unfold b
    refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine add_le_add (add_le_add hv (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    · refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
      · exact (covTwo_le hp _ _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (tensor_leaf_le H hx K i) hu) hu)
      · exact (covTwo_le hp _ _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (vector_leaf_le H hx W i) hk) hu)
      · exact (covTwo_le hp _ _ _).trans (mul_le_mul_of_nonneg_left
          (vector_leaf_le H hx W i) (mul_nonneg hk hu))
    · refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
      · exact h₁.trans (mul_le_mul_of_nonneg_right (tensor_leaf_le H hx K i) hz)
      · exact (covTwo_le hp _ _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (vector_leaf_le H hx N i) hk) hz)
      · exact h₂.trans (mul_le_mul_of_nonneg_left (projected_column_le H hx Z i) hk)
  have hh := sum_two hb (fun _ => abs_nonneg _) he
  simp only [sq_abs,LapseMultipliers.tangential_sq H hx] at hh
  rw [Real.sqrt_sq (show 0 ≤ length (g x) (F.dP g w (VectorTrace.trace g T) x)
    from Real.sqrt_nonneg _)] at hh
  exact hh

end Curvature.Initial.ForcedStrip.SecondNormal
