import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.Pointwise

/-!
# Pointwise domination of the scalar remainder in NJ

For `st:initial-angular:r-forcing`, the bracket multiplies an
ordinary first derivative. The remaining transport term on q
has tangent argument W, so it only needs the projected gradient.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame length dV times ricciLength)
open Low (vectorSize kArray)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp magnitude leafH mixedH stripLp
  stripSup componentsH components mixedComponents)
open Phase (coordinate)
open FirstNormal.Bulk (Estimate W_continuous)
open VectorTrace.Elliptic (normal_length form_le linear_le)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {s : ℝ} (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

namespace JointEstimate

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "Q" => F.nScalar g w (F.q g w)
local notation "p" => F.dP g w (F.a g w)
local notation "K" => F.kNN g k w
local notation "Y" => bracket F g w d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "A" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M" => F.M₁ w g d
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "D" => ENNReal.ofReal (FirstNormal.derivativeCost CL)

local notation "dq" => vectorSize g (F.dP g w q)
local notation "dk" => F.tensorDLength g w (kArray k)
local notation "dW" => F.vectorDLength g w W
local notation "w₀" => vectorSize g W
local notation "G" => kGradient F g k w
local notation "R" => remainder F g k w d
local notation "L" => ProductEstimate.low F g k w
local notation "U" => angularFactor F g k w d
local notation "V" => spatialFactor F g k w
local notation "E₀" => etaFlux F g k w d

include H

theorem k_terms (hx : x ∈ S) :
    |F.divP g w W x * F.nScalar g w K x| ≤ 2 * (U x * V x) ∧
    |fderivWithin ℝ K S x (Y x)| ≤ U x * V x := by
  obtain ⟨_,_,hd,_,hk,_⟩ := factor_bounds F g k d x
  have hb := (divW_le H d hx).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hn := (NK_bound H hx).trans hk
  constructor
  · rw [abs_mul,← mul_assoc]
    exact mul_le_mul hb hn (abs_nonneg _) ((abs_nonneg _).trans hb)
  · refine (First.dK_le H hx _).trans ?_
    rw [mul_comm (U x)]
    exact mul_le_mul hk (bracket_le H d hx) (Real.sqrt_nonneg _) (spatial_nonneg ..)

include hsmall

theorem q_terms (hx : x ∈ S) :
    |2 * (a x)⁻¹^2 * q x * fderivWithin ℝ q S x (W x)| ≤ 8 * (U x * V x) ∧
    |2 * ((a x)⁻¹ * form (g x) (Y x) (F.dP g w q x))| ≤ 4 * (U x * V x) := by
  obtain ⟨hl,hu,_,hq,_,_⟩ := factor_bounds F g k d x
  have hi := LapseMultipliers.inv_bound H w hsmall hx
  have hi' : (a x)⁻¹ ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ hi.1.le hi.2 2).trans_eq (by norm_num)
  have he := VectorTrace.Elliptic.scalar_tangent_le H hx (W x) (FirstNormal.W_tangent H d hx) q
  have ht := (form_le (H.ambient.data.positive x) (Y x) (F.dP g w q x)).trans
    (mul_le_mul (bracket_le H d hx) hq (Real.sqrt_nonneg _) (angular_nonneg ..))
  constructor
  · rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 2))
      hl (abs_nonneg _) (by norm_num)) he (abs_nonneg _)
      (mul_nonneg (by norm_num) (low_nonneg _ _ _ _ _))).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul hu hq (Real.sqrt_nonneg _) (angular_nonneg ..))
      (by norm_num : (0:ℝ) ≤ 8))
    unfold vectorSize
    ring
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hi.1]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hi.2 ht (abs_nonneg _) (by norm_num))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem remainder_point (hx : x ∈ S) :
    |R x| ≤ 1317 * (U x * V x) := by
  obtain ⟨ha,hb⟩ := q_terms H hsmall d hx
  obtain ⟨hc,hd⟩ := k_terms H d hx
  have he := (abs_add_le ..).trans (add_le_add (residual_le H hsmall d hx)
    (correction_le H hsmall d hx))
  rw [remainder]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := (abs_sub ..).trans (add_le_add ha hb)
  have ht := (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add hh hc)) hd)
  exact (add_le_add ht (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

end JointEstimate
end Curvature.Initial.ForcedStrip.Forcing
