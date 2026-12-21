import Curvature.Initial.ForcedStrip.Forcing.First.Closed
import Curvature.Initial.ForcedStrip.Forcing.First.J

/-!
# Pointwise contractions in the product source

For `st:initial-angular:r-forcing`, the trace and the complete
contraction use the orthonormal metric frame, before estimating
the two fourth-norm factors.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.First
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times frame length dV ricciLength)
open Norms (timeMeasure timeLp leafH mixedH leafLp stripLp mixedLp magnitude stripSup)
open FirstNormal.Bulk (Estimate W_continuous p_continuous k_four dN_four full_tensor regular_k)
open VectorTrace (covTwo)
open VectorTrace.Elliptic (covTwo_theta)
open VectorTrace.Elliptic (leaf_length normal_length covTwo_le linear_le form_le)
open FirstNormal (vector_direction_le tensor_direction_le)
open Low (vectorSize kArray)
set_option maxHeartbeats 610000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "G" => F.gradScalar g w a
local notation "p" => F.dP g w a
local notation "v" => F.v w g d
local notation "q" => F.q g w
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "E" => F.laplaceP g w a
local notation "C" => ENNReal.ofReal CL
local notation "M" => F.M₁ w g d
local notation "Z" => F.A₁ w g d
local notation "Y" => F.firstThetaSize w g d
local notation "δ" => ENNReal.ofReal ε

include H

theorem frame_unit (x : Ambient) (i : Fin 3) : length (g x) (frame (g x) i) = 1 := by
  rw [length,frame,Continuity.frame_pairing (H.ambient.data.positive x),
    real_inner_self_eq_norm_sq,Sobolev.norm_axis,one_pow,Real.sqrt_one]

theorem test (x : Ambient) (V : Ambient → AmbientTensor 0 2) (i j : Fin 3) :
    |covTwo (V x) (frame (g x) i) (frame (g x) j)| ≤ magnitude g V x := by
  have he := covTwo_le (H.ambient.data.positive x) (V x) (frame (g x) i) (frame (g x) j)
  rwa [frame_unit H,frame_unit H,mul_one,mul_one] at he

theorem mean_le (w : Sphere) (x : Ambient) :
    |F.H g w x| ≤ 3 * magnitude g (F.thetaArray g w) x := by
  refine VectorTrace.Time.sum_le fun i => ?_
  have hi := test H x (F.thetaArray g w) i i
  rw [covTwo_theta] at hi
  exact hi

theorem mean_first_le (hx : x ∈ F.S w) :
    |F.H₁ w g d x| ≤ 3 * magnitude g T x := by
  rw [H₁_eq H d hx]
  exact VectorTrace.Time.sum_le fun i => test H x T i i

theorem pair_le (hx : x ∈ F.S w) :
    |Phase.pairTwo g (F.theta g w) (F.δtheta w g d 1) x| ≤
      9 * (magnitude g θ x * magnitude g T x) := by
  rw [Phase.pairTwo,show (9:ℝ) = 3*3 by norm_num,mul_assoc]
  refine VectorTrace.Time.sum_le fun i => VectorTrace.Time.sum_le fun j => ?_
  have hi := test H x θ i j
  rw [covTwo_theta,Phase.thetaForm_apply] at hi
  rw [abs_mul,delta_closed H d hx]
  exact mul_le_mul hi (test H x T i j) (abs_nonneg _) (Norms.length_nonneg _ _)

theorem h_le (x : Ambient) : |h F g w d x| ≤ vectorSize g W x * vectorSize g p x :=
  form_le (H.ambient.data.positive x) _ _

theorem theta_wp (x : Ambient) :
    |F.theta g w x (W x) (p x)| ≤ magnitude g θ x * vectorSize g W x * vectorSize g p x := by
  have hh := covTwo_le (H.ambient.data.positive x) (θ x) (W x) (p x)
  rw [covTwo_theta] at hh
  exact hh

theorem k_normal (hx : x ∈ F.S w) :
    |form (k x) (N x) (F.vectorN g w W x)| ≤ magnitude g (kArray k) x * F.vectorDLength g w W x := by
  have hu := vector_direction_le H w W x (N x)
  have he := covTwo_le (H.ambient.data.positive x) (kArray k x) (N x) (F.vectorN g w W x)
  rw [normal_length H hx,mul_one] at he hu
  exact he.trans (mul_le_mul_of_nonneg_left hu (Norms.length_nonneg _ _))

include hs

theorem k_alpha (hx : x ∈ F.S w) :
    |form (k x) (F.alpha g w x) (W x)| ≤
      magnitude g (kArray k) x * (2 * vectorSize g p x) * vectorSize g W x :=
  (covTwo_le (H.ambient.data.positive x) (kArray k x) _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (FirstNormal.alpha_le H hx (Volume.half H w hs x hx)) (Norms.length_nonneg _ _))
        (Real.sqrt_nonneg _))

omit H hs in
private theorem products {l f t j m b c : ℝ} (hl : |l| ≤ 2)
    {r a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ℝ}
    (h₁ : |a₁| ≤ m*r) (h₂ : |a₂| ≤ t*m*r)
    (h₃ : |a₃| ≤ 3*j) (h₄ : |a₄| ≤ 3*t) (h₅ : |a₅| ≤ 9*(t*j))
    (h₆ : |a₆| ≤ b*(2*r)*m) (h₇ : |a₇| ≤ b*c) :
    |-a₁ + 2*l*a₂ - l*a₃*f - l*a₄*a₁ + 2*a₅ + 2*a₆ + 2*a₇| ≤
      m*(r + 10*(t*r) + 4*(b*r)) + 6*(j*|f|) + 18*(t*j) + 2*(b*c) := by
  have h₀ : |(2:ℝ)| ≤ 2 := by norm_num
  have h {s t X₀ Y₀ : ℝ} (hl : |s| ≤ X₀) (hr : |t| ≤ Y₀) : |s*t| ≤ X₀*Y₀ :=
    (abs_mul s t).trans_le (mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl))
  have p₀ := (abs_add_le ..).trans (add_le_add ((abs_neg _).trans_le h₁) (h (h h₀ hl) h₂))
  have q₁ := (abs_sub ..).trans (add_le_add p₀ (h (h hl h₃) (le_refl |f|)))
  have q₂ := (abs_sub ..).trans (add_le_add q₁ (h (h hl h₄) h₁))
  have q₃ := (abs_add_le ..).trans (add_le_add q₂ (h h₀ h₅))
  have q₄ := (abs_add_le ..).trans (add_le_add q₃ (h h₀ h₆))
  exact ((abs_add_le ..).trans (add_le_add q₄ (h h₀ h₇))).trans_eq (by ring)

theorem P_point (hx : x ∈ F.S w) :
    |P F g k w d x| ≤ vectorSize g W x *
      (vectorSize g p x + 10 * (magnitude g θ x * vectorSize g p x) +
        4 * (magnitude g (kArray k) x * vectorSize g p x)) +
      6 * (magnitude g T x * |q x|) + 18 * (magnitude g θ x * magnitude g T x) +
      2 * (magnitude g (kArray k) x * F.vectorDLength g w W x) := by
  have hi := LapseMultipliers.inv_bound H w hs hx
  exact products ((abs_of_pos hi.1).trans_le hi.2) (h_le H d x) (theta_wp H d x)
    (mean_first_le H d hx) (mean_le H w x) (pair_le H d hx) (k_alpha H hs d hx) (k_normal H d hx)

end Curvature.Initial.ForcedStrip.Forcing.First
